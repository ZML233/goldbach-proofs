import Mathlib

namespace OAI.NumberTheory.BSD.RADCOM.Switch
noncomputable section
variable {K R : Type*} [Field K] [CharZero K] [Ring R] [Algebra K R]
lemma split {p t : R} (hp : p * p = p) (hc : Commute t p)
    {y : K} (hy : y ≠ 0) (ht : t^2 * p = y^2 • p) :
    ∃ q r : R, q + r = p ∧ q * q = q ∧ r * r = r ∧ q * r = 0 ∧ r * q = 0 ∧
      p * q = q ∧ p * r = r ∧ t * q = y • q ∧ t * r = (-y) • r ∧
      (∀ a, Commute a p → Commute a t → Commute a q ∧ Commute a r) := by
  have avg (x : R) : (2⁻¹ : K) • (x + x) = x := by
    rw [← two_smul K x, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
  let q := (2⁻¹ : K) • (p + y⁻¹ • (t * p))
  have qp : q * p = q := by
    unfold q
    rw [smul_mul_assoc, add_mul, hp, smul_mul_assoc, mul_assoc, hp]
  have cp (a) (h : Commute a p) (k : Commute a t) : Commute a q :=
    (h.add_right ((k.mul_right h).smul_right _)).smul_right _
  have pq : p * q = q := (cp _ (.refl _) hc.symm).eq.trans qp
  have tq : t * q = y • q := by
    unfold q
    rw [mul_smul_comm, mul_add, mul_smul_comm, ← mul_assoc, ← sq,
      ht, smul_smul, sq, inv_mul_cancel_left₀ hy, smul_comm y, smul_add y,
      smul_smul, mul_inv_cancel₀ hy, one_smul, add_comm]

  have qq : q * q = q := by
    change (2⁻¹ : K) • _ * q = _
    rw [smul_mul_assoc, add_mul, pq, smul_mul_assoc, mul_assoc, pq, tq,
      smul_smul, inv_mul_cancel₀ hy, one_smul, avg]
  refine ⟨q, p - q, by simp, qq, ?_, ?_, ?_, pq, ?_, tq, ?_, fun a h k =>
    ⟨cp _ h k, h.sub_right (cp _ h k)⟩⟩
  · rw [sub_mul, mul_sub, hp, pq, mul_sub, qp, qq, sub_self, sub_zero]
  · rw [mul_sub, qp, qq, sub_self]
  · rw [sub_mul, pq, qq, sub_self]
  · rw [mul_sub, hp, pq]
  · have dup : q + q = p + y⁻¹ • (t * p) := by unfold q; rw [← smul_add, avg]
    rw [mul_sub, tq, neg_smul, smul_sub]
    have h := congrArg (y • ·) dup
    rw [smul_add, smul_add, smul_smul _ y⁻¹, mul_inv_cancel₀ hy, one_smul] at h
    rw [eq_comm, add_comm, ← eq_sub_iff_add_eq] at h
    rw [h]
    abel

/-- To prove an additive property of 1, prove it on projectors
where each commuting operator acts as a scalar. -/
lemma simultaneous [IsAlgClosed K] {ι : Type*} [Finite ι] (n : ℕ)
    (d : ι → R) (comm : ∀ i j, Commute (d i) (d j))
    (ord : ∀ i, d i ^ (2^n : ℕ) = 1)
    (P : R → Prop)
    (add : ∀ q r, q * q = q → r * r = r → q * r = 0 → r * q = 0 →
      P q → P r → P (q + r))
    (base : ∀ p, p * p = p → ∀ z : ι → K,
      (∀ i, z i ^ (2^n : ℕ) = 1) → (∀ i, d i * p = z i • p) → P p) :
    P 1 := by
  classical
  cases nonempty_fintype ι
  let C (p : R) := ∀ i, Commute (d i) p
  let S (s : Finset ι) (p : R) :=
    ∀ j ∉ s, ∃ z : K, z ^ (2^n : ℕ) = 1 ∧ d j * p = z • p
  have keep {s p q} (hs : S s p) (e : p * q = q) : S s q := by
    intro j hj
    obtain ⟨z, hz, eq⟩ := hs j hj
    refine ⟨z, hz, ?_⟩
    rw [← e, ← mul_assoc, eq, smul_mul_assoc]
  suffices all : ∀ s p, p * p = p → C p → S s p → P p from
    all Finset.univ _ (mul_one _) (fun _ => .one_right _) (by simp [S])
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro p hp _ hs
    choose z oz ez using fun i => hs i (by simp)
    exact base _ hp z oz ez
  | @insert i s _ ih =>
    suffices one : ∀ m a : ℕ, m + a = n → ∀ z : K, z ^ (2^a : ℕ) = 1 →
        ∀ p, p * p = p → C p → S (insert i s) p →
          d i ^ (2^m : ℕ) * p = z • p → P p by
      exact fun p hp hc hs => one n 0 rfl 1 (one_pow _) _ hp hc hs (by simp [ord])
    intro m
    induction m with
    | zero =>
      intro a ha z oz p hp hc hs e
      apply ih _ hp hc
      intro j hj
      by_cases he : j = i
      · exact ⟨z, by simpa [show a = n by omega] using oz, by simpa [he] using e⟩
      · exact hs _ (by simp [he, hj])
    | succ m ih' =>
      intro a ha z oz p hp hc hs e
      obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq z zero_lt_two
      have good {x : K} (h : x^2 = z) : x ^ (2^(a+1) : ℕ) = 1 := by
        rw [pow_succ', pow_mul, h, oz]
      have ny : y ≠ 0 := by
        intro he
        simpa [he] using good hy
      obtain ⟨q,r,qr,hq,hr,oq,or',pq,pr,eq,er,c⟩ :=
        split hp ((hc i).pow_left (2^m)) ny (by rw [← pow_mul, ← pow_succ, hy]; exact e)
      rw [← qr]
      have both j := c _ (hc j) ((comm j i).pow_right _)
      exact add _ _ hq hr oq or'
        (ih' (a+1) (by omega) y (good hy) _ hq (fun j => (both j).1) (keep hs pq) eq)
        (ih' (a+1) (by omega) (-y) (good (by simpa)) _ hr
          (fun j => (both j).2) (keep hs pr) er)

end
end OAI.NumberTheory.BSD.RADCOM.Switch

theorem Conjectures.Bsd.ClosureSwitchSimultaneous : (by classical exact ∀ {K R : Type*} [Field K] [CharZero K] [Ring R] [Algebra K R] [IsAlgClosed K]
    {ι : Type*} [Finite ι] (n : ℕ) (d : ι → R),
    (∀ i j, Commute (d i) (d j)) → (∀ i, d i ^ (2 ^ n : ℕ) = 1) →
    (∀ (P : R → Prop),
      (∀ q r, q * q = q → r * r = r → q * r = 0 → r * q = 0 → P q → P r → P (q + r)) →
      (∀ p, p * p = p → ∀ z : ι → K, (∀ i, z i ^ (2 ^ n : ℕ) = 1) →
        (∀ i, d i * p = z i • p) → P p) →
      P 1)) := by
  intro K R _ _ _ _ _ ι _ n d comm ord P add base
  exact OAI.NumberTheory.BSD.RADCOM.Switch.simultaneous n d comm ord P add base
