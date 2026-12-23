import Mathlib
import Conjectures.Goldbach.ZpFactorGap

open Finset


theorem Conjectures.Goldbach.ExplorepAChebyshevDepth : (by
  classical
  exact
    ∀ N : ℕ, 8 ≤ N → Even N →
    let A := (Finset.range N).filter (fun m => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ m.Coprime N ∧ (N-m).Prime ∧ (m.Prime ∨ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ m = a*b))
    let x := fun m : ℕ => Real.log (m.minFac : ℝ) / Real.log (m : ℝ)
    let B := A.filter (fun m => m.Prime)
    let G := fun (f g : ℝ → ℝ) => ∑ m ∈ A, (1-2*x m)*f (x m)*g (x m)
    ∀ (d : ℕ) (T : ℕ → ℝ → ℝ), (∀ t, T 0 t = 1) → (∀ t, T 1 t = t) → (∀ k t, T (k+2) t = 2*t*T (k+1) t - T k t) → 4*(A.card : ℝ) < 25^d →
    let f := fun t : ℝ => T d (4*t-1)
    (B.Nonempty ↔ G f f < 0)) := by
  classical
  intro N hN _ A x B G d T h0 h1 hrec hd f
  have trig (u : ℝ) (k : ℕ) :
      T k (Real.cos u) = Real.cos (k*u) ∧
      T (k+1) (Real.cos u) = Real.cos (((k:ℝ)+1)*u) := by
    induction k with
    | zero => simp [h0, h1]
    | succ k ih =>
      rw [Nat.cast_succ]
      refine ⟨ih.2, ?_⟩
      rw [hrec, ih.2, ih.1]
      have he := Real.cos_sub (((k:ℝ)+1)*u) u
      rw [show ((k:ℝ)+1)*u-u = k*u by ring] at he
      rw [show ((k:ℝ)+1+1)*u = ((k:ℝ)+1)*u+u by ring, Real.cos_add, he]
      ring
  have small (t : ℝ) (hl : -1 ≤ t) (hu : t ≤ 1) : T d t ^ 2 ≤ 1 := by
    have h := (trig (Real.arccos t) d).1
    rw [Real.cos_arccos hl hu] at h
    rw [h]
    nlinarith only [Real.neg_one_le_cos ((d:ℝ)*Real.arccos t),
      Real.cos_le_one ((d:ℝ)*Real.arccos t)]
  have growth (k : ℕ) :
      (5:ℝ)^(k+1) ≤ 2*T (k+1) 3 ∧ T k 3 ≤ T (k+1) 3 := by
    induction k with
    | zero => norm_num [h0, h1]
    | succ k ih =>
      rw [hrec, pow_succ]
      have hp : 0 ≤ (5:ℝ)^(k+1) := by positivity
      constructor <;> linarith only [ih.1, ih.2, hp]
  have hbig : (5:ℝ)^d ≤ 2*T d 3 := by
    cases d with
    | zero => norm_num [h0]
    | succ k => exact (growth k).1
  have hsq := pow_le_pow_left₀ (by positivity) hbig 2
  rw [← pow_mul, Nat.mul_comm, pow_mul, show (5:ℝ)^2 = 25 by norm_num] at hsq
  have hdom : (A.card:ℝ) < T d 3 ^ 2 := by linarith only [hd, hsq]
  let w := fun m : ℕ => (1-2*x m)*f (x m)*f (x m)
  have gap {m : ℕ} (hm : m ∈ A) :
      (m.Prime → x m = 1) ∧ (¬ m.Prime → 0 < x m ∧ x m ≤ 1/2) := by
    have hn := (mem_filter.mp hm).2.1
    have hg := Conjectures.Goldbach.ZpFactorGap m (by omega)
    exact ⟨hg.1, fun h => ⟨(hg.2 h).1, (hg.2 h).2.1⟩⟩
  have prime_w {m : ℕ} (hm : m ∈ A) (hp : m.Prime) : w m = -(T d 3)^2 := by
    dsimp only [w, f]
    rw [(gap hm).1 hp, show (4:ℝ)*1-1 = 3 by norm_num]
    ring
  have other_w {m : ℕ} (hm : m ∈ A) (hp : ¬m.Prime) : 0 ≤ w m ∧ w m ≤ 1 := by
    obtain ⟨hl, hu⟩ := (gap hm).2 hp
    have hsm : (f (x m))^2 ≤ 1 := small _ (by linarith) (by linarith)
    have hs := sq_nonneg (f (x m))
    dsimp only [w]
    rw [mul_assoc, ← sq]
    exact ⟨mul_nonneg (by linarith) hs,
      (mul_le_mul_of_nonneg_right (show 1-2*x m ≤ 1 by linarith) hs).trans
        (by simpa only [one_mul] using hsm)⟩
  change B.Nonempty ↔ ∑ m ∈ A, w m < 0
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨hpA, hpp⟩ := mem_filter.mp hp
    have hu : ∑ m ∈ A.erase p, w m ≤ ∑ _m ∈ A.erase p, (1:ℝ) := by
      apply sum_le_sum
      intro m hm
      have hmA := (mem_erase.mp hm).2
      by_cases h : m.Prime
      · rw [prime_w hmA h]
        linarith only [sq_nonneg (T d 3)]
      · exact (other_w hmA h).2
    simp only [sum_const, nsmul_eq_mul, mul_one] at hu
    have hcard : ((A.erase p).card:ℝ) ≤ A.card := by
      exact_mod_cast card_le_card (erase_subset p A)
    rw [← sum_erase_add _ w hpA, prime_w hpA hpp]
    linarith only [hu, hcard, hdom]
  · intro hneg
    by_contra h
    apply hneg.not_ge
    refine sum_nonneg fun m hm => (other_w hm ?_).1
    exact fun hp => h ⟨m, mem_filter.mpr ⟨hm, hp⟩⟩
