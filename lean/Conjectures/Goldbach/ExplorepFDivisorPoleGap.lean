import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

private theorem pole_proper_eq {a b j : ℕ} (ha : a.Prime) (hb : b.Prime)
    (hhi : j < a*b) (hd : j ∣ a*b) (had : a ∣ j) : j = a := by
  obtain ⟨k,hk⟩ := had
  obtain ⟨l,hl⟩ := hd
  have he : a*b = a*(k*l) := by rw [hl,hk,Nat.mul_assoc]
  have hkl : b = k*l := Nat.eq_of_mul_eq_mul_left ha.pos he
  rcases (Nat.dvd_prime hb).mp (show k ∣ b from ⟨l,hkl⟩) with h | h
  · simpa only [h,Nat.mul_one] using hk
  · exact (lt_irrefl _ (by simpa only [hk,h] using hhi)).elim

private theorem pole_divisor_set (a b : ℕ) (ha : a.Prime) (hb : b.Prime) :
    (Finset.Ico 2 (a*b)).filter (fun j => j ∣ a*b) = {a,b} := by
  ext j
  simp only [Finset.mem_filter,Finset.mem_Ico,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hlo,hhi⟩,hd⟩
    have hq := Nat.minFac_prime (n := j) (by omega)
    have hqj := Nat.minFac_dvd j
    rcases hq.dvd_mul.mp (hqj.trans hd) with h | h
    · have he := ((Nat.dvd_prime ha).mp h).resolve_left hq.ne_one
      exact Or.inl (pole_proper_eq ha hb hhi hd (he ▸ hqj))
    · have he := ((Nat.dvd_prime hb).mp h).resolve_left hq.ne_one
      exact Or.inr (pole_proper_eq hb ha
        (by simpa only [Nat.mul_comm b a] using hhi)
        (by simpa only [Nat.mul_comm b a] using hd) (he ▸ hqj))
  · intro h
    rcases h with h | h
    · subst j
      have h : a < a*b := by
        simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left hb.one_lt ha.pos
      exact ⟨⟨ha.two_le,h⟩,⟨b,rfl⟩⟩
    · subst j
      have h : b < a*b := by
        simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right ha.one_lt hb.pos
      exact ⟨⟨hb.two_le,h⟩,⟨a,Nat.mul_comm _ _⟩⟩

theorem Conjectures.Goldbach.ExplorepFDivisorPoleGap : (by
  classical
  exact ∀ N : ℕ, 8 ≤ N → Even N →
    let A := (Finset.range N).filter (fun m => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ (N-m).Prime ∧
      (m.Prime ∨ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ m = a*b))
    let B := A.filter (fun m => m.Prime)
    let d := fun m : ℕ => ∑ j ∈ (Finset.Ico 2 m).filter (fun j => j ∣ m), j
    let x := fun m : ℕ => (d m : ℝ)^2 / (m : ℝ)
    ∀ m ∈ A, (m ∈ B ↔ x m = 0) ∧
      ((∃ p : ℕ, p.Prime ∧ m = p^2) ↔ x m = 1) ∧
      (x m = 0 ∨ x m = 1 ∨ 4 < x m)) := by
  classical
  intro N _ _ A B d x m hm
  have prime0 {n : ℕ} (hn : n.Prime) : x n = 0 := by
    have hd : d n = 0 := by
      dsimp [d]
      apply Finset.sum_eq_zero
      intro j hj
      have h := Finset.mem_filter.mp hj
      have hj' := Finset.mem_Ico.mp h.1
      have hh := (Nat.dvd_prime hn).mp h.2
      omega
    change (d n : ℝ)^2/(n:ℝ)=0
    rw [hd]
    simp
  have square1 {p : ℕ} (hp : p.Prime) : x (p^2) = 1 := by
    have hd : d (p*p) = p := by
      change (∑ j ∈ (Finset.Ico 2 (p*p)).filter (fun j => j ∣ p*p), j) = p
      rw [pole_divisor_set p p hp hp]
      simp
    have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [pow_two]
    change (d (p*p):ℝ)^2/((p*p:ℕ):ℝ)=1
    rw [hd,Nat.cast_mul,pow_two,div_self (mul_ne_zero hp0 hp0)]
  have distinct4 {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hne : a ≠ b) :
      4 < x (a*b) := by
    have hd : d (a*b) = a+b := by
      change (∑ j ∈ (Finset.Ico 2 (a*b)).filter (fun j => j ∣ a*b), j) = a+b
      rw [pole_divisor_set a b ha hb]
      simp [hne]
    have ha0 : 0 < (a:ℝ) := by exact_mod_cast ha.pos
    have hb0 : 0 < (b:ℝ) := by exact_mod_cast hb.pos
    have hn : (a:ℝ) ≠ (b:ℝ) := by exact_mod_cast hne
    change 4 < (d (a*b):ℝ)^2/((a*b:ℕ):ℝ)
    rw [hd,Nat.cast_add,Nat.cast_mul,lt_div_iff₀ (mul_pos ha0 hb0)]
    nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr hn)]
  have hmCases : m.Prime ∨ (∃ p : ℕ, p.Prime ∧ m=p^2) ∨ 4 < x m := by
    rcases (Finset.mem_filter.mp hm).2.2.2.2 with hp | ⟨a,b,ha,hb,he⟩
    · exact Or.inl hp
    · by_cases hab : a=b
      · exact Or.inr (Or.inl ⟨a,ha,by simpa only [← hab,pow_two] using he⟩)
      · exact Or.inr (Or.inr (he ▸ distinct4 ha hb hab))
  have hs : (∃ p : ℕ, p.Prime ∧ m=p^2) → x m = 1 := by
    rintro ⟨p,hp,rfl⟩
    exact square1 hp
  have hB : m ∈ B ↔ m.Prime := by
    exact ⟨fun hb => (Finset.mem_filter.mp hb).2, fun hp => Finset.mem_filter.mpr ⟨hm,hp⟩⟩
  rw [hB]
  refine ⟨⟨fun hp => prime0 hp, ?_⟩, ⟨hs, ?_⟩, ?_⟩
  · intro hx
    rcases hmCases with hp|hh|hh
    · exact hp
    · have e := hs hh
      linarith
    · linarith
  · intro hx
    rcases hmCases with hp|hh|hh
    · have e := prime0 hp
      linarith
    · exact hh
    · linarith
  · rcases hmCases with hp|hh|hh
    · exact Or.inl (prime0 hp)
    · exact Or.inr (Or.inl (hs hh))
    · exact Or.inr (Or.inr hh)
