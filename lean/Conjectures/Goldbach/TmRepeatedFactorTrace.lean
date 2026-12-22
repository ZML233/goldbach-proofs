import Mathlib
lemma traceInit (n : ℕ) (hn : 2 ≤ n) : let d := n.minFac; let k := (n-d)/2; 2 ≤ d ∧ d+2*k=n ∧ (k=0 ↔ n.Prime) := by
  have h := (Nat.minFac_prime (show n ≠ 1 by omega)).two_le
  have l := Nat.minFac_le (show 0 < n by omega)
  have ev : n.minFac = 2 ↔ 2 ∣ n := Nat.minFac_eq_two_iff n
  have par : 2 ∣ n.minFac → 2 ∣ n := fun e => dvd_trans e (Nat.minFac_dvd n)
  dsimp only
  refine ⟨h,by omega,?_,?_⟩
  · intro g
    have e : n.minFac = n := by omega
    exact e ▸ Nat.minFac_prime (show n ≠ 1 by omega)
  · intro p
    rw [Nat.Prime.minFac_eq p];simp

theorem Conjectures.Goldbach.TmRepeatedFactorTrace : (by
  classical
  exact
    ∀ (A : Type) (R : A → A → ℕ → Prop) (C : ℤ → (ℤ → Bool) → A) (τ : ℕ → ℕ),
    (∀ z, R z z 0) →
    (∀ x y z i j, R x y i → R y z j → R x z (i+j)) →
    τ 2 = 4 → (∀ m, 4 ≤ m → 2 ∣ m → τ m + 6 = m^2 + 4*m) →
    let full := fun (b : ℤ) (f : ℤ → Bool) (m : ℕ) i =>
      if b ≤ i ∧ i ≤ b+m then true else f i
    (∀ (b : ℤ) (f : ℤ → Bool) (m : ℕ), 2 ≤ m → f (b-1) = false → f (b+m+1) = false →
      R (C b (full b f m))
        (if m.Prime then C (b+m+2) (full b f m)
         else C (b+m.minFac) (fun i => if i=b+m.minFac-1 then false else full b f m i))
        (τ m)) →
    ∀ (b : ℤ) (f : ℤ → Bool) (n : ℕ), 2 ≤ n → f (b-1) = false → f (b+n+1) = false →
    let d := n.minFac
    let k := (n-d)/2
    let holes := fun t : ℕ => fun i : ℤ =>
      if ∃ h : ℕ, h < t ∧ i=b+d-1+2*h then false else full b f n i
    let tail := fun j : ℕ => ∑ h ∈ Finset.range j, τ (2*(h+1))
    let port := fun j : ℕ =>
      if j=k then C (b+n+2) (holes k) else C (b+d+2*j) (holes (j+1))
    d+2*k=n ∧ (k=0 ↔ n.Prime) ∧
    (∀ i : ℤ, holes k i =
      if b ≤ i ∧ i ≤ b+n then
        decide (¬ (b+d-1 ≤ i ∧ i ≤ b+n-3 ∧ (i-(b+d-1)) % 2=0)) else f i) ∧
    (∀ i ≤ k, 3*tail i + 4*i + (if i=0 then 0 else 6) = 4*i^3+18*i^2 ∧
      R (C b (full b f n)) (port i) (τ n + (tail k - tail (k-i)))) ∧
    (∀ i j, i ≤ j → j ≤ k → R (port i) (port j) (tail (k-i)-tail (k-j))) ∧
    R (C b (full b f n)) (C (b+n+2) (holes k)) (τ n + tail k)) := by
  intro A R C τ zero join t2 tt full hop b f n hn left right d k holes tail port
  obtain ⟨hd,eq,pr⟩ : 2 ≤ d ∧ d+2*k=n ∧ (k=0 ↔ n.Prime) := traceInit n hn
  have hh (t) (i : ℤ) : (∃ h : ℕ, h < t ∧ i=b+d-1+2*h) ↔
      b+d-1 ≤ i ∧ i ≤ b+d+2*t-3 ∧ (i-(b+d-1)) % 2 = 0 := by
    constructor
    · rintro ⟨h,p,q⟩;omega
    · intro p
      exact ⟨(i-(b+d-1)).toNat/2,by omega,by omega⟩
  have hnext (t : ℕ) : holes (t+1) = fun i => if i=b+d-1+2*t then false else holes t i := by
    funext i
    unfold holes
    simp only [hh,Nat.cast_add,Nat.cast_one]
    split_ifs <;> first | rfl | omega
  have hzero : holes 0 = full b f n := by
    funext i
    simp [holes]
  have inc (j : ℕ) : tail (j+1) = tail j + τ (2*(j+1)) := by
    unfold tail
    rw [Finset.sum_range_succ]
  have tzero : tail 0 = 0 := by simp [tail]
  have poly (i : ℕ) : 3*tail i + 4*i + (if i=0 then 0 else 6) = 4*i^3+18*i^2 := by
    induction i with
    | zero => simp [tzero]
    | succ i ih =>
      rw [inc,ite_eq_right (Nat.succ_ne_zero i)]
      by_cases hi : i = 0
      · subst i
        norm_num [tzero,t2]
      rw [ite_eq_right hi] at ih
      have m := tt (2*(i+1)) (by omega) (dvd_mul_right _ _)
      linarith only [m,ih]
  have first : R (C b (full b f n)) (port 0) (τ n) := by
    have a := hop b f n hn left right
    unfold port
    by_cases h : n.Prime
    · rw [ite_eq_left (pr.mpr h).symm,pr.mpr h,hzero]
      rwa [ite_eq_left h] at a
    rw [ite_eq_right (fun e => h (pr.mp e.symm)),hnext,hzero]
    rw [ite_eq_right h] at a
    simpa only [Nat.cast_zero,mul_zero,add_zero,d] using a
  have step (i : ℕ) (hi : i < k) : R (port i) (port (i+1)) (τ (2*(k-i))) := by
    let p : ℤ := b+d+2*i
    let m := 2*(k-i)
    have hm : 2 ≤ m := by unfold m;omega
    have endp : p + (m:ℤ) = b+n := by unfold p m;omega
    have pp : holes (i+1) (p-1) = false := by
      unfold holes
      rw [ite_eq_left (show ∃ h : ℕ, h < i+1 ∧ p-1 = b+d-1+2*h from ⟨i,by omega,by unfold p;omega⟩)]
    have last : holes (i+1) (p+m+1) = false := by
      rw [endp]
      unfold holes full
      split_ifs <;> first | rfl | exact right | omega
    have restore : full p (holes (i+1)) m = holes (i+1) := by
      funext u
      by_cases a : p ≤ u ∧ u ≤ p+m
      · change (if p ≤ u ∧ u ≤ p+m then true else holes (i+1) u) = _
        rw [ite_eq_left a]
        unfold holes full;unfold p at a
        split_ifs <;> first | rfl | omega
      · exact ite_eq_right a
    have run := hop p (holes (i+1)) m hm pp last
    rw [restore] at run
    have mf : m.minFac = 2 := (Nat.minFac_eq_two_iff m).mpr (dvd_mul_right _ _)
    unfold port
    rw [ite_eq_right hi.ne]
    by_cases a : i+1=k
    · have pm : m.Prime := by rw [show m=2 by unfold m;omega];exact Nat.prime_two
      rw [ite_eq_left a]
      rw [ite_eq_left pm,endp] at run
      exact (by simpa only [a] using run)
    · have pm : ¬m.Prime := fun u => by have := u.minFac_eq;unfold m at *;omega
      rw [ite_eq_right a,hnext (i+1)]
      rw [ite_eq_right pm,mf] at run
      have pe : b+d+2*((i+1:ℕ):ℤ) = p+(↑(2:ℕ):ℤ) := by unfold p;omega
      have po : b+d-1+2*((i+1:ℕ):ℤ) = p+(↑(2:ℕ):ℤ)-1 := by unfold p;omega
      rw [pe,po]
      exact run
  have seg (i j : ℕ) (ij : i ≤ j) (jk : j ≤ k) :
      tail (k-j) ≤ tail (k-i) ∧ R (port i) (port j) (tail (k-i)-tail (k-j)) := by
    induction j,ij using Nat.le_induction with
    | base => exact ⟨le_rfl,by rw [Nat.sub_self];exact zero _⟩
    | succ j ij ih =>
      obtain ⟨lt,r⟩ := ih (by omega)
      have e : tail (k-j) = tail (k-(j+1)) + τ (2*(k-j)) := by
        simpa only [show k-(j+1)+1=k-j by omega] using inc (k-(j+1))
      refine ⟨by omega,?_⟩
      have a := join _ _ _ _ _ r (step j jk)
      rwa [show tail (k-i)-tail (k-j)+τ (2*(k-j)) = tail (k-i)-tail (k-(j+1)) by omega] at a
  have path (i : ℕ) (hi : i ≤ k) := join _ _ _ _ _ first (seg 0 i (by omega) hi).2
  refine ⟨eq,pr,?_,fun i hi => ⟨poly i,path i hi⟩,fun i j a c => (seg i j a c).2,?_⟩
  · intro i
    unfold holes full
    simp only [hh]
    split_ifs <;> first | rfl | omega | (symm;rw [decide_eq_true_eq];omega) | (symm;rw [decide_eq_false_iff_not];omega)
  have final := path k le_rfl
  simpa only [port,ite_true,Nat.sub_zero,Nat.sub_self,tzero] using final
