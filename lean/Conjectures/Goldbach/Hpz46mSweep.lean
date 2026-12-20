import Mathlib

open Finset

theorem Conjectures.Goldbach.Hpz46mSweep : (by
  classical
  exact
    ∀ (M a b : ℕ), a ≤ b → b < M →
      2 * (∑ k ∈ Finset.Ico 1 M, ((k*b)/M - (k*a)/M)) + Nat.gcd a M =
        (M-1)*(b-a) + Nat.gcd b M) := by
  classical
  intro M a b ha hb
  have hm : 0 < M := by omega
  have eq (x : ℕ) :
      2*(∑ k ∈ Ico 1 M, k*x/M)+(M-1)+1 = (M-1)*x + Nat.gcd x M := by
    let g := Nat.gcd x M
    let d := M/g
    have hg : 0 < g := Nat.gcd_pos_of_pos_right x hm
    have he : g*d=M := Nat.mul_div_cancel' (Nat.gcd_dvd_right x M)
    have hd : 0 < d := Nat.pos_of_mul_pos_left (he.symm ▸ hm)
    have dv (k : ℕ) : M ∣ k*x ↔ d ∣ k := by
      rw [mul_comm k x,← dvd_gcd_mul_iff_dvd_mul]
      change M ∣ Nat.gcd M x * k ↔ _
      rw [Nat.gcd_comm]
      change M ∣ g*k ↔ _
      rw [← he]
      exact Nat.mul_dvd_mul_iff_left hg
    have hv : ((Ico 1 M).filter (fun k => M ∣ k*x)).card = g-1 := by
      have hi : (Ico 1 M).filter (fun k => M ∣ k*x) = (Ico 1 g).image (fun i => d*i) := by
        ext k
        rw [mem_filter,mem_Ico,dv,mem_image]
        constructor
        · rintro ⟨⟨hl,hu⟩,i,rfl⟩
          refine ⟨i,mem_Ico.mpr ⟨?_,?_⟩,rfl⟩
          · by_contra! h
            rw [show i=0 by omega,mul_zero] at hl
            omega
          exact (Nat.mul_lt_mul_left hd).mp (by rw [mul_comm d g,he];exact hu)
        rintro ⟨i,hi,rfl⟩
        obtain ⟨hl,hu⟩ := mem_Ico.mp hi
        exact ⟨⟨Nat.mul_pos hd hl,by rw [← he,mul_comm g d];exact Nat.mul_lt_mul_of_pos_left hu hd⟩,
          dvd_mul_right _ _⟩
      rw [hi,card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hd h),Nat.card_Ico]
    have step (k : ℕ) (hk : k ∈ Ico 1 M) :
        k*x/M + (M-k)*x/M + 1 = x + if M ∣ k*x then 1 else 0 := by
      have hx : k*x+(M-k)*x=M*x := by rw [← add_mul,Nat.add_sub_of_le (mem_Ico.mp hk).2.le]
      have hs := Nat.mod_add_div (k*x) M
      have ht := Nat.mod_add_div ((M-k)*x) M
      have hl := Nat.mod_lt (k*x) hm
      have hu := Nat.mod_lt ((M-k)*x) hm
      have hh : (k*x % M+(M-k)*x % M) % M=0 := by rw [← Nat.add_mod,hx,Nat.mul_mod_right]
      have h1 := Nat.mod_add_div (k*x % M+(M-k)*x % M) M
      have h2 : (k*x % M+(M-k)*x % M)/M < 2 := (Nat.div_lt_iff_lt_mul hm).mpr (by omega)
      apply Nat.eq_of_mul_eq_mul_left hm
      split
      · rename_i hh'
        have := Nat.mod_eq_zero_of_dvd hh'
        rw [Nat.div_eq_of_lt (by omega : k*x % M+(M-k)*x % M < M),mul_zero] at h1
        simp only [mul_add,mul_one]
        omega
      rename_i hh'
      have : k*x % M ≠ 0 := fun h => hh' (Nat.dvd_of_mod_eq_zero h)
      have hf : 1 ≤ (k*x % M+(M-k)*x % M)/M := by
        by_contra! hn
        rw [show (k*x % M+(M-k)*x % M)/M=0 from Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hn),mul_zero] at h1
        omega
      rw [show (k*x % M+(M-k)*x % M)/M=1 by omega,mul_one] at h1
      simp only [mul_add,mul_one,add_zero]
      omega
    have hs := sum_congr (s₁:=Ico 1 M) rfl step
    have hr := sum_Ico_reflect (fun i => i*x/M) 1 (m:=M) (n:=M) (by omega)
    rw [show M+1-M=1 by omega,show M+1-1=M by omega] at hr
    simp only [sum_add_distrib,hr,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ico] at hs
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,hv] at hs
    simp only [Nat.cast_id] at hs
    unfold g at *
    omega
  have he := sum_tsub_distrib (s:=Ico 1 M) (f:=fun k => k*b/M) (g:=fun k => k*a/M)
    (fun i _ => Nat.div_le_div_right (Nat.mul_le_mul_left i ha))
  rw [he,Nat.mul_sub,Nat.mul_sub]
  have hxa := eq a
  have hxb := eq b
  have hc := Nat.mul_le_mul_left (M-1) ha
  have hd := sum_le_sum (s:=Ico 1 M) (f:=fun k => k*a/M) (g:=fun k => k*b/M)
    (fun i _ => Nat.div_le_div_right (Nat.mul_le_mul_left i ha))
  omega
