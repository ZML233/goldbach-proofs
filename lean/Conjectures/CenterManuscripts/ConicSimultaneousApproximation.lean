import Mathlib

theorem Conjectures.CenterManuscripts.ConicSimultaneousApproximation : (by
  classical
  exact let V := ℤ × ℤ × ℤ; let H := fun x : V => max |x.1| (max |x.2.1| |x.2.2|); ∀ (x : V) (n : ℕ), 0 < n → ∃ (k : ℤ) (z : V), 0 < |k| ∧ |k| ≤ (n:ℤ)^3 ∧ H ((n:ℤ)*n^3*z.1-k*x.1,(n:ℤ)*n^3*z.2.1-k*x.2.1,(n:ℤ)*n^3*z.2.2-k*x.2.2) < (n:ℤ)^3) := by
  intro V H x n hn
  let D : ℤ := (n:ℤ)^3
  have hD : 0 < D := by unfold D; positivity
  have hp : 0 < (n:ℤ) := by exact_mod_cast hn
  let T := Fin (n^3+1)
  let q := fun (i : T) (a : ℤ) => (i.val:ℤ)*a / D
  let c := fun (i : T) (a : ℤ) => (⟨(q i a % n).toNat,by
    have := Int.emod_lt_of_pos (q i a) hp
    omega⟩ : Fin n)
  let f := fun i : T => (c i x.1,c i x.2.1,c i x.2.2)
  obtain ⟨i,j,hij,h⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp [T,pow_succ,mul_assoc])
  let k := (i.val:ℤ)-j.val
  let z := fun a : ℤ => q i a / n - q j a / n
  have hk : i.val ≠ j.val := fun e => hij (Fin.ext e)
  have hi : i.val < n^3+1 := i.isLt
  have hj : j.val < n^3+1 := j.isLt
  refine ⟨k,(z x.1,z x.2.1,z x.2.2),abs_pos.mpr (by unfold k; omega),abs_le.mpr ?_,?_⟩
  · unfold k
    have e : ((n:ℤ)^3) = ((n^3 : ℕ):ℤ) := by simp
    omega
  · have bound (a : ℤ) (he : c i a = c j a) : |(n:ℤ)*D*z a-k*a| < D := by
      have h1 := congrArg Fin.val he
      change (q i a % n).toNat = (q j a % n).toNat at h1
      have e : q i a % n = q j a % n := by
        have := Int.emod_nonneg (q i a) hp.ne'
        have := Int.emod_nonneg (q j a) hp.ne'
        omega
      have e2 : (n:ℤ) * z a = q i a - q j a := by
        unfold z
        rw [mul_sub]
        have h2 := Int.emod_add_mul_ediv (q i a) n
        have h3 := Int.emod_add_mul_ediv (q j a) n
        omega
      have e3 : (n:ℤ)*D*z a-k*a = (j.val:ℤ)*a % D - (i.val:ℤ)*a % D := by
        rw [mul_comm (n:ℤ) D,mul_assoc,e2]
        unfold q k
        linear_combination Int.emod_add_mul_ediv ((i.val:ℤ)*a) D - Int.emod_add_mul_ediv ((j.val:ℤ)*a) D
      rw [e3]
      apply abs_lt.mpr
      have hi1 := Int.emod_nonneg ((i.val:ℤ)*a) hD.ne'
      have hj1 := Int.emod_nonneg ((j.val:ℤ)*a) hD.ne'
      have hi2 := Int.emod_lt_of_pos ((i.val:ℤ)*a) hD
      have hj2 := Int.emod_lt_of_pos ((j.val:ℤ)*a) hD
      omega
    exact max_lt (bound _ (congrArg Prod.fst h)) (max_lt (bound _ (congrArg (fun u => u.2.1) h)) (bound _ (congrArg (fun u => u.2.2) h)))
