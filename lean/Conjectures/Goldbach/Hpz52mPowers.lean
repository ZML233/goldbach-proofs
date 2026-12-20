import Mathlib

theorem Conjectures.Goldbach.Hpz52mPowers : (by
  classical
  exact
    ∀ (S : Finset ℕ) (k H p : ℕ), 2 ≤ k → (∀ q ∈ S, 0 < q) → p ∈ S →
      2*k*p^(k-1) * (∑ q ∈ S, (H - Nat.dist (p^k) (q^k))) ≤
        2*k*p^(k-1)*H + (k+1)*H^2) := by
  classical
  intro S k H p hk hpS hp
  have tent (H d : ℕ) (hd : 0 < d) (L : Finset ℕ) (hL : ∀ i ∈ L, 0 < i) :
      2*d * (∑ i ∈ L, (H-d*i)) ≤ H^2 := by
    let m := H/d
    let B := L.filter (fun i => d*i ≤ H)
    have hsum : (∑ i ∈ L, (H-d*i)) = ∑ i ∈ B, (H-d*i) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      by_cases h : d*i ≤ H
      · simp [h]
      · have he : H-d*i=0 := Nat.sub_eq_zero_of_le (le_of_not_ge h)
        simp [h, he]
    have reindex : (∑ i ∈ B, (H-d*i)) = ∑ j ∈ B.image (fun i => i-1), (H-d*(j+1)) := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl (fun i hi => ?_)
        have hp := hL i (Finset.mem_filter.mp hi).1
        rw [show i-1+1=i by omega]
      · intro i hi j hj hij
        have hp := hL i (Finset.mem_filter.mp hi).1
        have hq := hL j (Finset.mem_filter.mp hj).1
        change i-1 = j-1 at hij
        omega
    have sub : B.image (fun i => i-1) ⊆ Finset.range m := by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨hiL,hiB⟩ := Finset.mem_filter.mp hi
      have hp := hL i hiL
      have hm : i ≤ m := (Nat.le_div_iff_mul_le hd).mpr (by simpa [Nat.mul_comm] using hiB)
      exact Finset.mem_range.mpr (by omega)
    have bound := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => H-d*(j+1)) sub
      (fun j _ _ => Nat.zero_le (H-d*(j+1)))
    have hs : (∑ i ∈ L, (H-d*i)) ≤ ∑ j ∈ Finset.range m, (H-d*(j+1)) := by
      rw [hsum,reindex]
      exact bound
    refine (Nat.mul_le_mul_left (2*d) hs).trans ?_
    have castSum : ((∑ j ∈ Finset.range m, (H-d*(j+1)) : ℕ) : ℤ) =
        ∑ j ∈ Finset.range m, ((H : ℤ)-(d : ℤ)*((j : ℤ)+1)) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hjm : j+1 ≤ m := Finset.mem_range.mp hj
      have hle : d*(j+1) ≤ H := by
        have hh := (Nat.le_div_iff_mul_le hd).mp hjm
        simpa [Nat.mul_comm] using hh
      rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have lin (a : ℕ) : (2 : ℤ)*(∑ j ∈ Finset.range a, ((H : ℤ)-(d : ℤ)*((j : ℤ)+1))) =
        (a : ℤ)*(2*H-(d : ℤ)*((a : ℤ)+1)) := by
      induction a with
      | zero => simp
      | succ a ih =>
        rw [Finset.sum_range_succ, Nat.cast_succ]
        linear_combination ih
    have hz : (2 : ℤ)*(d : ℤ) * ((∑ j ∈ Finset.range m, (H-d*(j+1)) : ℕ) : ℤ) ≤ (H : ℤ)^2 := by
      rw [castSum, show ∀ v : ℤ, 2*(d : ℤ)*v = (d : ℤ)*(2*v) by intro v; ring, lin]
      nlinarith only [sq_nonneg ((H : ℤ)-(d : ℤ)*(m : ℤ)),
        mul_nonneg (sq_nonneg (d : ℤ)) (Nat.cast_nonneg m)]
    exact_mod_cast hz
  let a := p^(k-1)
  let D := k*a
  have ha : 0 < a := pow_pos (hpS p hp) _
  have hD : 0 < D := Nat.mul_pos (by omega) ha
  have above (q : ℕ) (hq : p < q) : D*(q-p) ≤ Nat.dist (p^k) (q^k) := by
    rw [Nat.dist_eq_sub_of_le (Nat.pow_le_pow_left hq.le k), ← geom_sum₂_mul_of_ge hq.le k]
    apply Nat.mul_le_mul_right
    calc
      D = ∑ _i ∈ Finset.range k, a := by
        simp [D]
      _ ≤ ∑ i ∈ Finset.range k, q^i*p^(k-1-i) := by
        refine Finset.sum_le_sum (fun i hi => ?_)
        have hil := Finset.mem_range.mp hi
        change p^(k-1) ≤ q^i*p^(k-1-i)
        calc
          _ = p^i*p^(k-1-i) := by rw [← pow_add, show i+(k-1-i)=k-1 by omega]
          _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hq.le i)
  have below (q : ℕ) (hq : q < p) : a*(p-q) ≤ Nat.dist (p^k) (q^k) := by
    rw [Nat.dist_eq_sub_of_le_right (Nat.pow_le_pow_left hq.le k), ← geom_sum₂_mul_of_ge hq.le k]
    apply Nat.mul_le_mul_right
    have hkm : k-1 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
    have ht := Finset.single_le_sum (f := fun i => p^i*q^(k-1-i))
      (fun i _ => Nat.zero_le (p^i*q^(k-1-i))) hkm
    simpa only [Nat.sub_self, pow_zero, mul_one, a] using ht
  let W (q : ℕ) := H - Nat.dist (p^k) (q^k)
  have side (U : Finset ℕ) (f : ℕ → ℕ) (d : ℕ) (hd : 0 < d)
      (hpos : ∀ q ∈ U, 0 < f q) (hinj : Set.InjOn f U)
      (hbound : ∀ q ∈ U, d*f q ≤ Nat.dist (p^k) (q^k)) :
      2*d * (∑ q ∈ U, W q) ≤ H^2 := by
    have hlim : (∑ q ∈ U, W q) ≤ ∑ q ∈ U, (H-d*f q) :=
      Finset.sum_le_sum (fun q hq => Nat.sub_le_sub_left (hbound q hq) H)
    have himg : ∀ i ∈ U.image f, 0 < i := by
      intro i hi
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hi
      exact hpos q hq
    calc
      _ ≤ 2*d * (∑ q ∈ U, (H-d*f q)) := Nat.mul_le_mul_left _ hlim
      _ = 2*d * (∑ i ∈ U.image f, (H-d*i)) := by rw [Finset.sum_image hinj]
      _ ≤ _ := tent H d hd (U.image f) himg
  let U := (S.erase p).filter (fun q => p < q)
  let L := (S.erase p).filter (fun q => ¬p < q)
  have hi (q : ℕ) (hq : q ∈ U) : p < q := (Finset.mem_filter.mp hq).2
  have lo (q : ℕ) (hq : q ∈ L) : q < p := by
    obtain ⟨hE,hn⟩ := Finset.mem_filter.mp hq
    have he := (Finset.mem_erase.mp hE).1
    omega
  have hu : 2*D * (∑ q ∈ U, W q) ≤ H^2 := by
    apply side U (fun q => q-p) D hD (fun q hq => by have h := hi q hq; omega) _
      (fun q hq => above q (hi q hq))
    intro q hq r hr he
    have hq' := hi q hq
    have hr' := hi r hr
    dsimp only at he
    omega
  have hl : 2*a * (∑ q ∈ L, W q) ≤ H^2 := by
    apply side L (fun q => p-q) a ha (fun q hq => by have h := lo q hq; omega) _
      (fun q hq => below q (lo q hq))
    intro q hq r hr he
    have hq' := lo q hq
    have hr' := lo r hr
    dsimp only at he
    omega
  have hWH : W p = H := by simp [W]
  have hpart : (∑ q ∈ U, W q) + (∑ q ∈ L, W q) = ∑ q ∈ S.erase p, W q :=
    Finset.sum_filter_add_sum_filter_not (S.erase p) (fun q => p < q) W
  have htotal : (∑ q ∈ S, W q) = H + ((∑ q ∈ U, W q) + ∑ q ∈ L, W q) := by
    rw [hpart, Nat.add_comm H, ← hWH]
    exact (Finset.sum_erase_add S W hp).symm
  simp only [mul_assoc (2 : ℕ) k (p^(k-1))]
  change 2*D * (∑ q ∈ S, W q) ≤ 2*D*H + (k+1)*H^2
  rw [htotal]
  calc
    _ = 2*D*H + (2*D * (∑ q ∈ U, W q) + k*(2*a * (∑ q ∈ L, W q))) := by
      dsimp only [D]
      ring
    _ ≤ 2*D*H + (H^2+k*H^2) := Nat.add_le_add le_rfl (Nat.add_le_add hu (Nat.mul_le_mul_left k hl))
    _ = _ := by ring
