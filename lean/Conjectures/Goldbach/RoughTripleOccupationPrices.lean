import Mathlib

namespace ThreeWeights
noncomputable section
private def B (a b c : ℝ) : ℝ :=
  max (([a,b,c].foldr (fun x (F : ℝ → ℝ) (t : ℝ) => F (t+x) - F (t-x))
    (fun t => (max t 0)^2)) 0) 0

private theorem formula {a b c : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) (hc : b ≤ c) :
    B a b c = 8*a*b - 2*(max (a+b-c) 0)^2 := by
  have hh : max (a+b-c) 0 ≤ a := max_le (by linarith) ha
  have hp := le_max_right (a+b-c) 0
  have hn : 0 ≤ 8*a*b - 2*(max (a+b-c) 0)^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hb ha]
  unfold B
  simp only [List.foldr_cons,List.foldr_nil,zero_add,zero_sub]
  rw [max_eq_left (show 0 ≤ a+b+c by linarith),
      max_eq_left (show 0 ≤ a-b+c by linarith),
      max_eq_right (show a-b-c ≤ 0 by linarith),
      max_eq_left (show 0 ≤ -a+b+c by linarith),
      max_eq_right (show -a+b-c ≤ 0 by linarith),
      max_eq_right (show -a-b-c ≤ 0 by linarith)]
  have e : (max (-a-b+c) 0)^2 = (a+b-c)^2 - (max (a+b-c) 0)^2 := by
    rcases le_total (a+b-c) 0 with h|h
    · rw [max_eq_right h,max_eq_left (by linarith : 0 ≤ -a-b+c)]; ring
    · rw [max_eq_left h,max_eq_right (by linarith : -a-b+c ≤ 0)]; ring
  rw [e]
  conv_rhs => rw [← max_eq_left hn]
  congr 1
  ring

private theorem scale {a b c h : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) (hc : b ≤ c)
    (hh : 0 < h) :
    h^2 * B (a/h) (b/h) (c/h) = 8*a*b - 2*(max (a+b-c) 0)^2 := by
  rw [formula (by positivity) (div_le_div_of_nonneg_right hb hh.le)
    (div_le_div_of_nonneg_right hc hh.le),← add_div,← sub_div,
    show max ((a+b-c)/h) 0 = max (a+b-c) 0 /h by
      rw [← max_div_div_right hh.le,zero_div]]
  field_simp

private theorem lower {a b c : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) (hc : b ≤ c)
    (hs : a+b+c = 1) (ht : c ≤ a+b) :
    (1/4 ≤ a → 1/2 ≤ B a b c) ∧ (1/5 ≤ a → 12/25 ≤ B a b c) := by
  rw [formula ha hb hc, max_eq_left (by linarith : 0 ≤ a+b-c)]
  have h (h' : 1/4 ≤ a) : 1/2 ≤ 8*a*b - 2*(a+b-c)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h') (show 0 ≤ 1/3-a by linarith),
      show 8*a*b - 2*(a+b-c)^2 = 4*a-6*a^2-2*(c-b)^2 by
        linear_combination 4*a*hs,
      show (c-b)^2 ≤ (1-3*a)^2 by nlinarith]
  refine ⟨h,fun h5 => ?_⟩
  rcases le_total (1/4) a with h4|h4
  · linarith [h h4]
  have hid : 8*a*b - 2*(a+b-c)^2 = 4*a-6*a^2-2*(c-b)^2 := by
    linear_combination 4*a*hs
  nlinarith [mul_nonneg (sub_nonneg.mpr h5) (show 0 ≤ 3/10-a by linarith),
    show (c-b)^2 ≤ a^2 by nlinarith]
end
end ThreeWeights
open ThreeWeights
set_option maxHeartbeats 1800000 in

theorem Conjectures.Goldbach.RoughTripleOccupationPrices : (by
  classical
  exact
    let X := fun n : ℕ => n.primeFactorsList.map (fun p => Real.log (p:ℝ) / Real.log (n:ℝ))
    let b := fun n : ℕ => max (((X n).foldr
      (fun x (F : ℝ → ℝ) (t : ℝ) => F (t+x) - F (t-x)) (fun t : ℝ => (max t 0)^2)) 0) 0
    let a := fun N n : ℕ =>
      if ¬ n.Prime ∧ n.minFac^3 < N ∧ N ≤ n.minFac^4 then (1/2:ℝ) else 0
    let s := fun N n : ℕ =>
      if ∃ u v w : ℕ, u.Prime ∧ v.Prime ∧ w.Prime ∧ u < v ∧ v < w ∧
        n = u*v*w ∧ u^4 ≤ N ∧ N < u^5 ∧ N < (u*v)^2 ∧
        (u*v).Coprime N ∧ N < 3*n ∧ 3*n < 2*N then (12/25:ℝ) else 0
    let u := fun N m : ℕ => Real.log (m:ℝ)/Real.log (N:ℝ)
    let P := fun x y : ℝ =>
      if x < 0.232 then (if y < 0.29 then (0.054368:ℝ) else 0.125056)
      else if x < 0.29 then (if y < 0.29 then 0.1216 else 0.1554)
      else 1/6
    ∀ N n q r p : ℕ, 2 ≤ n → n < N → (N-n).Prime → n.primeFactorsList = [q,r,p] →
      0.9 ≤ u N n → (a N n ≠ 0 ∨ s N n ≠ 0) →
      25/128 ≤ u N q ∧ 1/4 ≤ u N r ∧ 0.29 ≤ u N p ∧
      p^2 < n ∧ 0 ≤ b n - a N n - s N n ∧
      b n - a N n - s N n ≤ P (u N q) (u N r) + 8*(1-u N n)) := by
  classical
  intro X b a s u P N n q r p hn hN hprime hl h9 hz'
  let α := Real.log (q:ℝ) / Real.log N
  let β := Real.log (r:ℝ) / Real.log N
  let γ := Real.log (p:ℝ) / Real.log N
  let h := Real.log (n:ℝ) / Real.log N
  change 0.9 ≤ h at h9
  change 25/128 ≤ α ∧ 1/4 ≤ β ∧ 0.29 ≤ γ ∧ p^2 < n ∧ 0 ≤ b n - a N n - s N n ∧
    b n - a N n - s N n ≤ P α β + 8*(1-h)
  have hN0 : 0 < N := by omega
  have hz : n ≠ 0 := by omega
  have hq : q.Prime := Nat.prime_of_mem_primeFactorsList (n:=n) (by simp [hl])
  have hr : r.Prime := Nat.prime_of_mem_primeFactorsList (n:=n) (by simp [hl])
  have hp : p.Prime := Nat.prime_of_mem_primeFactorsList (n:=n) (by simp [hl])
  have he : n = q*r*p := by
    have hx := Nat.prod_primeFactorsList hz
    rw [hl] at hx
    simpa [mul_assoc] using hx.symm
  have ord := (Nat.primeFactorsList_sorted n).pairwise
  rw [hl] at ord
  simp at ord
  have hqr : q ≤ r := by omega
  have hrp : r ≤ p := by omega
  have hq2 := hq.two_le
  have hr2 := hr.two_le
  have hp2 := hp.two_le
  have hnp : ¬n.Prime := by
    intro h
    rw [Nat.primeFactorsList_prime h] at hl
    simp at hl
  have hmf : n.minFac = q := by
    have ha := (Nat.mem_primeFactorsList hz).mpr ⟨Nat.minFac_prime (by omega),Nat.minFac_dvd n⟩
    simp [hl] at ha
    have hb := Nat.minFac_le_of_dvd hq2 (show q ∣ n by rw [he]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    omega
  have h3 : q^3 < N := lt_of_le_of_lt (by rw [he,pow_succ,sq]; gcongr; omega) hN
  have ha : a N n = if N ≤ q^4 then 1/2 else 0 := by simp [a,hmf,hnp,h3]
  let C := N < q^5 ∧ q < r ∧ r < p ∧ N < 3*n ∧ 3*n < 2*N
  have hs : s N n = if q^4 < N ∧ N < (q*r)^2 ∧ C then 12/25 else 0 := by
    unfold s
    suffices hh : (∃ u v w : ℕ, u.Prime ∧ v.Prime ∧ w.Prime ∧ u < v ∧ v < w ∧
        n = u*v*w ∧ u^4 ≤ N ∧ N < u^5 ∧ N < (u*v)^2 ∧
        (u*v).Coprime N ∧ N < 3*n ∧ 3*n < 2*N) ↔ (q^4 < N ∧ N < (q*r)^2 ∧ C) by simp only [hh]
    constructor
    · rintro ⟨x,y,z,hx,hy,hw,hxy,hyz,hnx,hh,hh',hm,hcop,ht,ht'⟩
      have hhx : [x,y,z] = n.primeFactorsList := by
        apply List.Perm.eq_of_pairwise (le:=fun a b : ℕ => a ≤ b) (fun _ _ _ _ => le_antisymm)
          (by simp;omega) (Nat.primeFactorsList_sorted n).pairwise
        apply Nat.primeFactorsList_unique (by simp [hnx,mul_assoc])
        simp [hx,hy,hw]
      rw [hl] at hhx
      simp only [List.cons.injEq] at hhx
      obtain ⟨rfl,rfl,rfl,_⟩ := hhx
      refine ⟨lt_of_le_of_ne hh ?_,hm,hh',hxy,hyz,ht,ht'⟩
      intro hxN
      exact hx.coprime_iff_not_dvd.mp (Nat.coprime_mul_iff_left.mp hcop).1
        (hxN ▸ dvd_pow_self _ (by decide : 4 ≠ 0))
    · rintro ⟨h4,hqr',hu,hqr2,hrp2,hn3,h3n⟩
      refine ⟨q,r,p,hq,hr,hp,hqr2,hrp2,he,h4.le,hu,hqr',?_,hn3,h3n⟩
      have hb : 2*r ≤ n := by rw [he]; nlinarith [Nat.mul_le_mul_right r hq2]
      have good (x : ℕ) (hx : x.Prime) (hle : x ≤ r) (hd : x ∣ n) : x.Coprime N := by
        apply hx.coprime_iff_not_dvd.mpr
        intro hdN
        have := (hprime.dvd_iff_eq hx.ne_one).mp (Nat.dvd_sub hdN hd)
        omega
      rw [Nat.coprime_mul_iff_left]
      exact ⟨good q hq hqr (by rw [he]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _),
        good r hr le_rfl (by rw [he]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)⟩
  have L : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have L' : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have pos : 0 < h := div_pos L' L
  have hi : h ≤ 1 := (div_le_one L).mpr (Real.log_le_log (by positivity) (by exact_mod_cast hN.le))
  have ha0 : 0 ≤ α := div_nonneg (Real.log_natCast_nonneg _) L.le
  have hab : α ≤ β := div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by exact_mod_cast hqr)) L.le
  have hbc : β ≤ γ := div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by exact_mod_cast hrp)) L.le
  have es : α+β+γ = h := by
    unfold α β γ h
    rw [← add_div,← add_div,he,Nat.cast_mul,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
  have hb : b n = B (α/h) (β/h) (γ/h) := by
    have aux (x : ℝ) : x / Real.log N / h = x / Real.log n := by unfold h; field_simp
    unfold b X α β γ
    rw [hl,aux,aux,aux]
    rfl
  have lb := lower (div_nonneg ha0 pos.le) (div_le_div_of_nonneg_right hab pos.le)
    (div_le_div_of_nonneg_right hbc pos.le) (by rw [← add_div,← add_div,es,div_self pos.ne'])
  have eqn := scale ha0 hab hbc pos
  rw [← hb] at eqn
  have hb0 : 0 ≤ b n := le_max_right _ _
  have L2 (k : ℕ) : N < q^k → 1 < k*α := by
    intro hk
    have hlg := Real.log_lt_log (by positivity : 0 < (N:ℝ))
      (show (N:ℝ) < (q:ℝ)^k by exact_mod_cast hk)
    rw [Real.log_pow] at hlg
    unfold α
    rw [← mul_div_assoc,lt_div_iff₀ L,one_mul]
    exact hlg
  have cond := fun hc : γ ≤ α+β => lb (by rw [← add_div]; gcongr)
  have hxy : N ≤ (q*r)^2 := by
    by_cases hn4 : N ≤ q^4
    · apply le_trans hn4
      rw [show q^4 = (q*q)^2 by ring]
      gcongr
    · by_contra hne
      simp [ha,hs,hn4,not_lt.mpr (le_of_not_ge hne)] at hz'
  have hpqr : p < q*r := by
    have hlt := hN.trans_le hxy
    rw [he, sq] at hlt
    exact Nat.lt_of_mul_lt_mul_left hlt
  have hsqp : p^2 < n := by rw [he,sq]; gcongr
  have hy := Real.log_le_log (by positivity : 0 < (N:ℝ))
        (show (N:ℝ) ≤ ((q:ℝ)*r)^2 by exact_mod_cast hxy)
  rw [Real.log_pow,Nat.cast_ofNat,Real.log_mul (by positivity) (by positivity)] at hy
  have hqrH : 1/2 ≤ α+β := by unfold α β; rw [← add_div,le_div_iff₀ L]; linarith
  have hc : γ ≤ α+β := by linarith
  rw [max_eq_left (sub_nonneg.mpr hc)] at eqn
  have bcap : b n ≤ 2-4*(α^2+β^2+γ^2) := by
    have foo : h^2 * (b n - 2) = -4*(α^2+β^2+γ^2) := by
      rw [mul_sub,eqn,← es]; ring
    have hle : b n ≤ 2 := by
      by_contra! ng
      have cx := mul_pos (sq_pos_of_pos pos) (sub_pos.mpr ng)
      rw [foo] at cx
      exact (not_lt_of_ge (show -4*(α^2+β^2+γ^2) ≤ 0 by
        nlinarith [sq_nonneg α,sq_nonneg β,sq_nonneg γ])) cx
    nlinarith only [foo,mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ 1-h^2 by nlinarith)]
  refine ⟨?_,by linarith,by linarith,hsqp,?_⟩
  · by_cases hn4 : N ≤ q^4
    · have hlg := Real.log_le_log (by positivity : 0 < (N:ℝ))
        (show (N:ℝ) ≤ (q:ℝ)^4 by exact_mod_cast hn4)
      rw [Real.log_pow,Nat.cast_ofNat] at hlg
      unfold α; rw [le_div_iff₀ L]; linarith
    · have hC : C := by by_contra he'; simp [ha,hs,hn4,he'] at hz'
      have h5 := L2 5 hC.1
      norm_num only [Nat.cast_ofNat] at h5
      linarith
  rw [ha,hs]
  have ht : 0 ≤ 1-h := by linarith
  by_cases h4 : N ≤ q^4
  · have hlg := Real.log_le_log (by positivity : 0 < (N:ℝ))
        (show (N:ℝ) ≤ (q:ℝ)^4 by exact_mod_cast h4)
    rw [Real.log_pow,Nat.cast_ofNat] at hlg
    have hα : 1/4 ≤ α := (le_div_iff₀ L).mpr (by linarith)
    have lo := (cond hc).1 ((le_div_iff₀ pos).mpr (by linarith))
    rw [← hb] at lo
    simp only [h4,not_lt.mpr h4,false_and,ite_true,ite_false,sub_zero]
    refine ⟨sub_nonneg.mpr lo,?_⟩
    simp only [P,ite_eq_right (show ¬α < 0.232 by linarith)]
    split
    · rename_i ha'
      split
      · rename_i hb'
        linarith only [ha',hb',bcap,es,ht,sq_nonneg (α-0.29),sq_nonneg (β-0.29),sq_nonneg (γ-0.42)]
      · linarith only [ha',bcap,es,ht,sq_nonneg (α-0.29),sq_nonneg (β-0.355),sq_nonneg (γ-0.355)]
    · nlinarith only [bcap,es,ht,sq_nonneg (α-1/3),sq_nonneg (β-1/3),sq_nonneg (γ-1/3)]
  · have hu := lt_of_not_ge h4
    have hC : C := by by_contra he'; simp [ha,hs,h4,he'] at hz'
    have h5 := L2 5 hC.1
    norm_num only [Nat.cast_ofNat] at h5
    have hlg := Real.log_lt_log (by positivity : 0 < (q:ℝ)^4)
      (show (q:ℝ)^4 < (N:ℝ) by exact_mod_cast hu)
    rw [Real.log_pow,Nat.cast_ofNat] at hlg
    have hα : α ≤ 1/4 := (div_le_iff₀ L).mpr (by linarith)
    have lo := (cond hc).2 ((le_div_iff₀ pos).mpr (by linarith))
    rw [← hb] at lo
    have hxy' : N < (q*r)^2 := by by_contra he'; simp [ha,hs,h4,he'] at hz'
    simp only [h4,hu,hxy',hC,true_and,ite_true,ite_false,sub_zero]
    refine ⟨sub_nonneg.mpr lo,?_⟩
    simp only [P,ite_eq_left (show α < 0.29 by linarith)]
    split
    · rename_i ha'
      split
      · rename_i hb'
        linarith only [ha',hb',bcap,es,ht,sq_nonneg (α-0.232),sq_nonneg (β-0.29),sq_nonneg (γ-0.478)]
      · linarith only [ha',bcap,es,ht,sq_nonneg (α-0.232),sq_nonneg (β-0.384),sq_nonneg (γ-0.384)]
    · split
      · rename_i hb'
        linarith only [hα,hb',bcap,es,ht,sq_nonneg (α-0.25),sq_nonneg (β-0.29),sq_nonneg (γ-0.46)]
      · linarith only [hα,bcap,es,ht,sq_nonneg (α-0.25),sq_nonneg (β-0.375),sq_nonneg (γ-0.375)]
