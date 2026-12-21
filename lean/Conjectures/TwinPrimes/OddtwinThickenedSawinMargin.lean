import Mathlib

open Finset
namespace OddMargin44
noncomputable section

lemma rational {q : ℝ} (a b L U K : ℕ) (hb : 0 < b) (hK : 0 < K)
    (hq : (L:ℝ) ≤ q) (hp : a^K ≤ L^U*b^K) :
    (a:ℝ) / b ≤ q ^ ((U:ℝ)/K) := by
  have hq' := (Nat.cast_nonneg L).trans hq
  have hk : 0 < (K:ℝ) := by exact_mod_cast hK
  apply (Real.rpow_le_rpow_iff (by positivity) (by positivity) hk).mp
  rw [← Real.rpow_mul hq',div_mul_cancel₀ _ hk.ne',Real.rpow_natCast,Real.rpow_natCast,div_pow]
  apply (div_le_iff₀ (by positivity : 0 < (b:ℝ)^K)).mpr
  exact le_trans (by exact_mod_cast hp : (a:ℝ)^K ≤ (L:ℝ)^U*(b:ℝ)^K)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hq _) (by positivity))

lemma choose {p q a b : ℝ} (hp : 0 < p) (hp' : p < 1) (hq : 1 ≤ q)
    (ha : 1/p ≤ q^a) (hb : 1/(1-p) ≤ q^b)
    (n k : ℕ) (hk : k ≤ n) :
    (n.choose k : ℝ) ≤ q^(a*k+b*((n:ℝ)-k)) := by
  have hx : 0 < q := zero_lt_one.trans_le hq
  have hd := sub_pos.mpr hp'
  have h := single_le_sum (s := range (n+1))
    (f := fun j => p^j*(1-p)^(n-j)*(n.choose j:ℝ)) (fun _ _ => by positivity)
    (mem_range.mpr (Nat.lt_succ_of_le hk))
  rw [← add_pow,add_sub_cancel,one_pow] at h
  rw [← Nat.cast_sub hk,Real.rpow_add hx,Real.rpow_mul_natCast hx.le,Real.rpow_mul_natCast hx.le]
  refine le_trans ?_ (mul_le_mul (pow_le_pow_left₀ (by positivity) ha k)
    (pow_le_pow_left₀ (by positivity) hb (n-k)) (by positivity) (by positivity))
  rw [div_pow,div_pow,one_pow,one_pow,div_mul_div_comm,one_mul,le_div_iff₀ (by positivity),mul_comm]
  exact h

lemma fit1087 (q : ℝ) (h : 1087 ≤ q) :
    (∀ n k : ℕ, k ≤ n → (n.choose k : ℝ) ≤ q^((89/1039:ℝ)*k+(119/1039:ℝ)*((n:ℝ)-k))) ∧
    (∀ n k : ℕ, k ≤ n → (n.choose k : ℝ) ≤ q^((39/1039:ℝ)*k+(218/1039:ℝ)*((n:ℝ)-k))) := by
  have hq : 1 ≤ q := by linarith
  have hh : ((1087:ℕ):ℝ) ≤ q := by exact_mod_cast h
  constructor
  · apply choose (p := 11/20) (by norm_num) (by norm_num) hq
    · convert rational 20 11 1087 89 1039 (by decide) (by decide) hh (by decide +kernel) using 1; norm_num
    · convert rational 20 9 1087 119 1039 (by decide) (by decide) hh (by decide +kernel) using 1; norm_num
  · apply choose (p := 10/13) (by norm_num) (by norm_num) hq
    · convert rational 13 10 1087 39 1039 (by decide) (by decide) hh (by decide +kernel) using 1; norm_num
    · convert rational 13 3 1087 218 1039 (by decide) (by decide) hh (by decide +kernel) using 1; norm_num

lemma fit625 (q : ℝ) (h : 625 ≤ q) :
    (∀ n k : ℕ, k ≤ n → (n.choose k : ℝ) ≤ q^((12/147:ℝ)*k+(21/147:ℝ)*((n:ℝ)-k))) ∧
    (∀ n k : ℕ, k ≤ n → (n.choose k : ℝ) ≤ q^((7/147:ℝ)*k+(31/147:ℝ)*((n:ℝ)-k))) := by
  have hq : 1 ≤ q := by linarith
  have hh : ((625:ℕ):ℝ) ≤ q := by exact_mod_cast h
  constructor
  · apply choose (p := 3/5) (by norm_num) (by norm_num) hq
    · convert rational 5 3 625 12 147 (by decide) (by decide) hh (by decide +kernel) using 1; norm_num
    · convert rational 5 2 625 21 147 (by decide) (by decide) hh (by decide +kernel) using 1; norm_num
  · apply choose (p := 20/27) (by norm_num) (by norm_num) hq
    · convert rational 27 20 625 7 147 (by decide) (by decide) hh (by decide +kernel) using 1; norm_num
    · convert rational 27 7 625 31 147 (by decide) (by decide) hh (by decide +kernel) using 1; norm_num

def cutoff (N m n : ℕ) := (((N-m:ℕ):ℝ) / 2) - 1/20000*(n:ℝ) + 1

lemma two {q a b c e : ℝ} (hq : 1 ≤ q) {d m N n : ℕ}
    (fit : (∀ n k : ℕ, k ≤ n → (n.choose k : ℝ) ≤ q^(a*k+b*((n:ℝ)-k))) ∧
    (∀ n k : ℕ, k ≤ n → (n.choose k : ℝ) ≤ q^(c*k+e*((n:ℝ)-k))))
    (hd : d < m) (hm : 2 ≤ m) (hN : m ≤ N)
    (hb : ∀ (X Y : ℝ), X ≤ d → (2:ℝ) ≤ Y → Y ≤ 3 →
      a*X+b*(m-X)+c*(2*m-Y)+e*(N-m-d+X-2+Y) ≤ cutoff N m n)
    (j l : ℕ) (hj : j ≤ d) (hl : 2 ≤ l) (hl' : l ≤ 3) :
    (m.choose j : ℝ) * ((N-d+j+m-2).choose (2*m-l):ℝ) ≤ q^cutoff N m n := by
  have hp := zero_lt_one.trans_le hq
  by_cases h : 2*m-l ≤ N-d+j+m-2
  · refine (mul_le_mul (fit.1 m j (by omega)) (fit.2 _ _ h)
      (Nat.cast_nonneg _) (by positivity)).trans ?_
    rw [← Real.rpow_add hp]
    apply Real.rpow_le_rpow_of_exponent_le hq
    rw [Nat.cast_sub (by omega : l ≤ 2*m),Nat.cast_sub (by omega : 2 ≤ N-d+j+m),
      Nat.cast_add,Nat.cast_add,Nat.cast_sub (by omega : d ≤ N)]
    push_cast
    linarith only [hb j l (by exact_mod_cast hj) (by exact_mod_cast hl) (by exact_mod_cast hl')]
  rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge h),Nat.cast_zero,mul_zero]
  positivity

def good (q : ℝ) (N m d n : ℕ) :=
  ∀ j l : ℕ, j ≤ d → 2 ≤ l → l ≤ 3 →
    (m.choose j : ℝ) * ((N-d+j+m-2).choose (2*m-l):ℝ) ≤ q^cutoff N m n

lemma slopes {q u v : ℝ} {d m N n : ℕ} (hn : 0 < N) (hr : n ≤ 2*N)
    (hd : d < m) (hm : 2 ≤ m) (hN : m ≤ N)
    (hj : v ≤ 4*u-1)
    (hu : |(d:ℝ)/N-u| ≤ 1/100000) (hv : |1-(m:ℝ)/N-v| ≤ 1/100000)
    (h : (1087 ≤ q ∧ 3/8 ≤ v) ∨ (625 ≤ q ∧ 1 ≤ 5*v-3*u)) : good q N m d n := by
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have hr' : (n:ℝ) ≤ 2*N := by exact_mod_cast hr
  have h1 : (u-1/100000)*N ≤ d := (le_div_iff₀ hn').mp (by linarith only [(abs_le.mp hu).1])
  have h2 : (m:ℝ) ≤ (1-v+1/100000)*N := (div_le_iff₀ hn').mp (by linarith only [(abs_le.mp hv).1])
  have h3 := mul_le_mul_of_nonneg_right hj hn'.le
  rcases h with ⟨hq,h⟩|⟨hq,h⟩
  · apply two (by linarith) (fit1087 q hq) hd hm hN
    intro X Y hx hy hy'
    rw [cutoff,Nat.cast_sub hN]
    linarith only [hx,hy',hn',hr',h1,h2,h3,mul_le_mul_of_nonneg_right h hn'.le]
  · apply two (by linarith) (fit625 q hq) hd hm hN
    intro X Y hx hy hy'
    rw [cutoff,Nat.cast_sub hN]
    linarith only [hx,hy',hn',hr',h1,h2,h3,mul_le_mul_of_nonneg_right h hn'.le]

lemma first {q : ℝ} {N m d n : ℕ} (hg : good q N m d n) :
    (((∑ j ∈ range (d+1), (-1 : ℤ)^(d-j) * m.choose j *
      (N-d+j+m-2).choose (2*m-2)) -
       (if d=m-1 then ((N-1).choose (m-1):ℤ) else 0) : ℤ):ℝ) ≤
      (d+1:ℝ)*q^cutoff N m n := by
  rw [Int.cast_sub,Int.cast_sum]
  refine (sub_le_self _ (by split <;> simp)).trans ?_
  suffices h : ∀ j ∈ range (d+1),
      (((-1 : ℤ)^(d-j) * m.choose j * (N-d+j+m-2).choose (2*m-2):ℤ):ℝ) ≤ q^cutoff N m n by
    simpa using sum_le_card_nsmul (range (d+1)) _ _ h
  intro j hj
  have hz := hg j 2 (Nat.lt_succ_iff.mp (mem_range.mp hj)) le_rfl (by decide)
  push_cast
  refine le_trans (le_abs_self _) ?_
  simpa [abs_mul,abs_pow] using hz

lemma second {q : ℝ} {N m d n : ℕ} (hd : d ≤ N) (hg : good q N m d n) :
    (((m-1).choose d * (N+m-2).choose (2*m-3) : ℕ):ℝ) ≤ q^cutoff N m n := by
  have hh := hg d 3 le_rfl (by decide) le_rfl
  rw [Nat.sub_add_cancel hd] at hh
  rw [Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.choose_le_choose d (Nat.sub_le _ _))) (Nat.cast_nonneg _)).trans hh

end
end OddMargin44
open OddMargin44

theorem Conjectures.TwinPrimes.OddtwinThickenedSawinMargin : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F], Odd (Fintype.card F) → (1087 ≤ Fintype.card F ∨ Fintype.card F = 625) →
    let q : ℝ := Fintype.card F
    let near := fun (τ : ℝ) (n N m d : ℕ) =>
      0 < N ∧ N ≤ n ∧ n ≤ 2*N ∧ 2 ≤ m ∧ m ≤ N ∧ d < m ∧
      ∃ u v : ℝ, (1/3 ≤ u ∧ u ≤ v ∧ v ≤ 4*u-1 ∧ v ≤ (3-2*u)/5 ∧
        (if Fintype.card F = 625 then 1 ≤ 5*v-3*u else 3/8 ≤ v)) ∧
        |(d:ℝ)/N-u| ≤ τ ∧ |1-(m:ℝ)/N-v| ≤ τ
    ∃ τ δ D : ℝ, ∃ a : ℕ, 0 < τ ∧ 0 < δ ∧ 0 ≤ D ∧
      ∀ᶠ n in Filter.atTop, ∀ N m d, near τ n N m d →
        let C1 : ℝ := ((∑ j ∈ Finset.range (d + 1),
            (-1 : ℤ) ^ (d - j) * m.choose j * (N - d + j + m - 2).choose (2 * m - 2)) -
          (if d = m - 1 then ((N - 1).choose (m - 1) : ℤ) else 0) : ℤ)
        let C2 : ℝ := (((m - 1).choose d * (N + m - 2).choose (2 * m - 3) : ℕ) : ℝ)
        2 * (C1 + C2 * Real.sqrt q) * q ^ (-((N - m : ℕ) : ℝ) / 2) ≤
          D * ((n:ℝ)+1)^a * q^(-δ*(n:ℝ))) := by
  intro F _ _ _ hc q near
  have hq : 1 ≤ q := by unfold q; exact_mod_cast Fintype.card_pos
  have pq := zero_lt_one.trans_le hq
  refine ⟨1/100000,1/20000,2*(1+Real.sqrt q)*q,1,by norm_num,by norm_num,
    by positivity, Filter.Eventually.of_forall ?_⟩
  intro n N m d ha C1 C2
  obtain ⟨hp,hn,hr,hm,hN,hd,u,v,⟨_,_,hj,_,hk⟩,hu,hv⟩ := ha
  have hc' : (1087 ≤ q ∧ 3/8 ≤ v) ∨ (625 ≤ q ∧ 1 ≤ 5*v-3*u) := by
    split at hk
    · rename_i e
      exact .inr ⟨by unfold q; exact_mod_cast e.ge,hk⟩
    · rename_i ne
      exact .inl ⟨by unfold q; exact_mod_cast hc.resolve_right ne,hk⟩
  have hg := slopes hp hr hd hm hN hj hu hv hc'
  have h1 : C1 ≤ (n+1:ℝ)*q^cutoff N m n := (first hg).trans
    (mul_le_mul_of_nonneg_right (add_le_add_left (Nat.cast_le.mpr (by omega : d ≤ n)) _) (by positivity))
  have h2 : C2 ≤ (n+1:ℝ)*q^cutoff N m n := (second (by omega) hg).trans
    (le_mul_of_one_le_left (by positivity) (by simp))
  calc
    _ ≤ 2 * ((n+1:ℝ)*q^cutoff N m n + (n+1:ℝ)*q^cutoff N m n * Real.sqrt q) *
        q ^ (-((N-m:ℕ):ℝ)/2) := by
          gcongr
    _ = _ := by
      have e : q^cutoff N m n * q^(-((N-m:ℕ):ℝ)/2) = q * q^(-(1/20000:ℝ)*n) := by
        rw [← Real.rpow_add pq,show cutoff N m n + -((N-m:ℕ):ℝ)/2 = 1 + -(1/20000:ℝ)*n by
          unfold cutoff;ring,Real.rpow_add pq, Real.rpow_one]
      rw [pow_one]
      linear_combination 2 * ((n:ℝ) + 1) * (1+Real.sqrt q) * e
