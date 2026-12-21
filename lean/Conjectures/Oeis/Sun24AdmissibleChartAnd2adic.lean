import Mathlib

namespace SunChartProof

def headVal (a t : ℕ) := a ^ 4 + (t * (a + 6 * t)) ^ 2

lemma head_congr {a t b u M : ℕ} (ha : a ≡ b [MOD M]) (ht : t ≡ u [MOD M]) :
    headVal a t ≡ headVal b u [MOD M] :=
  (ha.pow 4).add ((ht.mul (ha.add (ht.mul_left 6))).pow 2)

lemma small_choice (N : ℕ) (hn : ¬ 16 ∣ N) :
    ∃ a t v : ℕ, v ≤ 2 ∧ N % 16 ≡ headVal a t + 2 ^ v [MOD 4 * 2 ^ v] := by
  have check : ∀ r ∈ Finset.range 16, r ≠ 0 →
      ∃ a ∈ Finset.range 2, ∃ t ∈ Finset.range 2, ∃ v ∈ Finset.range 3,
        r ≡ headVal a t + 2 ^ v [MOD 4 * 2 ^ v] := by decide
  obtain ⟨a,_,t,_,v,hv,h⟩ := check (N % 16) (Finset.mem_range.mpr (by omega))
    (fun h => hn (Nat.dvd_of_mod_eq_zero h))
  exact ⟨a,t,v,by have := Finset.mem_range.mp hv; omega,h⟩

lemma odd_choice (N p : ℕ) (hp : Nat.Prime p) :
    ∃ t : ℕ, ¬ headVal 1 t ≡ N [MOD p] := by
  by_contra! h
  have ha : p ∣ 49 := (Nat.modEq_iff_dvd' (by decide : headVal 1 0 ≤ headVal 1 1)).mp
    ((h 0).trans (h 1).symm)
  have hb : p ∣ 676 := (Nat.modEq_iff_dvd' (by decide : headVal 1 0 ≤ headVal 1 2)).mp
    ((h 0).trans (h 2).symm)
  exact hp.not_dvd_one (show p ∣ Nat.gcd 49 676 from Nat.dvd_gcd ha hb)

lemma combine (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p ∧ p ≠ 2) (k : ℕ)
    (f : ℕ → ℕ) : ∃ a, a ≡ k [MOD 16] ∧ ∀ p ∈ S, a ≡ f p [MOD p] := by
  have hpair : (S : Set ℕ).Pairwise (Function.onFun Nat.Coprime id) := by
    intro p hp q hq h
    exact (Nat.coprime_primes (hS p hp).1 (hS q hq).1).mpr h
  obtain ⟨r,hr⟩ := Nat.chineseRemainderOfFinset f id S (fun p hp => (hS p hp).1.ne_zero) hpair
  have hc : Nat.Coprime 16 (∏ p ∈ S, p) := by
    refine Nat.coprime_prod_right_iff.mpr (fun p hp => ?_)
    exact (((Nat.coprime_primes (hS p hp).1 (by decide : Nat.Prime 2)).mpr
      (hS p hp).2).pow_right 4).symm
  obtain ⟨a,ha,ha'⟩ := Nat.chineseRemainder hc k r
  exact ⟨a,ha,fun p hp => (ha'.of_dvd (Finset.dvd_prod_of_mem (fun q => q) hp)).trans (hr p hp)⟩

lemma admissible (N : ℕ) (S : Finset ℕ) (hn : ¬ 16 ∣ N)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ p ≠ 2) :
    ∃ (a0 t0 v : ℕ), v ≤ 2 ∧
      let L : ℕ := 16 * ∏ p ∈ S, p
      ∀ a t : ℕ, a % L = a0 % L → t % L = t0 % L → headVal a t < N →
        IsSquare (a ^ 2 + 24 * (t * (a + 6 * t))) ∧
        2 ^ v ∣ (N - headVal a t) ∧ ((N - headVal a t) / 2 ^ v) % 4 = 1 ∧
        ∀ p ∈ S, ¬ (p ∣ a) ∧ ¬ (p ∣ (N - headVal a t)) := by
  classical
  obtain ⟨b,u,v,hv,h16⟩ := small_choice N hn
  choose! f hf using fun p hp => odd_choice N p (hS p hp).1
  obtain ⟨a0,ha0,haP⟩ := combine S hS b (fun _ => 1)
  obtain ⟨t0,ht0,htP⟩ := combine S hS u f
  refine ⟨a0,t0,v,hv,?_⟩
  intro L a t ha ht hlt
  change a ≡ a0 [MOD L] at ha
  change t ≡ t0 [MOD L] at ht
  have hd : 16 ∣ L := dvd_mul_right _ _
  have hbu := head_congr ((ha.of_dvd hd).trans ha0) ((ht.of_dvd hd).trans ht0)
  have hdv : 4 * 2 ^ v ∣ 16 := by interval_cases v <;> decide
  have hmod : N ≡ headVal a t + 2 ^ v [MOD 4 * 2 ^ v] :=
    ((Nat.mod_modEq N 16).symm.of_dvd hdv).trans
      (h16.trans ((hbu.symm.of_dvd hdv).add_right _))
  refine ⟨⟨a+12*t,by ring⟩,?_,?_,?_⟩
  · interval_cases v <;> norm_num [Nat.ModEq] at hmod ⊢ <;> omega
  · interval_cases v <;> norm_num [Nat.ModEq] at hmod ⊢ <;> omega
  · intro p hp
    have hpd : p ∣ L := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun q => q) hp) _
    have ha1 := (ha.of_dvd hpd).trans (haP p hp)
    have htf := (ht.of_dvd hpd).trans (htP p hp)
    exact ⟨fun h => (hS p hp).1.not_dvd_one ((ha1.dvd_iff (dvd_refl _)).mp h),
      fun h => hf p hp ((head_congr ha1 htf).symm.trans
        ((Nat.modEq_iff_dvd' hlt.le).mpr h))⟩

end SunChartProof

namespace SunChartProof
lemma sq_mod (a : ℤ) :
    (a ^ 2 % 16 = 0 ∧ 4 ∣ a) ∨ a ^ 2 % 16 = 1 ∨ a ^ 2 % 16 = 4 ∨ a ^ 2 % 16 = 9 := by
  have h := (Int.mod_modEq a 16).pow 2
  unfold Int.ModEq at h
  rw [← h]
  generalize he : a % 16 = r
  have hr : 0 ≤ r := by omega
  have hr' : r < 16 := by omega
  interval_cases r <;> norm_num <;> omega

lemma fourth_mod (a : ℤ) : (a ^ 4 % 16 = 0 ∧ 2 ∣ a) ∨ a ^ 4 % 16 = 1 := by
  have h := (Int.mod_modEq a 16).pow 4
  unfold Int.ModEq at h
  rw [← h]
  generalize he : a % 16 = r
  have hr : 0 ≤ r := by omega
  have hr' : r < 16 := by omega
  interval_cases r <;> norm_num <;> omega

lemma parity (a b y z w : ℤ) (ha : 16 ∣ a ^ 4 + y ^ 2 + z ^ 2 + w ^ 2)
    (hb : b ^ 2 = a ^ 2 + 24 * y) : 2 ∣ a ∧ 2 ∣ b ∧ 4 ∣ y ∧ 4 ∣ z ∧ 4 ∣ w := by
  obtain ⟨ha',hy,hz,hw⟩ : 2 ∣ a ∧ 4 ∣ y ∧ 4 ∣ z ∧ 4 ∣ w := by
    have := fourth_mod a
    have := sq_mod y
    have := sq_mod z
    have := sq_mod w
    omega
  refine ⟨ha',?_,hy,hz,hw⟩
  have h2 : 2 ∣ b ^ 2 := by rw [hb]; exact dvd_add (dvd_pow ha' (by decide)) (by omega)
  exact (by decide : Prime (2:ℤ)).dvd_of_dvd_pow h2
end SunChartProof

namespace SunChartProof

lemma integral {d : ℕ} {x : ℚ} (h : x.den ∣ d) : ∃ a : ℤ, x * d = (a:ℚ) := by
  obtain ⟨k,rfl⟩ := h
  refine ⟨x.num * ↑k,?_⟩
  push_cast
  rw [← mul_assoc,Rat.mul_den_eq_num]

lemma den_dvd {d : ℕ} {x : ℚ} {a : ℤ} (hd : 0 < d) (h : x*d = (a:ℚ)) :
    x.den ∣ d := by
  have he : Rat.divInt a d = x := by
    rw [Rat.divInt_eq_div,Int.cast_natCast]
    exact (div_eq_iff (by positivity : (d:ℚ) ≠ 0)).mpr h.symm
  have hh := Rat.den_dvd a d
  rw [he] at hh
  exact Int.natCast_dvd_natCast.mp hh

lemma reduce_half {d : ℕ} {x : ℚ} {a : ℤ} (hd : 0 < d) (h : x*(↑(2*d : ℕ)) = (a:ℚ))
    (ha : 2 ∣ a) : x.den ∣ d := by
  obtain ⟨k,rfl⟩ := ha
  apply den_dvd (a:=k) hd
  push_cast at h
  linarith

lemma reduce_quarter {d : ℕ} {x : ℚ} {a : ℤ} (hd : 0 < d)
    (h : x*(↑((2*d : ℕ)^2)) = (a:ℚ)) (ha : 4 ∣ a) : x.den ∣ d ^ 2 := by
  obtain ⟨k,rfl⟩ := ha
  apply den_dvd (a:=k) (by positivity)
  push_cast at h ⊢
  linarith

def common (a b y z w : ℚ) (d : ℕ) : Prop :=
  0 < d ∧ a.den ∣ d ∧ b.den ∣ d ∧ y.den ∣ d^2 ∧ z.den ∣ d^2 ∧ w.den ∣ d^2

lemma common_exists (a b y z w : ℚ) : ∃ d : ℕ, common a b y z w d := by
  refine ⟨a.den*b.den*y.den*z.den*w.den,?_⟩
  have ha := a.den_pos
  have hb := b.den_pos
  have hy := y.den_pos
  have hz := z.den_pos
  have hw := w.den_pos
  refine ⟨by positivity,?_,?_,dvd_pow ?_ (by decide),dvd_pow ?_ (by decide),dvd_pow ?_ (by decide)⟩ <;>
    repeat' first | apply dvd_mul_left | apply dvd_mul_right | apply dvd_mul_of_dvd_left

lemma descend (a b y z w : ℚ) (N d : ℕ)
    (he : (N : ℚ) = a ^ 4 + y ^ 2 + z ^ 2 + w ^ 2)
    (hb : b ^ 2 = a ^ 2 + 24 * y)
    (hc : common a b y z w (2*d)) : common a b y z w d := by
  obtain ⟨h0,ha,hb',hy,hz,hw⟩ := hc
  obtain ⟨A,hA⟩ := integral ha
  obtain ⟨B,hB⟩ := integral hb'
  obtain ⟨Y,hY⟩ := integral hy
  obtain ⟨Z,hZ⟩ := integral hz
  obtain ⟨W,hW⟩ := integral hw
  have h1 : (N:ℤ) * (2*(d:ℤ))^4 = A^4 + Y^2 + Z^2 + W^2 := by
    suffices (N:ℚ) * (↑(2*d : ℕ))^4 = (A:ℚ)^4 + (Y:ℚ)^2 + (Z:ℚ)^2 + (W:ℚ)^2 by
      exact_mod_cast this
    rw [←hA,←hY,←hZ,←hW,Nat.cast_pow,he]
    ring
  have h2 : B^2 = A^2 + 24*Y := by
    suffices (B:ℚ)^2 = (A:ℚ)^2 + 24*(Y:ℚ) by exact_mod_cast this
    rw [←hA,←hB,←hY,Nat.cast_pow,mul_pow,hb]
    ring
  have h16 : 16 ∣ A^4 + Y^2 + Z^2 + W^2 := by
    rw [←h1]
    exact ⟨N*(d:ℤ)^4,by ring⟩
  obtain ⟨pa,pb,py,pz,pw⟩ := parity A B Y Z W h16 h2
  have hd : 0 < d := by omega
  exact ⟨hd,reduce_half hd hA pa,reduce_half hd hB pb,reduce_quarter hd hY py,
    reduce_quarter hd hZ pz,reduce_quarter hd hW pw⟩

lemma all_odd (N : ℕ) (a b y z w : ℚ)
    (he : (N : ℚ) = a ^ 4 + y ^ 2 + z ^ 2 + w ^ 2)
    (hb : b ^ 2 = a ^ 2 + 24 * y) :
    Odd a.den ∧ Odd b.den ∧ Odd y.den ∧ Odd z.den ∧ Odd w.den := by
  classical
  have ht := common_exists a b y z w
  let d := Nat.find ht
  have hd : common a b y z w d := Nat.find_spec ht
  have ho : Odd d := by
    apply Nat.not_even_iff_odd.mp
    intro hev
    obtain ⟨k,hk⟩ := even_iff_two_dvd.mp hev
    have hc := descend a b y z w N k he hb (hk ▸ hd)
    have hh : d ≤ k := Nat.find_min' ht hc
    have := hd.1
    omega
  obtain ⟨_,ha,hb',hy,hz,hw⟩ := hd
  have ho2 : Odd (d^2) := ho.pow
  exact ⟨ho.of_dvd_nat ha,ho.of_dvd_nat hb',ho2.of_dvd_nat hy,ho2.of_dvd_nat hz,ho2.of_dvd_nat hw⟩
end SunChartProof
theorem sunChart : (by
  classical
  exact
    let F0 : ℕ → ℕ → ℕ := fun a t => a ^ 4 + (t * (a + 6 * t)) ^ 2
    (∀ (N : ℕ) (S : Finset ℕ), 1 ≤ N → ¬ (16 ∣ N) →
      (∀ p ∈ S, p.Prime ∧ p ≠ 2) →
      ∃ (a0 t0 v : ℕ), v ≤ 2 ∧
        let L : ℕ := 16 * ∏ p ∈ S, p
        ∀ a t : ℕ, a % L = a0 % L → t % L = t0 % L → F0 a t < N →
          IsSquare (a ^ 2 + 24 * (t * (a + 6 * t))) ∧
          2 ^ v ∣ (N - F0 a t) ∧ ((N - F0 a t) / 2 ^ v) % 4 = 1 ∧
          ∀ p ∈ S, ¬ (p ∣ a) ∧ ¬ (p ∣ (N - F0 a t))) ∧
    (∀ (N : ℕ) (a b y z w : ℚ),
      (N : ℚ) = a ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 → b ^ 2 = a ^ 2 + 24 * y →
      Odd a.den ∧ Odd b.den ∧ Odd y.den ∧ Odd z.den ∧ Odd w.den)) := by
  intro F0
  exact ⟨fun N S _ hn hs => SunChartProof.admissible N S hn hs, SunChartProof.all_odd⟩

theorem Conjectures.Oeis.Sun24AdmissibleChartAnd2adic : (
by
  classical
  exact
    let F0 : ℕ → ℕ → ℕ := fun a t => a ^ 4 + (t * (a + 6 * t)) ^ 2
    (∀ (N : ℕ) (S : Finset ℕ), 1 ≤ N → ¬ (16 ∣ N) →
      (∀ p ∈ S, p.Prime ∧ p ≠ 2) →
      ∃ (a0 t0 v : ℕ), v ≤ 2 ∧
        let L : ℕ := 16 * ∏ p ∈ S, p
        ∀ a t : ℕ, a % L = a0 % L → t % L = t0 % L → F0 a t < N →
          IsSquare (a ^ 2 + 24 * (t * (a + 6 * t))) ∧
          2 ^ v ∣ (N - F0 a t) ∧ ((N - F0 a t) / 2 ^ v) % 4 = 1 ∧
          ∀ p ∈ S, ¬ (p ∣ a) ∧ ¬ (p ∣ (N - F0 a t))) ∧
    (∀ (N : ℕ) (a b y z w : ℚ),
      (N : ℚ) = a ^ 4 + y ^ 2 + z ^ 2 + w ^ 2 → b ^ 2 = a ^ 2 + 24 * y →
      Odd a.den ∧ Odd b.den ∧ Odd y.den ∧ Odd z.den ∧ Odd w.den)
) :=
  sunChart
