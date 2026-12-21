import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.Ordinary
import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.PowerTests
import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.ProductProof
import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.Tests
import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.CubeChecks
import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.Height

/-
SPDX-License-Identifier: Apache-2.0
Soundness of the sieve and exclusion of pure cubes.
-/

/-
Splitting a squarefull integer into a square times a cube.
-/
namespace Neighbours
open OAI.NumberTheory.Beal

variable {n p x b : ℕ}

lemma square_split (hn : 0 < n) (hf : Full 2 n) :
    ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ n = r^2*s^3 := by
  let r := part n (fun _ => whole 2)
  let s := part n (fun _ => tailAt 2 1)
  have hr : 0 < r := part_pos _ _
  have hs : 0 < s := part_pos _ _
  refine ⟨r,s,hr,hs,by_val hn (by positivity) ?_⟩
  intro p hp
  rw [val_mul (by positivity) (by positivity),val_pow,val_pow]
  unfold r s
  rw [part_val _ _ _ (by decide),part_val _ _ _ (by decide)]
  have h := ordersFull hf hp
  unfold whole body tailAt
  split_ifs <;> omega

lemma pure_of_big (hn : 0 < n) (hf : Full 2 n) (hs : n < 2^85)
    (hrough : ∀ p : ℕ, p.Prime → p ∣ n → 131072 < p) :
    (∃ r : ℕ, n = r^2) ∨ (∃ s : ℕ, n = s^3) := by
  obtain ⟨r,s,hr,ht,he⟩ := square_split hn hf
  by_cases h : r = 1
  · exact .inr ⟨s,by simpa [h] using he⟩
  by_cases h' : s = 1
  · exact .inl ⟨r,by simpa [h'] using he⟩
  obtain ⟨p,hp,hp'⟩ := Nat.exists_prime_and_dvd h
  obtain ⟨q,hq,hq'⟩ := Nat.exists_prime_and_dvd h'
  have hp'' := (hrough p hp (he ▸ dvd_mul_of_dvd_left (dvd_pow hp' (by decide : 2 ≠ 0)) (s^3))).le
  have hq'' := (hrough q hq (he ▸ dvd_mul_of_dvd_right (dvd_pow hq' (by decide : 3 ≠ 0)) (r^2))).le
  have hv := Nat.mul_le_mul
    (Nat.pow_le_pow_left (hp''.trans (Nat.le_of_dvd hr hp')) 2)
    (Nat.pow_le_pow_left (hq''.trans (Nat.le_of_dvd ht hq')) 3)
  rw [← he] at hv
  omega

lemma square_dvd (hx : 0 < x) (hf : Full 2 x) (hb : Squarefree b) :
    x.gcd b * x.gcd b ∣ x := by
  have hs := Squarefree.squarefree_of_dvd (Nat.gcd_dvd_right x b) hb
  have hd := Nat.gcd_pos_of_pos_left b hx
  apply (Nat.factorization_le_iff_dvd (mul_pos hd hd).ne' hx.ne').mp
  intro p
  rw [val_mul hd hd]
  have hu := hs.natFactorization_le_one p
  by_cases h : (x.gcd b).factorization p = 0
  · omega
  have hp : p.Prime := by
    by_contra hn
    exact h (Nat.factorization_eq_zero_of_not_prime _ hn)
  have hv := hf _ hp ((Nat.dvd_of_factorization_pos h).trans (Nat.gcd_dvd_left x b))
  omega

lemma exponent_lt (hp : p.Prime) (hx : 0 < x) (hs : x < 2^85) :
    x.factorization p < 85 := by
  by_contra! he
  exact (not_le.mpr hs) ((Nat.pow_le_pow_left hp.two_le 85).trans
    (Nat.le_of_dvd hx ((hp.pow_dvd_iff_le_factorization hx.ne').mpr he)))

lemma split_off (hx : 0 < x) (hf : Full 2 x) (hs : x < 2^85) (b : ℕ) :
    let r := x / Nat.gcd x ((Nat.gcd x b)^90)
    0 < r ∧ Full 2 r ∧ r < 2^85 ∧ ∀ p : ℕ, p.Prime → p ∣ r → ¬p ∣ b := by
  let d := x.gcd b
  have hd : 0 < d := Nat.gcd_pos_of_pos_left b hx
  let g := x.gcd (d^90)
  have hg : g ∣ x := Nat.gcd_dvd_left _ _
  have hv : 0 < x / g := Nat.div_pos (Nat.le_of_dvd hx hg) (Nat.gcd_pos_of_pos_left _ hx)
  have hr (p : ℕ) (hp : p.Prime) (ht : p ∣ x/g) :
      ¬p ∣ b ∧ (x/g).factorization p = x.factorization p := by
    have he : (x/g).factorization p =
        x.factorization p - min (x.factorization p) (90*d.factorization p) := by
      rw [Nat.factorization_div hg,Finsupp.tsub_apply]
      unfold g
      rw [Nat.factorization_gcd hx.ne' (pow_ne_zero _ hd.ne'),Finsupp.inf_apply,val_pow]
    have h₀ := hp.factorization_pos_of_dvd hv.ne' ht
    have h₁ := exponent_lt hp hx hs
    have h₂ : d.factorization p = 0 := by omega
    have h₃ : p ∣ x := ht.trans (Nat.div_dvd_of_dvd hg)
    refine ⟨fun h => ?_,by omega⟩
    exact (hp.factorization_pos_of_dvd hd.ne' (Nat.dvd_gcd h₃ h)).ne' h₂
  refine ⟨hv,?_,(Nat.div_le_self x g).trans_lt hs,fun p hp ht => (hr p hp ht).1⟩
  intro p hp ht
  rw [(hr p hp ht).2]
  exact hf p hp (ht.trans (Nat.div_dvd_of_dvd hg))

end Neighbours

/-
Soundness of the two-stage test on one candidate.
-/
namespace Neighbours.Check
open OAI.NumberTheory.Beal

variable {x c m : ℕ}

lemma Through.test (hc : Through c m) (hx : 0 < x) (hf : Full 2 x) :
    Nat.beq (Nat.mod x (Nat.mul (x.gcd c) (x.gcd c))) 0 = true :=
  Nat.beq_eq.mpr (Nat.dvd_iff_mod_eq_zero.mp (square_dvd hx hf hc.sq))

theorem trial_ok (hx : 0 < x) (hf : Full 2 x) (he : trial x = true) : False := by
  simp only [trial,first_ok.test hx hf,bound_ok.test hx hf,Bool.cond_true] at he
  unfold residual at he
  obtain ⟨hs,hu⟩ := (Bool.and_eq_true _ _).mp he
  have hh : x < 2^85 := by
    have := Nat.le_of_ble_eq_true hs
    omega
  obtain ⟨hp,hq,hr,ht⟩ := split_off hx hf hh bound
  have hv := pure_of_big hp hq hr (fun p h h' =>
    lt_of_not_ge fun le => ht p h h' ((bound_ok.iff _ h).mpr le))
  rcases hv with ⟨v,hv⟩|⟨v,hv⟩
  · exact reject_square v (hv ▸ hu)
  exact reject_cube v (hv ▸ hu)

end Neighbours.Check

/-
For a pure cube the factors are r and r² + 3r + 3, with r one less
than the cube root. Each is squarefull away from three.
-/
namespace Neighbours.Check
open OAI.NumberTheory.Beal

variable {r s p x n : ℕ}

def Away (x : ℕ) := ∀ p : ℕ, p.Prime → p ∣ x → p ≠ 3 → 2 ≤ x.factorization p

lemma shared (hp : p.Prime) (hr : p ∣ r) (hs : p ∣ second r) : p = 3 := by
  change p ∣ r*(r+3)+3 at hs
  exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
    ((Nat.dvd_add_right (dvd_mul_of_dvd_left hr (r+3))).mp hs)

lemma away_of_full (hr : 0 < r) (hs : 0 < s)
    (h : ∀ p : ℕ, p.Prime → p ∣ r → p ∣ s → p = 3)
    (hf : Full 2 (r*s)) : Away r := by
  intro p hp hd hn
  have he := hf p hp (dvd_mul_of_dvd_left hd s)
  rw [val_mul hr hs,Nat.factorization_eq_zero_of_not_dvd
    (show ¬p ∣ s from fun v => hn (h p hp hd v)),add_zero] at he
  exact he

lemma scrub_ok (hx : 0 < x) (h : Away x) :
    0 < scrub x ∧ Full 2 (scrub x) ∧ (x = scrub x ∨ x = 3*scrub x) := by
  have he (d : ℕ) : Nat.beq (Nat.mod x d) 0 = true ↔ d ∣ x := by
    rw [Nat.beq_eq,Nat.dvd_iff_mod_eq_zero]
    rfl
  unfold scrub
  by_cases h₃ : 3 ∣ x
  · rw [(he 3).mpr h₃,Bool.cond_true]
    by_cases h₉ : 9 ∣ x
    · rw [(he 9).mpr h₉,Bool.cond_true]
      refine ⟨hx,?_,.inl rfl⟩
      intro p hp hd
      by_cases hv : p = 3
      · subst p; exact (hp.pow_dvd_iff_le_factorization hx.ne').mp h₉
      exact h p hp hd hv
    rw [Bool.eq_false_iff.mpr (mt (he 9).mp h₉),Bool.cond_false]
    change 0 < x/3 ∧ Full 2 (x/3) ∧ (x = x/3 ∨ x = 3*(x/3))
    refine ⟨Nat.div_pos (Nat.le_of_dvd hx h₃) (by decide),?_,
      .inr (Nat.mul_div_cancel' h₃).symm⟩
    intro p hp hd
    have hv : p ≠ 3 := by
      intro heq
      subst p
      have hw := Nat.mul_dvd_mul_left 3 hd
      rw [Nat.mul_div_cancel' h₃] at hw
      exact h₉ hw
    have hh : ¬p ∣ 3 := mt (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hv
    rw [Nat.factorization_div h₃,Finsupp.tsub_apply,Nat.factorization_eq_zero_of_not_dvd hh,
      tsub_zero]
    exact h p hp (hd.trans (Nat.div_dvd_of_dvd h₃)) hv
  rw [Bool.eq_false_iff.mpr (mt (he 3).mp h₃),Bool.cond_false]
  exact ⟨hx,fun p hp hd => h p hp hd (fun heq => h₃ (heq ▸ hd)),.inl rfl⟩

lemma cube_forces (hr : 0 < r) (hf : Full 2 (r*second r)) (hs : r < 2^30) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u^2*v^3 < 2^30 ∧ bothTests u v ≠ true := by
  have hv : 0 < second r := by change 0 < r*(r+3)+3; omega
  obtain ⟨hp,hg,he⟩ := scrub_ok hr (away_of_full hr hv (fun _ => shared) hf)
  have ha := away_of_full hv hr (fun _ h a b => shared h b a) (mul_comm r (second r) ▸ hf)
  obtain ⟨ht,hu,_⟩ := scrub_ok hv ha
  obtain ⟨u,v,hu',hv',heq⟩ := square_split hp hg
  refine ⟨u,v,hu',hv',by omega,fun h => ?_⟩
  have hh : pureTest r = true := by
    change pureTest (u^2*v^3) && pureTest (3*(u^2*v^3)) = true at h
    rw [Bool.and_eq_true,← heq] at h
    rcases he with he|he
    · rw [he]; exact h.1
    rw [he]; exact h.2
  exact trial_ok ht hu hh

end Neighbours.Check

/-
Covering the dyadic boxes for pure cubes.
-/
namespace Neighbours.Check
open OAI.NumberTheory.Beal

lemma rectangle_ok {u v V A B : ℕ} (hc : rectangle V A B = true)
    (hB : 0 < B) (hm : 2^30 ≤ (A*B)^2*V^3)
    (hu : 0 < u) (hl : V ≤ v) (hh : v < 2*V) (hs : u^2*v^3 < 2^30) :
    bothTests u v = true := by
  have h : u < A*B := by
    by_contra! he
    exact not_le.mpr hs (hm.trans (Nat.mul_le_mul (Nat.pow_le_pow_left he 2)
      (Nat.pow_le_pow_left hl 3)))
  have hi : (u-1)/B < A := (Nat.div_lt_iff_lt_mul hB).mpr (by omega)
  have h₁ := allBelow_ok hc (show v-V < V by omega)
  have h₂ := allBelow_ok h₁ hi
  have h₃ := allBelow_ok h₂ (Nat.mod_lt (u-1) hB)
  change bothTests ((u-1)/B*B + (u-1) % B + 1) (V+(v-V)) = true at h₃
  rwa [Nat.div_add_mod',Nat.add_sub_cancel' hl,Nat.sub_add_cancel hu] at h₃

lemma on_boxes {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (hs : u^2*v^3 < 2^30) :
    bothTests u v = true := by
  have h : v < 1024 := by
    by_contra! he
    exact not_le.mpr hs (le_trans (by decide : 2^30 ≤ 1^2 * 1024^3)
      (Nat.mul_le_mul (Nat.pow_le_pow_left hu 2) (Nat.pow_le_pow_left he 3)))
  by_cases h0 : v < 2
  · exact rectangle_ok rectangle0 (by decide) (by decide) hu (by omega) (by omega) hs
  by_cases h1 : v < 4
  · exact rectangle_ok rectangle1 (by decide) (by decide) hu (by omega) (by omega) hs
  by_cases h2 : v < 8
  · exact rectangle_ok rectangle2 (by decide) (by decide) hu (by omega) (by omega) hs
  by_cases h3 : v < 16
  · exact rectangle_ok rectangle3 (by decide) (by decide) hu (by omega) (by omega) hs
  by_cases h4 : v < 32
  · exact rectangle_ok rectangle4 (by decide) (by decide) hu (by omega) (by omega) hs
  by_cases h5 : v < 64
  · exact rectangle_ok rectangle5 (by decide) (by decide) hu (by omega) (by omega) hs
  by_cases h6 : v < 128
  · exact rectangle_ok rectangle6 (by decide) (by decide) hu (by omega) (by omega) hs
  by_cases h7 : v < 256
  · exact rectangle_ok rectangle7 (by decide) (by decide) hu (by omega) (by omega) hs
  by_cases h8 : v < 512
  · exact rectangle_ok rectangle8 (by decide) (by decide) hu (by omega) (by omega) hs
  exact rectangle_ok rectangle9 (by decide) (by decide) hu (by omega) (by omega) hs

lemma no_cube {n z : ℕ} (hn : 0 < n) (hy : n+1 = z^3)
    (hf : Full 2 n) (hm : n+1 < 2^90) : False := by
  have hv : 1 < z := by
    by_contra! he
    have := Nat.pow_le_pow_left he 3
    omega
  have hw : z < 2^30 := by
    by_contra! he
    have := Nat.pow_le_pow_left he 3
    omega
  let r := z-1
  have he : n = r*second r := by
    have hz : z = r+1 := by omega
    rw [hz] at hy
    change n = r*(r*(r+3)+3)
    exact Nat.add_right_cancel (hy.trans (by ring))
  rw [he] at hf
  obtain ⟨u,v,hu,hv',hs,hh⟩ := cube_forces (by omega) hf (by omega)
  exact hh (on_boxes hu hv' hs)

end Neighbours.Check

/-
A uniform height bound and recognition of the pure cubes.
-/
namespace Neighbours

variable {a b k i j y : ℕ}

lemma small_weight (a b : ℕ) :
    (small a b)^13 ≤ (2^(tax2 a+tax3 b))^3 := by
  have hv : 13*a ≤ 3*tax2 a := by unfold tax2; split_ifs <;> omega
  have hw : 21*b ≤ 3*tax3 b := by unfold tax3; split_ifs <;> omega
  rw [small,mul_pow,pow_add,mul_pow]
  apply Nat.mul_le_mul
  · rw [← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [← pow_mul,mul_comm,pow_mul]
  apply (Nat.pow_le_pow_left (by decide : 3^13 ≤ 2^21) b).trans
  rw [← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma Form3.high (f : Form3 y a b k i j) : y^13 ≤ (weight a b k i j)^3 := by
  have hi := f.ypos
  have hj := f.zpos
  rw [f.prod,weight,load]
  simp only [mul_pow,← pow_mul]
  have hs := small_weight a b
  rw [← pow_mul] at hs
  rw [← mul_assoc,← mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hs le_rfl)
    (Nat.pow_le_pow_right hi (by decide))) (Nat.pow_le_pow_right hj (by decide))

lemma Form3.height (f : Form3 y a b k i j) (h : Limits y a b k i j) : y < 2^90 := by
  rcases h with h|h|h|h
  · omega
  · omega
  · omega
  by_contra! hv
  have h₁ := (Nat.pow_le_pow_left hv 13).trans f.high
  have h₂ := Nat.pow_le_pow_left h.le 3
  have hh := h₁.trans h₂
  rw [← pow_mul,← pow_mul] at hh
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hh
  omega

lemma Form3.as_cube (f : Form3 y a b k i j)
    (hi : i = 1) (hj : j = 1) (ha : a % 3 = 0) (hb : b % 3 = 0) :
    ∃ z : ℕ, y = z^3 := by
  refine ⟨2^(a/3)*3^(b/3)*k,?_⟩
  rw [f.prod,hi,hj,one_pow,one_pow,mul_one,mul_one,small,mul_pow,mul_pow,← pow_mul,← pow_mul]
  rw [show a/3*3 = a by omega, show b/3*3 = b by omega]

end Neighbours

/-
The cubic coordinate is prime to six. The residue modulo twelve determines
the value of its cube modulo thirty-six, enough to check orders one at 2 and 3.
-/
namespace Neighbours.Check
open OAI.NumberTheory.Beal

variable {k r a n u N : ℕ}

lemma residues (hk : k.Coprime 6) : Residue (k % 12) := by
  rw [show 6=2*3 by decide,Nat.coprime_mul_iff_right] at hk
  have h₂ := Nat.dvd_iff_mod_eq_zero.not.mp (Nat.prime_two.coprime_iff_not_dvd.mp hk.1.symm)
  have h₃ := Nat.dvd_iff_mod_eq_zero.not.mp (Nat.prime_three.coprime_iff_not_dvd.mp hk.2.symm)
  unfold Residue
  omega

lemma near (hn : 0 < n) (hf : Full 2 n) (he : a*(12*u+r)^3 = n+1)
    (ha : 0 < a) (hr : Residue r) : admissible a r = true := by
  have ht : 0 < r := by unfold Residue at hr; omega
  have hu : 1 ≤ a*r^3 := Nat.mul_pos ha (pow_pos ht _)
  have h₀ : n+1 = a*r^3 + 36*(a*(48*u^3+12*u^2*r+u*r^2)) := by rw [← he]; ring
  have hv (p : ℕ) (hp : p.Prime) (hd : p ∣ n) : p^2 ∣ n :=
    (hp.pow_dvd_iff_le_factorization hn.ne').mpr (hf p hp hd)
  have h₂ : a*r^3 % 4 ≠ 3 := by
    intro h
    have := hv 2 Nat.prime_two (Nat.dvd_iff_mod_eq_zero.mpr (by omega))
    rw [Nat.dvd_iff_mod_eq_zero] at this
    omega
  have h₃ : (a*r^3 - 1) % 9 ≠ 3 ∧ (a*r^3 - 1) % 9 ≠ 6 := by
    by_cases hd : 3 ∣ n
    · have := hv 3 Nat.prime_three hd
      rw [Nat.dvd_iff_mod_eq_zero] at this
      omega
    rw [Nat.dvd_iff_mod_eq_zero] at hd
    omega
  have hn' : (a*r^3 - 1) % 4 ≠ 2 := by omega
  have hh (x y : ℕ) (h : x ≠ y) : Nat.beq x y = false :=
    Bool.eq_false_iff.mpr (mt Nat.beq_eq.mp h)
  change (!(Nat.beq ((a*r^3-1) % 4) 2 || Nat.beq ((a*r^3-1) % 9) 3 ||
    Nat.beq ((a*r^3-1) % 9) 6)) = true
  rw [hh _ _ hn',hh _ _ h₃.1,hh _ _ h₃.2]
  rfl

theorem RangeOK.elim (h : RangeOK a 0 N) (hk : k.Coprime 6) (ha : 0 < a)
    (hn : 0 < n) (he : a*k^3 = n+1) (hf : Full 2 n) (hl : k < 12*N) : False := by
  have hr := residues hk
  have hv : a*(12*(k/12)+k % 12)^3 = n+1 := by rwa [Nat.div_add_mod]
  have hh := h (k/12) (k % 12) (by omega) (by omega) hr (near hn hf hv ha hr)
  rw [Nat.div_add_mod] at hh
  change trial (a*k^3-1) = true at hh
  rw [he,Nat.add_sub_cancel] at hh
  exact trial_ok hn hf hh

end Neighbours.Check
