import Conjectures.Goldbach.FcxSquareSmall.Fourth

/-
SPDX-License-Identifier: Apache-2.0
Exclusion of the primitive three-term relation in the split quadratic case.
-/

namespace OrderTriple.SplitCase
open OAI.NumberTheory.Beal

variable {k V W w a b c : ℕ}

def Constituent (k V : ℕ) : Prop :=
  ∃ v : ℕ, 0 < v ∧ (V = v^(2*k+3) ∨ V = 3^k * v^(2*k+3))

private lemma extract_pow {p : ℕ} (hv : 0 < V) (hc : V.Coprime W)
    (he : V * W = w^p) : ∃ v, 0 < v ∧ V = v^p := by
  have hg : IsUnit (gcd V W) := by
    change IsUnit (Nat.gcd V W)
    rw [hc.gcd_eq_one]
    exact isUnit_one
  obtain ⟨v,hv'⟩ := exists_eq_pow_of_mul_eq_pow hg he
  by_cases h : p = 0
  · exact ⟨1,by decide,by simpa [h] using hv'⟩
  refine ⟨v,?_,hv'⟩
  by_contra! hf
  have : v = 0 := by omega
  rw [this,zero_pow h] at hv'
  omega

lemma constituent (hv : 0 < V) (hc : V.Coprime W)
    (he : V*W = 3^k * w^(2*k+3)) : Constituent k V := by
  have hd : 3^k ∣ V*W := ⟨_,he⟩
  by_cases h : 3 ∣ W
  · have h' : ¬ 3 ∣ V := fun h₁ =>
      absurd ((Nat.Coprime.of_dvd h₁ h hc).eq_one_of_dvd (dvd_refl _)) (by decide)
    obtain ⟨t,ht⟩ := ((Nat.prime_three.coprime_iff_not_dvd.mpr h').pow_left k).dvd_of_dvd_mul_left hd
    rw [ht,mul_left_comm] at he
    obtain ⟨v,hv₁,hv₂⟩ := extract_pow hv (hc.coprime_dvd_right
      (show t ∣ W from ⟨_,ht.trans (mul_comm _ _)⟩)) (Nat.eq_of_mul_eq_mul_left (by positivity) he)
    exact ⟨v,hv₁,Or.inl hv₂⟩
  obtain ⟨t,ht⟩ := ((Nat.prime_three.coprime_iff_not_dvd.mpr h).pow_left k).dvd_of_dvd_mul_right hd
  rw [ht,mul_assoc] at he
  have ht' : 0 < t := Nat.pos_of_mul_pos_left (ht ▸ hv : 0 < 3^k*t)
  obtain ⟨v,hv₁,hv₂⟩ := extract_pow ht' (hc.coprime_dvd_left
    (show t ∣ V from ⟨_,ht.trans (mul_comm _ _)⟩)) (Nat.eq_of_mul_eq_mul_left (by positivity) he)
  exact ⟨v,hv₁,Or.inr (by rw [ht,hv₂])⟩

lemma Constituent.full (h : Constituent k V) (hk : 4 ≤ k) : Full 4 V := by
  obtain ⟨v,hv,h|h⟩ := h
  · rw [h]
    exact (Full.pow hv _).mono (by omega)
  rw [h]
  intro q hq hd
  apply (hq.pow_dvd_iff_le_factorization (by positivity)).mp
  rcases hq.dvd_mul.mp hd with h₁|h₂
  · exact dvd_mul_of_dvd_left ((pow_dvd_pow_of_dvd (hq.dvd_of_dvd_pow h₁) 4).trans
      (Nat.pow_dvd_pow _ hk)) _
  exact dvd_mul_of_dvd_right ((pow_dvd_pow_of_dvd (hq.dvd_of_dvd_pow h₂) 4).trans
    (Nat.pow_dvd_pow _ (by omega))) _

def possible (k : ℕ) : List ℕ :=
  ((List.range' 1 34).flatMap fun i => [i^(2*k+3), 3^k * i^(2*k+3)]).filter (fun x => x < 2^56)

lemma Constituent.lower (h : Constituent k V) :
    ∃ v : ℕ, 0 < v ∧ v^(2*k+3) ≤ V ∧
    (V = v^(2*k+3) ∨ V = 3^k * v^(2*k+3)) := by
  obtain ⟨v,hv,he⟩ := h
  refine ⟨v,hv,?_,he⟩
  rcases he with h|h
  · exact h.ge
  rw [h]
  exact Nat.le_mul_of_pos_left _ (by positivity)

lemma Constituent.mem (h : Constituent k V) (hk : 4 ≤ k) (hl : V < 2^56) :
    V ∈ possible k := by
  obtain ⟨v,hv,h₁,he⟩ := h.lower
  have hu : v < 35 := by
    by_contra! hu
    have : 35^11 ≤ V := (Nat.pow_le_pow_left hu 11).trans
      ((Nat.pow_le_pow_right hv (by omega : 11 ≤ 2*k+3)).trans h₁)
    omega
  refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨v,?_,?_⟩,decide_eq_true hl⟩
  · exact List.mem_range'.mpr ⟨v-1,by omega,by omega⟩
  simpa only [List.mem_cons,List.not_mem_nil,or_false]

lemma Constituent.one (h : Constituent k V) (hk : 36 ≤ k) (hl : V < 2^56) : V = 1 := by
  obtain ⟨v,hv,h₁,he⟩ := h.lower
  have hu : v = 1 := by
    by_contra h₂
    have : 2^75 ≤ V := (Nat.pow_le_pow_left (by omega : 2 ≤ v) 75).trans
      ((Nat.pow_le_pow_right hv (by omega : 75 ≤ 2*k+3)).trans h₁)
    omega
  rw [hu,one_pow,mul_one] at he
  have : 3^36 ≤ 3^k := Nat.pow_le_pow_right (by decide) hk
  omega

def valid (k : ℕ) : Bool :=
  let l := possible k
  l.all fun a => l.all fun b => a == b || l.all fun c =>
    !(a == b+2*c || b == a+2*c || 2*c == a+b)

theorem valid_all : (List.range' 4 32).all valid = true := by decide +kernel

theorem no_triple (hk : 4 ≤ k) (ha : Constituent k a) (hb : Constituent k b)
    (hc : Constituent k c) (hs : PrimitiveSum a b (2*c)) (hn : a ≠ b) : False := by
  have ha' := ha.full hk
  have hb' := hb.full hk
  have hc' := hc.full hk
  have h2c : fourAway (2*c) := by
    intro q hq hd hn₂
    apply (hq.pow_dvd_iff_le_factorization hs.c_pos.ne').mp
    have hd' := (hq.dvd_mul.mp hd).resolve_left
      (mt (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hn₂)
    exact dvd_mul_of_dvd_right ((hq.pow_dvd_iff_le_factorization
      (Nat.pos_of_mul_pos_left hs.c_pos).ne').mpr (hc' q hq hd')) _
  have hl : max a (max b (2*c)) < 2^56 := by
    rcases le_total b a with hh|hh
    · exact fourth_uniform hs ha' (fun q hq hd _ => hb' q hq hd) h2c
        (by have := hs.c_le; omega)
    have := fourth_uniform hs.bac hb' (fun q hq hd _ => ha' q hq hd) h2c
      (by have := hs.c_le; omega)
    omega
  by_cases h : 36 ≤ k
  · exact hn ((ha.one h (by omega)).trans (hb.one h (by omega)).symm)
  have hv : valid k = true := List.all_eq_true.mp valid_all k
    (List.mem_range'.mpr ⟨k-4,by omega,by omega⟩)
  have hh := List.all_eq_true.mp (List.all_eq_true.mp hv a (ha.mem hk (by omega)))
    b (hb.mem hk (by omega))
  simp only [Bool.or_eq_true,beq_iff_eq,hn,false_or] at hh
  have hf := List.all_eq_true.mp hh c (hc.mem hk (by omega))
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hf
  exact hs.eqn.elim hf.1.1 (fun h' => h'.elim hf.1.2 hf.2)

end OrderTriple.SplitCase
