import Mathlib
import Conjectures.Erdos.P436.C09Subdirect
import Conjectures.Erdos.P436.C13Divisors

-- SPDX-License-Identifier: Apache-2.0
/- Erdős 436 (ii). Regrouped for v4.36.0, with changes to instances, proofs and names.
Adapted from Brice Pouly, affine correlations, hexagon:2612.02133v2.
https://github.com/Vulkin-prog/affine-elliott-lean/tree/0ab1014590b54c25ad1ccee5bb29ad43281ac785
The Chowla components derive from Vlado Vojdanovski and Codex,
https://github.com/Vlado-V/ordinary-chowla/tree/eb022d3b81880c295389e55757edebb56e03eb8d
including the Goldbach port, Conjectures.Goldbach.ChowlaLiouvilleAllOrders,
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/cc0323672b6c821bdddce95702b9b6b2208d4e3c
Progression and lattice arguments by OpenAI and collaborators from
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1
All these sources are licensed under Apache-2.0. -/

-- Chowla.Divisors.Profile
noncomputable section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Divisors

def hits (S : Finset ℕ) (z : ℤ) := S.filter (fun p : ℕ => (p:ℤ) ∣ z)

lemma w_hits (S : Finset ℕ) (z : ℤ) : w S z = ((hits S z).card:ℝ) := w_eq_card _ _

lemma mem_hits {S : Finset ℕ} {p : ℕ} {z : ℤ} :
    p ∈ hits S z ↔ p ∈ S ∧ (p:ℤ) ∣ z := mem_filter

lemma mem_hits_nat {S : Finset ℕ} {p n : ℕ} :
    p ∈ hits S n ↔ p ∈ S ∧ p ∣ n := by
  rw [mem_hits, Int.natCast_dvd_natCast]

lemma hits_sub (S : Finset ℕ) (z : ℤ) : hits S z ⊆ S := filter_subset _ _

/-- The first m prime labels, a tag prime and a bounded cofactor. -/
def Tagged (D m : ℕ) (S T : Finset ℕ) (d : ℕ) : Prop :=
  ∃ h ∈ S.powersetCard m, ∃ r ∈ T, ∃ a ∈ Icc 1 16,
    d = D * (∏ p ∈ h, p) * r * a

structure Separated (D m : ℕ) (S T : Finset ℕ) : Prop where
  pos : 0 < D
  small : ∀ p ∈ S, p.Prime ∧ 16 < p ∧ D < p ∧ m ≤ p
  large : ∀ r ∈ T, r.Prime ∧ 16 < r ∧ D < r ∧ ∀ p ∈ S, p < r

variable {D m d : ℕ} {S T h : Finset ℕ} {r a : ℕ}

lemma Tagged.full (ht : Tagged D m S T d) : D ∣ d := by
  obtain ⟨h,_,r,_,a,_,rfl⟩ := ht
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _

lemma Separated.hits_exact (hs : Separated D m S T) (hh : h ∈ S.powersetCard m)
    (hr : r ∈ T) (ha : a ∈ Icc 1 16) (he : d = D * (∏ p ∈ h, p) * r * a) :
    hits S d = h ∧ hits T d = {r} := by
  have hh' := (mem_powersetCard.mp hh).1
  have hr' := hs.large _ hr
  have hc : ∀ p : ℕ, p.Prime → 16 < p → D < p →
      (p ∣ d ↔ p ∈ h ∨ p = r) := by
    intro p hp hp16 hpD
    have hpn : ¬ p ∣ D := Nat.not_dvd_of_pos_of_lt hs.pos hpD
    have hpa : ¬ p ∣ a := Nat.not_dvd_of_pos_of_lt (mem_Icc.mp ha).1
      ((mem_Icc.mp ha).2.trans_lt hp16)
    have hph : p ∣ (∏ t ∈ h, t) ↔ p ∈ h := by
      constructor
      · intro hd
        by_contra hnot
        have hcop : Nat.Coprime p (∏ t ∈ h, t) := Nat.Coprime.prod_right
          (t := h) (s := fun i => i) fun i hi =>
            (Nat.coprime_primes hp (hs.small _ (hh' hi)).1).mpr
              (fun heq => hnot (heq ▸ hi))
        exact hp.coprime_iff_not_dvd.mp hcop hd
      · exact fun hm => dvd_prod_of_mem (fun t => t) hm
    have hpr : p ∣ r ↔ p = r := by
      constructor
      · intro hpd
        by_contra hne
        exact hp.coprime_iff_not_dvd.mp ((Nat.coprime_primes hp hr'.1).mpr hne) hpd
      · intro hpr
        rw [hpr]
    rw [he, hp.dvd_mul, hp.dvd_mul, hp.dvd_mul, hph, hpr]
    simp [hpn, hpa]
  constructor
  · ext p
    rw [mem_hits_nat]
    by_cases hp : p ∈ S
    · obtain ⟨h₁,h₂,h₃,_⟩ := hs.small _ hp
      rw [hc _ h₁ h₂ h₃]
      simp [hp, (hr'.2.2.2 p hp).ne]
    · exact iff_of_false (fun hps => hp hps.1) (fun hph => hp (hh' hph))
  · ext p
    rw [mem_hits_nat, mem_singleton]
    by_cases hp : p ∈ T
    · obtain ⟨h₁,h₂,h₃,h₄⟩ := hs.large _ hp
      have hn : p ∉ h := fun hph => (lt_irrefl _) (h₄ p (hh' hph))
      rw [hc _ h₁ h₂ h₃]
      simp [hp,hn]
    · exact iff_of_false (fun hpt => hp hpt.1) (fun hpr => hp (hpr ▸ hr))

lemma Separated.hits_card (hs : Separated D m S T) (ht : Tagged D m S T d) :
    #(hits S d) = m ∧ #(hits T d) = 1 := by
  obtain ⟨h,hh,r,hr,a,ha,he⟩ := ht
  obtain ⟨hs₁,hs₂⟩ := hs.hits_exact hh hr ha he
  rw [hs₁, hs₂, card_singleton]
  exact ⟨(mem_powersetCard.mp hh).2, rfl⟩

lemma tagged_count_le (A : Finset ℕ) (ht : ∀ d ∈ A, Tagged D m S T d) (z : ℤ) :
    w A z ≤ ((#(hits S z)).choose m : ℝ) * w T z * 16 := by
  let good := ((hits S z).powersetCard m ×ˢ (hits T z)) ×ˢ Icc 1 16
  let out : (Finset ℕ × ℕ) × ℕ → ℕ :=
    fun x => D * (∏ p ∈ x.1.1, p) * x.1.2 * x.2
  have sub : hits A z ⊆ good.image out := by
    intro d hd
    obtain ⟨hdA,hdz⟩ := mem_hits.mp hd
    obtain ⟨h,hh,r,hr,a,ha,he⟩ := ht d hdA
    obtain ⟨hh',hc⟩ := mem_powersetCard.mp hh
    have aux : ∀ p : ℕ, p ∣ d → (p:ℤ) ∣ z :=
      fun p hp => (Int.natCast_dvd_natCast.mpr hp).trans hdz
    refine mem_image.mpr ⟨((h,r),a),mem_product.mpr ⟨mem_product.mpr
      ⟨mem_powersetCard.mpr ⟨?_,hc⟩,mem_hits.mpr ⟨hr,aux _ ?_⟩⟩,ha⟩,he.symm⟩
    · intro p hp
      apply mem_hits.mpr
      refine ⟨hh' hp,aux _ ?_⟩
      rw [he]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        (dvd_prod_of_mem (fun t => t) hp) _) _) _
    · rw [he]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hn := (card_le_card sub).trans card_image_le
  unfold good at hn
  rw [card_product,card_product,card_powersetCard,Nat.card_Icc] at hn
  rw [w_hits,w_hits]
  exact_mod_cast hn

end Chowla.Divisors
end
end

-- Chowla.Divisors.Concentration
noncomputable section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Divisors

variable {S T A : Finset ℕ} {D d m : ℕ}

lemma I_affine_mean (u : Cut) (b : ℕ) {S : Finset ℕ} {d : ℕ}
    (hp : ∀ p ∈ S, p.Prime) (hd : ∀ p ∈ S, ¬ p ∣ d) (a : ℤ) :
    I u b (fun _ n => w S ((d:ℤ)*n+a)) = b * mass S := by
  rw [I_affine_eq u b S hp hd (fun x => x) S.card (fun z => by
    rw [abs_of_nonneg (w_nonneg _ _)]; exact w_le_card _ _) a]
  exact I_w u b S fun p h => (hp _ h).pos

lemma bdd_sq_w (S : Finset ℕ) (z : ℕ → ℤ) :
    Bdd (fun _ n => (w S (z n)-mass S)^2) := by
  simp only [sq]
  exact ((bdd_w S z).sub (bdd_const _)).mul ((bdd_w S z).sub (bdd_const _))

lemma I_affine_variance (u : Cut) (b : ℕ) {S : Finset ℕ} {d : ℕ}
    (hp : ∀ p ∈ S, p.Prime) (hd : ∀ p ∈ S, ¬ p ∣ d) (a : ℤ) :
    I u b (fun _ n => (w S ((d:ℤ)*n+a)-mass S)^2) ≤ b * mass S := by
  have hv (z : ℤ) : |(w S z-mass S)^2| ≤ ((S.card:ℝ)+mass S)^2 := by
    rw [abs_of_nonneg (sq_nonneg _),← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (w_nonneg _ _),abs_of_nonneg (mass_nonneg _)]
    exact add_le_add (w_le_card _ _) le_rfl
  rw [I_affine_eq u b S hp hd (fun x => (x-mass S)^2) _ hv a]
  simp only [w_nat,mass]
  exact Swap.I_prime_variance_le u b S hp

lemma forced_count {a : ℤ} (ha : ∀ p ∈ hits S d, (p:ℤ) ∣ a) (n : ℕ) :
    w S ((d:ℤ)*n+a) = ((hits S d).card:ℝ) + w (S \ hits S d) ((d:ℤ)*n+a) := by
  unfold w
  rw [← sum_sdiff (hits_sub S d), add_comm]
  congr 1
  calc
    _ = ∑ _p ∈ hits S d, (1:ℝ) := by
      apply sum_congr rfl
      intro p hp
      exact ite_eq_left (dvd_add (dvd_mul_of_dvd_left (mem_hits.mp hp).2 _) (ha p hp))
    _ = _ := by simp

lemma mass_sdiff_le (S : Finset ℕ) (d : ℕ) : mass (S \ hits S d) ≤ mass S :=
  sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => by positivity)

lemma Separated.mass_sdiff_ge (hs : Separated D m S T) (ht : Tagged D m S T d)
    (hm : 0 < m) : mass S - 1 ≤ mass (S \ hits S d) := by
  have he : mass (hits S d) ≤ 1 := by
    calc
      _ ≤ ∑ _p ∈ hits S d, (m:ℝ)⁻¹ := by
        apply sum_le_sum
        intro p hp
        exact inv_anti₀ (by positivity : (0:ℝ) < m)
          (by exact_mod_cast (hs.small p (hits_sub _ _ hp)).2.2.2)
      _ = 1 := by
        rw [sum_const, nsmul_eq_mul, (hs.hits_card ht).1]
        exact mul_inv_cancel₀ (by positivity)
  have he' : mass (S \ hits S d) + mass (hits S d) = mass S :=
    sum_sdiff (hits_sub _ _)
  linarith

lemma off_hits {p : ℕ} (h : p ∈ S \ hits S d) : ¬ p ∣ d :=
  fun hd => (mem_sdiff.mp h).2 (mem_hits_nat.mpr ⟨(mem_sdiff.mp h).1,hd⟩)

lemma Separated.I_intervalBad (u : Cut) (b : ℕ)
    (hs : Separated D m S T) (ht : Tagged D m S T d) (hm : 0 < m)
    {j l : ℕ} {t : ℝ} (ht0 : 0 < t)
    (hj : (j:ℝ)+1+t ≤ mass S) (hl : mass S+t ≤ l)
    {a : ℤ} (ha : ∀ p ∈ hits S d, (p:ℤ) ∣ a) :
    I u b (fun _ n => if ((m+j:ℕ):ℝ) ≤ w S ((d:ℤ)*n+a) ∧
      w S ((d:ℤ)*n+a) ≤ ((m+l:ℕ):ℝ) then (0:ℝ) else 1) ≤
      (b:ℝ) * mass S / t^2 := by
  let P (n : ℕ) := ((m+j:ℕ):ℝ) ≤ w S ((d:ℤ)*n+a) ∧ w S ((d:ℤ)*n+a) ≤ ((m+l:ℕ):ℝ)
  have hP : Bdd fun _ n => if P n then (0:ℝ) else 1 := by
    refine ⟨1, fun _ _ => ?_⟩
    dsimp only
    split <;> simp
  have h₁ := hs.mass_sdiff_ge ht hm
  have h₂ := mass_sdiff_le S d
  rw [le_div_iff₀ (by positivity), ← I_mul_const u b hP]
  refine (I_mono u b (hP.mul (bdd_const _)) (bdd_sq_w (S \ hits S d)
    (fun n => (d:ℤ)*n+a)) ?_).trans ((I_affine_variance u b
    (fun p hp => (hs.small p (mem_sdiff.mp hp).1).1) (fun p hp => off_hits hp) a).trans
    (mul_le_mul_of_nonneg_left h₂ (by positivity)))
  intro X n
  split
  · rw [zero_mul]; exact sq_nonneg _
  · rename_i hf
    rw [one_mul, ← sq_abs (w _ _ - _)]
    apply pow_le_pow_left₀ ht0.le
    unfold P at hf
    rw [forced_count ha n,(hs.hits_card ht).1,Nat.cast_add,Nat.cast_add] at hf
    by_cases hlo : (j:ℝ) ≤ w (S \ hits S d) ((d:ℤ)*n+a)
    · have hu : (l:ℝ) < w (S \ hits S d) ((d:ℤ)*n+a) := by
        by_contra! hh
        exact hf ⟨by linarith,by linarith⟩
      exact le_trans (by linarith) (le_abs_self _)
    · exact le_trans (by linarith) (neg_le_abs _)

end Chowla.Divisors
end
end

-- Chowla.Divisors.Rows
noncomputable section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Divisors

variable {S T A : Finset ℕ} {D d m Q j l E : ℕ} {t U V Z : ℝ}

lemma bdd_fail (P : ℕ → Prop) [DecidablePred P] :
    Bdd fun _ n => if P n then (0:ℝ) else 1 := by
  refine ⟨1,fun _ _ => ?_⟩
  dsimp only
  split <;> simp

lemma card_le_mass (hQ : 0 < Q) (hA : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q) :
    (A.card:ℝ) ≤ 2 * Q * mass A := by
  unfold mass
  rw [mul_sum]
  calc
    _ = ∑ _d ∈ A, (1:ℝ) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro d hd
      rw [← div_eq_mul_inv, le_div_iff₀
        (Nat.cast_pos.mpr (hQ.trans_le (hA d hd).1)), one_mul]
      exact_mod_cast (hA d hd).2.le

lemma shift_cap {a : ℕ → ℤ} (hE : ∀ d ∈ A, E ∣ d)
    (ha : ∀ d ∈ A, (↑(d/E : ℕ):ℤ) ∣ a d) (z : ℤ) :
    (∑ d ∈ A, if (d:ℤ) ∣ z - a d then (1:ℝ) else 0) ≤ wPlus A E z := by
  apply sum_le_sum
  intro d hd
  split
  · rename_i hz
    have hv : (↑(d/E : ℕ):ℤ) ∣ d := Int.natCast_dvd_natCast.mpr
      (Nat.div_dvd_of_dvd (hE d hd))
    have hw := dvd_add (hv.trans hz) (ha d hd)
    rw [sub_add_cancel] at hw
    rw [ite_eq_left hw]
  · split <;> simp

lemma Separated.shift_hits (hs : Separated D m S T) (ht : Tagged D m S T d)
    {a : ℤ} (ha : (↑(d/D : ℕ):ℤ) ∣ a) : ∀ p ∈ hits S d, (p:ℤ) ∣ a := by
  intro p hp
  obtain ⟨hps,hpd⟩ := mem_hits_nat.mp hp
  obtain ⟨hp',-,hpd',-⟩ := hs.small p hps
  have hn := Nat.not_dvd_of_pos_of_lt hs.pos hpd'
  have hpdD : p ∣ D * (d/D) := (Nat.mul_div_cancel' ht.full).symm ▸ hpd
  exact (Int.natCast_dvd_natCast.mpr ((hp'.dvd_mul.mp hpdD).resolve_left hn)).trans ha

/-- Uniform finite conditions on the tagged family. -/
structure Bounds (A S T : Finset ℕ) (Q D m j l : ℕ) (t Z U V : ℝ) : Prop where
  qpos : 0 < Q
  span : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q
  tagged : ∀ d ∈ A, Tagged D m S T d
  sep : Separated D m S T
  mpos : 0 < m
  tpos : 0 < t
  zpos : 0 < Z
  ulo : 0 ≤ U
  jlo : (j:ℝ)+1+t ≤ mass S
  lhi : mass S+t ≤ l
  vhi : ((m+l:ℕ):ℝ)^l * Z * 16 ≤ V

lemma Bounds.sum_low (u : Cut) (b : ℕ) (h : Bounds A S T Q D m j l t Z U V)
    {a : ℕ → ℤ} (hE : ∀ d ∈ A, E ∣ d)
    (he : ∀ d ∈ A, (↑(d/E : ℕ):ℤ) ∣ a d)
    (ha : ∀ d ∈ A, (↑(d/D : ℕ):ℤ) ∣ a d) :
    (∑ d ∈ A, I u b (fun _ n => if U ≤ wPlus A E ((d:ℤ)*n+a d) then (0:ℝ) else 1))
      ≤ 2 * b * Q * (mass A * (mass S / t^2) + U * elementary S m * (mass S / m)^j) := by
  let P (z : ℤ) := ((m+j:ℕ):ℝ) ≤ w S z ∧ wPlus A E z < U
  let F : ℕ → Obs := fun d _ n => if P ((d:ℤ)*n+a d) then 1 else 0
  have hl : (∑ d ∈ A, I u b (F d)) ≤ U * ((2*Q*b:ℕ) : ℝ) * elementary S (m+j) :=
    sum_rare u b A S (fun d hd => ⟨h.qpos.trans_le (h.span d hd).1,(h.span d hd).2⟩)
      (fun p hp => (h.sep.small p hp).1) (m+j) a P h.ulo (fun _ hp => hp.1)
      (fun z hp => (shift_cap hE he z).trans hp.2.le)
  calc
    _ ≤ ∑ d ∈ A, (b * mass S / t^2 + I u b (F d)) := by
      apply sum_le_sum
      intro d hd
      have hsub := h.sep.I_intervalBad u b (h.tagged d hd) h.mpos h.tpos h.jlo h.lhi
        (h.sep.shift_hits (h.tagged d hd) (ha d hd))
      apply le_trans _ (add_le_add hsub (le_refl (I u b (F d))))
      rw [← I_add u b (bdd_fail _) (show Bdd (F d) from bdd_flag _)]
      apply I_mono u b (bdd_fail _) ((bdd_fail _).add (show Bdd (F d) from bdd_flag _))
      intro X n
      dsimp only [F,P]
      split_ifs <;> grind
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul]
      have hs0 := mass_nonneg S
      have hu := h.ulo
      have hcard := card_le_mass h.qpos h.span
      refine (add_le_add (mul_le_mul_of_nonneg_right hcard
        (show 0 ≤ (b:ℝ) * mass S / t^2 by positivity)) (hl.trans
        (mul_le_mul_of_nonneg_left (elementary_bound_add S h.mpos j) (by positivity)))).trans ?_
      push_cast
      exact le_of_eq (by ring)

lemma Separated.I_tag_mean (u : Cut) (b : ℕ) (hs : Separated D m S T)
    (ht : Tagged D m S T d) :
    I u b (fun _ n => w T ((d:ℤ)*n)) ≤ (b:ℝ)*(1+mass T) := by
  have h1 := hs.hits_card ht
  have hice := I_affine_mean u b (S := T \ hits T d) (d:=d)
    (fun p hp => (hs.large p (mem_sdiff.mp hp).1).1) (fun p hp => off_hits hp) 0
  simp only [add_zero] at hice
  have he (n : ℕ) : w T ((d:ℤ)*n) = 1 + w (T \ hits T d) ((d:ℤ)*n) := by
    simpa only [add_zero,h1.2,Nat.cast_one] using
      (forced_count (S := T) (d := d) (a:=0) (fun _ _ => dvd_zero _) n)
  simp only [he]
  rw [I_add u b (bdd_const _) (bdd_w _ _), I_const, hice, mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mass_sdiff_le _ _) (by positivity))

lemma Bounds.upper (h : Bounds A S T Q D m j l t Z U V) {z : ℤ}
    (hs : w S z ≤ ((m+l:ℕ):ℝ)) (ht : w T z ≤ Z) : w A z ≤ V := by
  rw [w_hits] at hs
  have hl : #(hits S z) ≤ m+l := by exact_mod_cast hs
  have hc : ((#(hits S z)).choose m:ℝ) ≤ ((m+l:ℕ):ℝ)^l := by
    have he := Nat.choose_symm (show m ≤ m+l by omega)
    rw [Nat.add_sub_cancel_left] at he
    exact_mod_cast (Nat.choose_le_choose m hl).trans (he ▸ Nat.choose_le_pow (m+l) l)
  exact (tagged_count_le A h.tagged z).trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul hc ht (w_nonneg _ _) (by positivity)) (by norm_num)).trans h.vhi)

lemma Bounds.I_high (u : Cut) (b : ℕ) (h : Bounds A S T Q D m j l t Z U V) (hd : d ∈ A) :
    I u b (fun _ n => if w A ((d:ℤ)*n) ≤ V then (0:ℝ) else 1)
      ≤ b * mass S / t^2 + b * (1 + mass T) / Z := by
  have hb := h.sep.I_intervalBad u b (h.tagged d hd) h.mpos h.tpos h.jlo h.lhi (a:=0)
    (fun _ _ => dvd_zero _)
  simp only [add_zero] at hb
  have hZ := h.zpos
  have htag := mul_le_mul_of_nonneg_right (h.sep.I_tag_mean u b (h.tagged d hd))
    (inv_nonneg.mpr hZ.le)
  rw [div_eq_mul_inv (b * (1+mass T))]
  apply le_trans _ (add_le_add hb htag)
  rw [← I_mul_const u b (bdd_w _ _), ← I_add u b (bdd_fail _)
    ((bdd_w _ _).mul (bdd_const _))]
  apply I_mono u b (bdd_fail _) ((bdd_fail _).add ((bdd_w _ _).mul (bdd_const _)))
  intro X n
  have h0 := mul_nonneg (w_nonneg T ((d:ℤ)*n)) (inv_nonneg.mpr hZ.le)
  split
  · split <;> linarith
  · rename_i hv
    split
    · rename_i hm
      have ht : Z < w T ((d:ℤ)*n) := lt_of_not_ge (fun ht => hv (h.upper hm.2 ht))
      rw [zero_add, ← div_eq_mul_inv,le_div_iff₀ hZ,one_mul]
      exact ht.le
    · exact le_add_of_nonneg_right h0

lemma Bounds.sum_high (u : Cut) (b : ℕ) (h : Bounds A S T Q D m j l t Z U V) :
    (∑ d ∈ A, I u b (fun _ n => if w A ((d:ℤ)*n) ≤ V then (0:ℝ) else 1))
      ≤ 2 * b * Q * mass A * (mass S / t^2 + (1 + mass T) / Z) := by
  apply (sum_le_sum (s := A) fun d hd => h.I_high u b hd).trans
  rw [sum_const,nsmul_eq_mul]
  have hs := mass_nonneg S
  have ht := mass_nonneg T
  have hz := h.zpos
  exact (mul_le_mul_of_nonneg_right (card_le_mass h.qpos h.span) (by positivity)).trans
    (le_of_eq (by ring))

end Chowla.Divisors
end
end

-- Chowla.Divisors.Choice
noncomputable section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Divisors

variable {S T A : Finset ℕ} {D Q m j l : ℕ} {t U V Z : ℝ} {J : Finset ℚ}

def losses (u : Cut) (b : ℕ) (A : Finset ℕ) (P : ℕ → ℤ → Prop)
    [∀ d, DecidablePred (P d)] : ℝ :=
  ∑ d ∈ A, I u b (fun _ n => if P d ((d:ℤ)*n) then (0:ℝ) else 1)

lemma losses_and (u : Cut) (b : ℕ) (A : Finset ℕ) (P R : ℕ → ℤ → Prop)
    [∀ d, DecidablePred (P d)] [∀ d, DecidablePred (R d)] :
    losses u b A (fun d z => P d z ∧ R d z) ≤ losses u b A P + losses u b A R := by
  unfold losses
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro d hd
  rw [← I_add u b (bdd_fail _) (bdd_fail _)]
  apply I_mono u b (bdd_fail _) ((bdd_fail _).add (bdd_fail _))
  intro X n
  split_ifs <;> grind

lemma losses_all (u : Cut) (b : ℕ) (A : Finset ℕ) (J : Finset ℚ)
    (P : ℚ → ℕ → ℤ → Prop) [∀ s d, DecidablePred (P s d)] :
    losses u b A (fun d z => ∀ s ∈ J, P s d z) ≤ ∑ s ∈ J, losses u b A (P s) := by
  let E (d : ℕ) (s : ℚ) : Obs :=
    fun _ n => if P s d ((d:ℤ)*n) then (0:ℝ) else 1
  have hE (d : ℕ) (s : ℚ) : Bdd (E d s) := bdd_fail _
  unfold losses
  rw [sum_comm (s := J)]
  apply sum_le_sum
  intro d hd
  rw [← I_sum u b J (E d) (fun s _ => hE d s)]
  apply I_mono u b (bdd_fail _) (bdd_sum _ _ (fun s _ => hE d s))
  intro X n
  have hn (s : ℚ) (_ : s ∈ J) : 0 ≤ E d s X n := by unfold E; split <;> simp
  split
  · exact sum_nonneg hn
  · rename_i hf
    push Not at hf
    obtain ⟨s,hs,hp⟩ := hf
    exact (show 1 ≤ E d s X n by simp [E,hp]).trans (single_le_sum hn hs)

lemma offset_dvd {d : ℕ} (hd : D ∣ d) {s : ℚ} (hs : (↑⌊(D:ℚ)*s⌋:ℚ) = D*s) :
    (↑(d/D : ℕ):ℤ) ∣ ⌊(d:ℚ)*s⌋ := by
  refine ⟨⌊(D:ℚ)*s⌋,?_⟩
  have he : (d:ℚ)*s = (((↑(d/D : ℕ):ℤ)*⌊(D:ℚ)*s⌋:ℤ):ℚ) := by
    rw [Int.cast_mul,Int.cast_natCast,hs,← mul_assoc,← Nat.cast_mul,
      Nat.div_mul_cancel hd]
  rw [he,Int.floor_intCast]

lemma Bounds.center (u : Cut) (b : ℕ) (h : Bounds A S T Q D m j l t Z U V) :
    losses u b A (fun _ z => U ≤ w A z ∧ w A z ≤ V) ≤
      2 * b * Q * (mass A * (mass S / t^2) + U * elementary S m * (mass S / m)^j) +
      2 * b * Q * mass A * (mass S / t^2 + (1 + mass T) / Z) := by
  apply (losses_and u b A (fun _ z => U ≤ w A z) (fun _ z => w A z ≤ V)).trans
  refine add_le_add ?_ (h.sum_high u b)
  simpa only [losses,wPlus,w,add_zero,Nat.div_one] using!
    h.sum_low u b (a := fun _ => 0) (E := 1)
      (fun _ _ => one_dvd _) (fun _ _ => dvd_zero _) (fun _ _ => dvd_zero _)

lemma Bounds.sides (u : Cut) (b : ℕ) (h : Bounds A S T Q D m j l t Z U V)
    (hJ : ∀ s ∈ J, (↑⌊(D:ℚ)*s⌋:ℚ) = D*s) :
    losses u b A (fun d z => ∀ s ∈ J, U ≤ wPlus A D (z+⌊(d:ℚ)*s⌋)) ≤
      J.card * (2 * b * Q * (mass A * (mass S / t^2) + U * elementary S m * (mass S / m)^j)) := by
  apply (losses_all u b A J (fun s d z => U ≤ wPlus A D (z+⌊(d:ℚ)*s⌋))).trans
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro s hs
  have hd (d : ℕ) (hd : d ∈ A) := (h.tagged d hd).full
  have ha (d : ℕ) (hd' : d ∈ A) := offset_dvd (hd d hd') (hJ s hs)
  exact h.sum_low u b (a := fun d => ⌊(d:ℚ)*s⌋) hd ha ha

/-- Each of the three error contributions is small at scale δ. -/
structure Tiny (A S T : Finset ℕ) (m j : ℕ) (t Z U δ : ℝ) : Prop where
  nonneg : 0 ≤ δ
  freq : mass S / t^2 ≤ δ
  extra : (1 + mass T) / Z ≤ δ
  rare : U * elementary S m * (mass S / m)^j ≤ mass A * δ

lemma Bounds.choices (u : Cut) (b : ℕ) (h : Bounds A S T Q D m j l t Z U V)
    (hJ : ∀ s ∈ J, (↑⌊(D:ℚ)*s⌋:ℚ) = D*s)
    {δ ε : ℝ} (ht : Tiny A S T m j t Z U δ) (he : (8+4*(J.card:ℝ))*δ ≤ ε) :
    losses u b A (fun d z => (U ≤ w A z ∧ w A z ≤ V) ∧
          (∀ s ∈ J, U ≤ wPlus A D (z+⌊(d:ℚ)*s⌋))) ≤ ε * b * Q * mass A := by
  have hμ := mass_nonneg A
  have h₁ := mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left ht.freq hμ) ht.rare)
    (show (0:ℝ) ≤ 2*b*Q by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (add_le_add ht.freq ht.extra)
    (show (0:ℝ) ≤ 2*b*Q*mass A by positivity)
  apply (losses_and u b A (fun _ z => U ≤ w A z ∧ w A z ≤ V)
    (fun d z => ∀ s ∈ J, U ≤ wPlus A D (z+⌊(d:ℚ)*s⌋))).trans
  apply (add_le_add (h.center u b) (h.sides u b hJ)).trans
  apply (add_le_add (add_le_add h₁ h₂)
    (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg J.card))).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg b)) (Nat.cast_nonneg Q)) hμ)
  exact le_of_eq (by ring)

end Chowla.Divisors
end
end

-- Chowla.Divisors.Tags
noncomputable section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Divisors

open Real

def pad (Q k : ℕ) := (Q-1)/k + 1

lemma pad_bounds {Q k : ℕ} (hk : Q < 16*k) (hu : k ≤ Q) :
    pad Q k ∈ Icc 1 16 ∧ Q ≤ k*pad Q k ∧ k*pad Q k < 2*Q := by
  have hk0 : 0 < k := by omega
  have h1 := (Nat.div_lt_iff_lt_mul hk0).mpr (show Q-1 < 16*k by omega)
  have h2 := (Nat.div_lt_iff_lt_mul hk0).mp (Nat.lt_succ_self ((Q-1)/k))
  have h3 := Nat.div_mul_le_self (Q-1) k
  unfold pad
  rw [mem_Icc,mul_comm k, Nat.succ_mul]
  rw [Nat.succ_mul] at h2
  exact ⟨⟨Nat.succ_pos _,h1⟩, by omega, by omega⟩

def core (D : ℕ) (h : Finset ℕ) := D * (∏ p ∈ h, p)
def tags (Q D : ℕ) (h : Finset ℕ) := block ((Q:ℝ) / core D h)
def code (Q D : ℕ) (z : (_h : Finset ℕ) × ℕ) :=
  let k := core D z.1 * z.2
  k * pad Q k
def family (Q D m : ℕ) (S : Finset ℕ) :=
  ((S.powersetCard m).sigma (fun h => tags Q D h)).image (code Q D)
def sector (Q C : ℕ) := (Ioc C Q).filter Nat.Prime

/-- The tag-prime construction only needs the simple numerical room condition
for a final prime larger than the whole small sector. -/
structure Room (Q D m C : ℕ) (S : Finset ℕ) : Prop where
  pos : 0 < D
  cD : D ≤ C
  cBig : 100000000 ≤ C
  enough : 16 * (C:ℝ) * (D * (C:ℝ)^m) ≤ Q
  small : ∀ p ∈ S, p.Prime ∧ 16 < p ∧ D < p ∧ m ≤ p ∧ p ≤ C

variable {Q D m C : ℕ} {S h : Finset ℕ} {r : ℕ}

lemma Room.sep (H : Room Q D m C S) : Separated D m S (sector Q C) where
  pos := H.pos
  small p hp := by
    obtain ⟨hp₁,hp₂,hp₃,hp₄,_⟩ := H.small p hp
    exact ⟨hp₁,hp₂,hp₃,hp₄⟩
  large r hr := by
    obtain ⟨hr,hp⟩ := mem_filter.mp hr
    have hc := (mem_Ioc.mp hr).1
    exact ⟨hp,by have := H.cBig; omega,H.cD.trans_lt hc,
      fun p hp => (H.small p hp).2.2.2.2.trans_lt hc⟩

lemma Room.core_bounds (H : Room Q D m C S) (hh : h ∈ S.powersetCard m) :
    0 < core D h ∧ 16 * (C:ℝ) ≤ (Q:ℝ) / core D h ∧ (Q:ℝ) / core D h ≤ Q := by
  obtain ⟨hh',hm⟩ := mem_powersetCard.mp hh
  have hcore : 0 < core D h :=
    Nat.mul_pos H.pos (prod_pos (fun p hp => (H.small p (hh' hp)).1.pos))
  have hu : core D h ≤ D * C^m := by
    unfold core
    apply Nat.mul_le_mul_left
    rw [← hm,← prod_const]
    exact prod_le_prod (fun p hp => (H.small p (hh' hp)).2.2.2.2)
  refine ⟨hcore,?_,div_le_self (by positivity) (by exact_mod_cast hcore)⟩
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hu :
    (core D h:ℝ) ≤ D * (C:ℝ)^m) (by positivity)).trans H.enough

lemma Room.data (H : Room Q D m C S) (hh : h ∈ S.powersetCard m)
    (hr : r ∈ tags Q D h) :
    r ∈ sector Q C ∧ pad Q (core D h*r) ∈ Icc 1 16 ∧
    Q ≤ code Q D ⟨h,r⟩ ∧ code Q D ⟨h,r⟩ < 2*Q := by
  obtain ⟨hpos,hlo,hhi⟩ := H.core_bounds hh
  obtain ⟨hr₀,hr₁,hr₂⟩ := (mem_block (by positivity)).mp hr
  have hrC : C < r := by exact_mod_cast (show (C:ℝ) < r by linarith)
  have hrQ : r ≤ Q := by exact_mod_cast hr₂.trans hhi
  rw [div_lt_iff₀ (by norm_num),div_lt_iff₀ (by positivity)] at hr₁
  rw [le_div_iff₀ (by positivity)] at hr₂
  refine ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hrC,hrQ⟩,hr₀⟩,pad_bounds ?_ ?_⟩
  · exact_mod_cast (show (Q:ℝ) < 16*(core D h*r) by linarith)
  · exact_mod_cast (show (core D h:ℝ)*r ≤ Q by linarith)

lemma Room.inj (H : Room Q D m C S) :
    Set.InjOn (code Q D) (↑((S.powersetCard m).sigma (fun h => tags Q D h))) := by
  have he (h : Finset ℕ) (r : ℕ) (hh : h ∈ S.powersetCard m) (hr : r ∈ tags Q D h) :
      hits S (code Q D ⟨h,r⟩) = h ∧ hits (sector Q C) (code Q D ⟨h,r⟩) = {r} := by
    obtain ⟨hr',ha,_⟩ := H.data hh hr
    exact H.sep.hits_exact hh hr' ha rfl
  rintro ⟨h,r⟩ hx ⟨k,s⟩ hy heq
  obtain ⟨hh,hr⟩ := mem_sigma.mp hx
  obtain ⟨hk,hs⟩ := mem_sigma.mp hy
  obtain ⟨hh',hr'⟩ := he h r hh hr
  obtain ⟨hk',hs'⟩ := he k s hk hs
  rw [heq,hk'] at hh'
  rw [heq,hs'] at hr'
  simp only [singleton_inj] at hr'
  rw [hh',hr']

lemma Room.output (H : Room Q D m C S) {d : ℕ} (hd : d ∈ family Q D m S) :
    (Q ≤ d ∧ d < 2*Q) ∧ Tagged D m S (sector Q C) d := by
  obtain ⟨⟨h,r⟩,hmem,rfl⟩ := mem_image.mp hd
  obtain ⟨hh,hr⟩ := mem_sigma.mp hmem
  obtain ⟨hr',ha,hspan⟩ := H.data hh hr
  exact ⟨hspan,h,hh,r,hr',pad Q (core D h*r),ha,rfl⟩

lemma Room.qpos (H : Room Q D m C S) : 0 < Q := by
  have := H.pos
  have hc : 0 < C := H.pos.trans_le H.cD
  exact Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) H.enough)

lemma Room.tags_lower (H : Room Q D m C S) (hh : h ∈ S.powersetCard m) :
    (Q:ℝ) * weight h ≤ 8 * D * log Q * ((tags Q D h).card:ℝ) := by
  obtain ⟨hpos,hlo,hhi⟩ := H.core_bounds hh
  have hx : (100000000:ℝ) ≤ (Q:ℝ) / core D h := by
    have : (100000000:ℝ) ≤ C := by exact_mod_cast H.cBig
    linarith
  have hx0 : 0 < (Q:ℝ) / core D h := by linarith
  have hlog := log_pos (show 1 < (Q:ℝ) / core D h by linarith)
  have hu := (div_le_iff₀ (by positivity)).mp (card_block_lower hx)
  have hlog' := log_le_log hx0 hhi
  have hD := H.pos
  calc
    _ = (D:ℝ) * ((Q:ℝ) / core D h) := by
      unfold weight core
      rw [Nat.cast_mul,div_eq_mul_inv,mul_inv,← mul_assoc, mul_comm (D:ℝ) (Q:ℝ),
        mul_assoc,← mul_assoc (D:ℝ),mul_inv_cancel₀ (by positivity),one_mul]
    _ ≤ (D:ℝ) * (((tags Q D h).card:ℝ)*(8*log ((Q:ℝ) / core D h))) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    _ ≤ _ := by
      have h' := mul_le_mul_of_nonneg_left hlog'
        (show 0 ≤ (D:ℝ)*(tags Q D h).card by positivity)
      linarith only [h']

lemma Room.mass_lower (H : Room Q D m C S) :
    elementary S m ≤ 16 * D * log Q * mass (family Q D m S) := by
  have hQ : 0 < (Q:ℝ) := Nat.cast_pos.mpr H.qpos
  have e : (family Q D m S).card = ∑ h ∈ S.powersetCard m, (tags Q D h).card := by
    unfold family
    rw [card_image_of_injOn H.inj,card_sigma]
  have h1 : (Q:ℝ) * elementary S m ≤ 8 * D * log Q * ((family Q D m S).card:ℝ) := by
    rw [elementary,e,Nat.cast_sum,mul_sum,mul_sum]
    exact sum_le_sum fun h hh => H.tags_lower hh
  have h2 := card_le_mass H.qpos (fun d hd => (H.output hd).1)
  have h3 := log_nonneg (show 1 ≤ (Q:ℝ) by exact_mod_cast H.qpos)
  apply le_of_mul_le_mul_left _ hQ
  apply h1.trans
  exact (mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 8*D*log Q by positivity)).trans
    (le_of_eq (by ring))

end Chowla.Divisors
end
end

-- Chowla.Divisors.Truncation
noncomputable section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Divisors

variable {A : Finset ℕ} {Q : ℕ} {U V ε : ℝ}

lemma center_le_joint (u : Cut) (b : ℕ) (A : Finset ℕ) (U V : ℝ) (P : ℕ → ℤ → Prop)
    [∀ d, DecidablePred (P d)] :
    losses u b A (fun _ z => U ≤ w A z ∧ w A z ≤ V) ≤
    losses u b A (fun d z => (U ≤ w A z ∧ w A z ≤ V) ∧ P d z) := by
  apply sum_le_sum
  intro d hd
  apply I_mono u b (bdd_fail _) (bdd_fail _)
  intro X n
  split_ifs <;> grind

lemma center_loss (u : Cut) (b : ℕ) (hQ : 0 < Q)
    (hA : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q) (hμ : 0 < mass A)
    (h : losses u b A (fun _ z => U ≤ w A z ∧ w A z ≤ V) ≤
      ε * b * Q * mass A) :
    I u b (fun _ n => w A n / mass A - W A U V n) ≤ ε * b := by
  let F (z : ℤ) := if U ≤ w A z ∧ w A z ≤ V then (0:ℝ) else 1
  have hf (z : ℤ) : |F z| ≤ 1 := by unfold F; split <;> simp
  let G (d : ℕ) : Obs := fun _ n => if d ∣ n then F n else 0
  have hg (d : ℕ) : Bdd (G d) := by
    refine ⟨1,fun X n => ?_⟩
    unfold G
    split
    · exact hf _
    · simp
  have hp (d : ℕ) (hd : d ∈ A) :
      (Q:ℝ) * I u b (G d) ≤ I u b (fun _ n => F ((d:ℤ)*n)) := by
    have hd' := hQ.trans_le (hA d hd).1

    have e := I_progression u b hf hd' 0
    simp only [add_zero,sub_zero,Int.natCast_dvd_natCast] at e
    rw [e]
    change _ ≤ I u (d*b) (G d)
    apply le_trans _ (I_mono_time u (Nat.mul_le_mul_right b (hA d hd).1)
      (hg d) (fun X n => by unfold G F; split_ifs <;> simp))
    apply le_of_eq
    symm
    apply I_period_scale u b Q (Nat.factorial_pos (2*Q))
      (fun n => if d ∣ n then F n else 0) (hg d)
    intro x
    have he : x+(2*Q).factorial ≡ x [MOD (2*Q).factorial] := by
      show (x+(2*Q).factorial) % (2*Q).factorial = x % (2*Q).factorial
      rw [Nat.add_mod_right]
    simp only [he.dvd_iff (Nat.dvd_factorial hd' (hA d hd).2.le),F,w_modEq hQ hA he]
  have hall := (sum_le_sum hp).trans h
  rw [← mul_sum, ← I_sum u b _ G (fun d _ => hg d)] at hall
  have hsum (X n : ℕ) : (∑ d ∈ A, G d X n) =
      (w A n / mass A - W A U V n) * mass A := by
    have he : (∑ d ∈ A, G d X n) = w A n * F n := by
      rw [w_nat,sum_mul]
      apply sum_congr rfl
      intro d hd
      unfold G
      split <;> simp
    rw [he]
    unfold F W
    split
    · simp
    · rw [sub_zero,mul_one,div_mul_cancel₀ _ hμ.ne']
  simp only [hsum] at hall
  have hb : Bdd (fun _ n => w A n / mass A - W A U V n) := by
    refine ⟨A.card / mass A,fun X n => ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr (W_le ..))]
    exact (sub_le_self _ (W_nonneg ..)).trans (div_le_div_of_nonneg_right (w_le_card ..) hμ.le)
  rw [I_mul_const u b hb,← mul_assoc] at hall
  have h' := le_of_mul_le_mul_right hall hμ
  rw [mul_comm (ε * b)] at h'
  exact le_of_mul_le_mul_left h' (Nat.cast_pos.mpr hQ)

end Chowla.Divisors
end
end

-- Chowla.Divisors.Room
noncomputable section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Divisors

open Real Filter
variable {D Q : ℕ} {γ δ x : ℝ}

def ceilingPrime (m : ℕ) := 16^(m*m)

lemma Ready.space (H : Ready D γ δ x) (hQ : 1 < Q) (hx : x = log (log Q)) :
    16 * (ceilingPrime (order x):ℝ) * (D * (ceilingPrime (order x):ℝ)^(order x)) ≤ Q := by
  let m := order x
  let C := ceilingPrime m
  have hD := H.Dpos
  have hm := H.mpos
  have hC : 0 < C := by unfold C ceilingPrime; positivity
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast H.mpos
  have hQ1 : (1:ℝ) < Q := by exact_mod_cast hQ
  have h16 := log_le_sub_one_of_pos (show (0:ℝ) < 16 by norm_num)
  have hc : log C = (m:ℝ)^2 * log 16 := by
    unfold C ceilingPrime
    rw [Nat.cast_pow, log_pow, Nat.cast_mul]
    norm_num [sq]
  have hD' : log D ≤ (m:ℝ) := (log_le_sub_one_of_pos (Nat.cast_pos.mpr hD)).trans
    ((sub_le_self _ zero_le_one).trans (by exact_mod_cast H.m_big.2))
  change 16 * (C:ℝ) * (D * (C:ℝ)^m) ≤ Q
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow,hc]
  calc
    _ ≤ 50 * (m:ℝ)^3 := by
      have hm2 : (m:ℝ) ≤ (m:ℝ)^2 := by nlinarith
      have hm3 : (m:ℝ)^2 ≤ (m:ℝ)^3 := by nlinarith only [mul_le_mul_of_nonneg_left hm2 (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
      linarith only [hm1,hm2,hm3,h16,hD',mul_le_mul_of_nonneg_left h16 (sq_nonneg (m:ℝ)),
        mul_le_mul_of_nonneg_left h16 (show 0 ≤ (m:ℝ)^3 by positivity)]

    _ ≤ exp (7*x/10) * exp (3*x/10) := by
      have he : 50 ≤ exp (7*x/10) := by linarith only [H.xbig,add_one_le_exp (7*x/10)]
      have he' : (m:ℝ)^3 ≤ exp (3*x/10) := by
        rw [show 3*x/10 = (↑(3:ℕ):ℝ)*(x/10) by norm_num; ring,exp_nat_mul]
        exact pow_le_pow_left₀ (Nat.cast_nonneg m) (order_bound x) 3
      exact mul_le_mul he he' (by positivity) (by positivity)
    _ = log Q := by
      rw [← exp_add,show 7*x/10+3*x/10=x by ring,hx,exp_log (log_pos hQ1)]

lemma Ready.pools (H : Ready D γ δ x) (hQ : 1 < Q) (hx : x = log (log Q)) :
    ∃ S : Finset ℕ, Room Q D (order x) (ceilingPrime (order x)) S ∧
      slope * x ≤ mass S ∧ mass S ≤ slope * x + 1 := by
  obtain ⟨hs,-,hlog⟩ := H.supply
  obtain ⟨S,hp,hlo,hhi⟩ := small_supply H.m_big.1 (show 0 < slope*x by linarith) hlog
  have h8 := H.m_big.1
  have hm : order x ≤ order x * order x := Nat.le_mul_self _
  have hm' : order x < 16^(order x) := Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_left (by norm_num) _)
  have hd : D ≤ 16^(order x) := H.m_big.2.trans hm'.le
  refine ⟨S,⟨H.Dpos, hd.trans (Nat.pow_le_pow_right (by norm_num) hm),?_,H.space hQ hx,?_⟩,hlo,hhi⟩
  · exact le_trans (by norm_num : 100000000 ≤ (16:ℕ)^8)
      (Nat.pow_le_pow_right (by norm_num) (h8.trans hm))
  · intro p hp'
    obtain ⟨p₁,p₂,p₃⟩ := hp p hp'
    have h16 : 16 ≤ 16^(order x) := by
      simpa using Nat.pow_le_pow_right (n:=16) (by norm_num) (show 1 ≤ order x by omega)
    exact ⟨p₁,h16.trans_lt p₂,hd.trans_lt p₂,(hm'.trans p₂).le,p₃⟩

end Chowla.Divisors
end
end

-- Chowla.Divisors.Assemble
noncomputable section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Divisors

open Real Filter

variable {D Q : ℕ} {γ δ x : ℝ} {S : Finset ℕ}

lemma Ready.tilt (H : Ready D γ δ x) (hQ : 1 < Q) (hx : x = log (log Q))
    (R : Room Q D (order x) (ceilingPrime (order x)) S)
    (hs : slope*x ≤ mass S) :
    0 < mass (family Q D (order x) S) ∧
      log (1 / mass (family Q D (order x) S)) ≤ (log Q)^(1/5:ℝ) * x := by
  have hm := H.mpos
  have hD := H.Dpos
  have hQ1 : (1:ℝ) < Q := by exact_mod_cast hQ
  have hlog := log_pos hQ1
  have hlo := elementary_lower S H.mpos (H.supply.1.trans hs)
    (fun p hp => (R.small p hp).2.2.2.1)
  have he := hlo.trans R.mass_lower
  have hμ : 0 < mass (family Q D (order x) S) := by
    by_contra! h
    have h' := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 16*D*log Q by positivity) h
    exact (not_lt.mpr (he.trans h')) (by positivity)
  refine ⟨hμ,(log_le_log (by positivity) ?_).trans (H.allowance hQ hx)⟩
  rw [div_le_iff₀ hμ]
  rw [inv_pow,← one_div,div_le_iff₀ (by positivity)] at he
  exact he.trans (le_of_eq (by ring))

lemma Ready.bounds (H : Ready D γ δ x)
    (R : Room Q D (order x) (ceilingPrime (order x)) S)
    (hs : slope*x ≤ mass S) (hs' : mass S ≤ slope*x+1) :
    Bounds (family Q D (order x) S) S (sector Q (ceilingPrime (order x)))
      Q D (order x) (lower x γ) (upper x γ) (γ*x) (exp (2*x)) (bot x γ) (top x γ) where
  qpos := R.qpos
  span _d hd := (R.output hd).1
  tagged _d hd := (R.output hd).2
  sep := R.sep
  mpos := H.mpos
  tpos := mul_pos H.gpos H.xpos
  zpos := exp_pos _
  ulo := (exp_pos _).le
  jlo := H.left.2.trans hs
  lhi := (add_le_add hs' le_rfl).trans H.right.1
  vhi := H.upper_cap

lemma Ready.tiny (H : Ready D γ δ x) (hQ : 1 < Q) (hx : x = log (log Q))
    (R : Room Q D (order x) (ceilingPrime (order x)) S)
    (hs' : mass S ≤ slope*x+1) :
    Tiny (family Q D (order x) S) S (sector Q (ceilingPrime (order x)))
      (order x) (lower x γ) (γ*x) (exp (2*x)) (bot x γ) δ := by
  have hs := hs'.trans H.supply.2.1
  refine ⟨H.dpos.le, H.freq_cap hs,H.extra_cap ?_,?_⟩
  · have hQ1 : (1:ℝ) < Q := by exact_mod_cast hQ
    rw [hx,exp_log (log_pos hQ1)]
    apply mass_le_harmonic
    intro r hr
    obtain ⟨hr₁,hr₂⟩ := mem_filter.mp hr
    exact ⟨hr₂.pos,(mem_Ioc.mp hr₁).2⟩
  · have h0 : 0 ≤ bot x γ := (exp_pos _).le
    have hm := mass_nonneg S
    have hμ := mass_nonneg (family Q D (order x) S)
    have hQ1 : (1:ℝ) < Q := by exact_mod_cast hQ
    have hlog := log_pos hQ1
    have h1 := mul_le_mul_of_nonneg_left R.mass_lower h0
    have h2 := pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right hs (show 0 ≤ (order x:ℝ) by positivity)) (lower x γ)
    have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
    apply h3.trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (H.rare_cap hQ hx) hμ)
    exact le_of_eq (by ring)

end Chowla.Divisors
end
end

-- Chowla.Divisors.Families
noncomputable section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Divisors

open Real Filter

/-- Tagged families at all sufficiently large scales. The loss estimate holds
simultaneously in every ordinary cutoff law and at every integer initial segment.
The center loss is stated separately in the original normalization. -/
theorem families (J : Finset ℚ) (D : ℕ)
    (hJ : ∀ s ∈ J, (↑⌊(D:ℚ)*s⌋:ℚ) = D*s) (hD : 0 < D) :
    ∃ c : ℝ, 0 < c ∧ ∀ γ : ℝ, 0 < γ → γ < c → ∀ η : ℝ, 0 < η →
    ∀ᶠ Q : ℕ in atTop, ∃ A : Finset ℕ,
      (∀ d ∈ A, Q ≤ d ∧ d < 2*Q) ∧ (∀ d ∈ A, D ∣ d) ∧
      0 < mass A ∧ log (1 / mass A) ≤ (log Q)^(1/5:ℝ) * log (log Q) ∧
      (∀ u b, losses u b A (fun d z =>
        (exp ((c-γ)*log (log Q)^2) ≤ w A z ∧ w A z ≤ exp ((c+γ)*log (log Q)^2)) ∧
          (∀ s ∈ J, exp ((c-γ)*log (log Q)^2) ≤ wPlus A D (z+⌊(d:ℚ)*s⌋)))
          ≤ η*b*Q*mass A) ∧
      (∀ u b, I u b (fun _ n => w A n / mass A -
        W A (exp ((c-γ)*log (log Q)^2)) (exp ((c+γ)*log (log Q)^2)) n) ≤ η*b) := by
  refine ⟨rate,rate_pos,?_⟩
  intro γ hγ hg η hη
  let δ : ℝ := η / (8+4*(J.card:ℝ))
  have hδ : 0 < δ := by unfold δ; positivity
  have he : (8+4*(J.card:ℝ))*δ ≤ η := by
    unfold δ
    exact le_of_eq (mul_div_cancel₀ _ (by positivity))
  have hll : Tendsto (fun Q : ℕ => log (log Q)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_gt_atTop (1:ℕ),
    hll.eventually (eventually_ready hD hγ hg hδ)] with Q hQ H
  let x := log (log Q)
  obtain ⟨S,hR,hlo,hhi⟩ := H.pools hQ rfl
  obtain ⟨hμ,hl⟩ := H.tilt hQ rfl hR hlo
  have hb := H.bounds hR hlo hhi
  have ht := H.tiny hQ rfl hR hhi
  let A := family Q D (order x) S
  have hc (u : Cut) (b : ℕ) := hb.choices u b hJ ht he
  refine ⟨A,hb.span,fun d hd => (hb.tagged d hd).full,hμ,hl,hc,?_⟩
  intro u b
  exact center_loss u b hb.qpos hb.span hμ
    ((center_le_joint u b A (bot x γ) (top x γ)
      (fun d z => ∀ s ∈ J, bot x γ ≤ wPlus A D (z+⌊(d:ℚ)*s⌋))).trans (hc u b))

end Chowla.Divisors
end
end

-- Chowla.MarkedArithmetic.Shared
noncomputable section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open Real
variable {κ ι : Type} [Fintype κ] [Fintype ι]
variable {A : ι → Finset ℕ} {P U H N : ℝ}

/-- The exceptional primes are the prime divisors of nonzero pair differences. -/
def bad (z : κ → ℤ) := (univ : Finset (κ × κ)).biUnion
  (fun e => (z e.1 - z e.2).natAbs.primeFactors)

lemma bad_mem {z : κ → ℤ} (hz : Function.Injective z) {i j : κ} (hij : i ≠ j)
    {p : ℕ} (hp : p.Prime) (hd : (p:ℤ) ∣ z i-z j) :
    p ∈ bad z := by
  refine mem_biUnion.mpr ⟨(i,j),mem_univ _,Nat.mem_primeFactors.mpr ⟨hp,?_,?_⟩⟩
  · simpa using Int.natAbs_dvd_natAbs.mpr hd
  · exact Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr (hz.ne hij))

lemma card_factors_le {n : ℕ} {L : ℝ} (hL : 0 ≤ L) (hn : (n:ℝ) ≤ exp L) :
    (n.primeFactors.card:ℝ) ≤ 2*L := by
  rcases Nat.eq_zero_or_pos n with h|h
  · simp only [h,Nat.primeFactors_zero,card_empty,Nat.cast_zero]; positivity
  have h2 : 2^(n.primeFactors.card) ≤ n := by
    apply le_trans _ (Nat.le_of_dvd h (Nat.prod_primeFactors_dvd n))
    rw [← prod_const]
    exact prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have he := log_le_log (show (0:ℝ) < 2^n.primeFactors.card by positivity)
    ((show (2:ℝ)^n.primeFactors.card ≤ n by exact_mod_cast h2).trans hn)
  rw [log_pow,log_exp] at he
  have hlog := log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by positivity)
  rw [log_inv] at hlog
  have hh : (1:ℝ)/2 ≤ log 2 := by linarith only [hlog]
  linarith only [he,mul_le_mul_of_nonneg_left hh
    (Nat.cast_nonneg n.primeFactors.card : (0:ℝ) ≤ n.primeFactors.card)]

lemma bad_card {z : κ → ℤ} {L : ℝ} (hL : 0 ≤ L)
    (hz : ∀ i j, ((z i-z j).natAbs:ℝ) ≤ exp L) :
    ((bad z).card:ℝ) ≤ (Fintype.card κ:ℝ)^2 * (2*L) := by
  unfold bad
  apply (Nat.cast_le.mpr card_biUnion_le).trans
  rw [Nat.cast_sum]
  have he : (Fintype.card κ:ℝ)^2 * (2*L) = ∑ _i : κ × κ, 2*L := by
    simp [Fintype.card_prod,sq]
  rw [he]
  exact sum_le_sum fun i _ => card_factors_le hL (hz i.1 i.2)

def row (v : κ → Tuple A) := fun k => modulus (v k)

omit [Fintype κ] in
lemma slot_dvd (v : κ → Tuple A) (k : κ) (i : ι) : (v k i:ℕ) ∣ row v k :=
  dvd_prod_of_mem (fun i => (v k i:ℕ)) (mem_univ i)

lemma Data.coset (h : Data A P U H N) (v : κ → Tuple A) (z : κ → ℤ)
    {x y : ℤ} (hx : ∀ k, (row v k:ℤ) ∣ x+z k) (hy : ∀ k, (row v k:ℤ) ∣ y+z k) :
    (rad (primes (flatten κ A v)):ℤ) ∣ x-y := by
  apply rad_dvd (fun p hp => ((h.matrix κ).mem _ hp).1)
  intro p hp
  obtain ⟨⟨k,i⟩,_,rfl⟩ := mem_image.mp hp
  have hd := Int.natCast_dvd_natCast.mpr (slot_dvd v k i)
  simpa only [add_sub_add_right_eq_sub] using! hd.trans (dvd_sub (hx k) (hy k))

lemma Data.event_upper (h : Data A P U H N) (v : κ → Tuple A)
    (z : κ → ℤ) (a : ℤ) (n : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (hsol : ∀ x : ℤ, (∀ k, (row v k:ℤ) ∣ x+z k) →
      (rad (primes (flatten κ A v)):ℝ)⁻¹ ≤ c) :
    ∑ t ∈ range n, event (row v) z (a+t) ≤ 1 + n*c := by
  by_cases hx : ∃ x : ℤ, ∀ k, (row v k:ℤ) ∣ x+z k
  · obtain ⟨x,hx⟩ := hx
    let d := rad (primes (flatten κ A v))
    have hd : 0 < d := rad_pos (fun p hp => ((h.matrix κ).mem _ hp).1)
    calc
      (∑ t ∈ range n, event (row v) z (a+t)) ≤ ∑ t ∈ range n, if (d:ℤ) ∣ a-x+t then (1:ℝ) else 0 := by
        apply sum_le_sum
        intro t ht
        by_cases ht' : ∀ k, (row v k:ℤ) ∣ a+t+z k
        · rw [event_yes ht',← add_sub_right_comm a (t:ℤ) x, ite_eq_left (h.coset v z ht' hx)]
        · rw [event_no ht']
          split <;> simp
      _ ≤ n * (d:ℝ)⁻¹ + 1 := Divisors.sum_shift_dvd_le _ _ hd
      _ ≤ _ := by
        rw [add_comm]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hsol x hx) (by positivity))
  · push Not at hx
    have hzero (t : ℕ) : event (row v) z (a+t) = 0 :=
      event_no (fun hh => by obtain ⟨k,hk⟩ := hx (a+t); exact hk (hh k))
    simp only [hzero,sum_const_zero]
    positivity

/-- A repeated label in two different rows is the only obstruction to
the exact independent density formula. Repeated labels within one row
are kept with their full powers, covered by Chinese remaindering. -/
lemma Data.event_distinct (h : Data A P U H N) (v : κ → Tuple A)
    (z : κ → ℤ) (hz : Function.Injective z) (a : ℤ) (n : ℕ) :
    |(∑ t ∈ range n, event (row v) z (a+t)) -
      n * (modulus (flatten κ A v):ℝ)⁻¹| ≤
      1 + n * (P⁻¹ * cost (bad z) (primes (flatten κ A v))) := by
  have hp : 0 < P := zero_lt_one.trans_le h.ppos
  have hc : 0 ≤ P⁻¹ * cost (bad z) (primes (flatten κ A v)) :=
    mul_nonneg (by positivity) (cost_nonneg ..)
  by_cases hne : ∀ k m : κ, k ≠ m → ∀ i j : ι, (v k i:ℕ) ≠ v m j
  · have hco : Pairwise (Function.onFun Nat.Coprime (row v)) := by
      intro k m hkm
      apply Nat.Coprime.prod_right (s:=fun j => (v m j:ℕ))
      intro j _
      apply Nat.Coprime.prod_left (s:=fun i => (v k i:ℕ))
      intro i _
      exact (Nat.coprime_primes (h.prime _ _ (v k i).property)
        (h.prime _ _ (v m j).property)).mpr (hne _ _ hkm _ _)
    rw [modulus_flatten]
    exact (abs_sum_event_crt (fun k => h.mod_pos (v k)) hco z a n).trans
      (le_add_of_nonneg_right (by positivity))
  · push Not at hne
    obtain ⟨k,m,hkm,i,j,he⟩ := hne
    have H1 := (h.matrix κ).repeated_saving (bad z) (flatten κ A v)
      (show (k,i) ≠ (m,j) from fun e => hkm (congrArg Prod.fst e)) he
    have H2 : ∑ t ∈ range n, event (row v) z (a+t) ≤
        1 + n * (P⁻¹ * cost (bad z) (primes (flatten κ A v))) := by
      apply h.event_upper _ _ _ _ hc
      intro x hx
      have hk := (Int.natCast_dvd_natCast.mpr (slot_dvd v k i)).trans (hx k)
      have hm := (Int.natCast_dvd_natCast.mpr (slot_dvd v m j)).trans (hx m)
      rw [← he] at hm
      have hd := dvd_sub hk hm
      rw [add_sub_add_left_eq_sub] at hd
      have hb := bad_mem hz hkm (h.prime _ _ (v k i).property) hd
      have hmem : (v k i:ℕ) ∈ primes (flatten κ A v) :=
        mem_image.mpr ⟨(k,i),mem_univ _,rfl⟩
      exact cost_saving _ _ (fun p hp => ((h.matrix κ).mem _ hp).1) hb hmem
        (h.minimum _ _ (v k i).property) hp
    have hl : 0 ≤ ∑ t ∈ range n, event (row v) z (a+t) :=
      sum_nonneg fun _ _ => event_nonneg _ _ _
    exact abs_le.mpr ⟨by linarith only [hl,mul_le_mul_of_nonneg_left H1 (Nat.cast_nonneg n)],
      (sub_le_self _ (by positivity)).trans H2⟩

end Chowla.MarkedArithmetic
end
end

-- Chowla.MarkedArithmetic.Moments
noncomputable section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A : ι → Finset ℕ} {P U H N L : ℝ}

abbrev rows (κ : Type) (A : ι → Finset ℕ) (i : κ × ι) := A i.2

def raw (A : ι → Finset ℕ) (z : κ → ℤ) (a : ℤ) (n : ℕ) :=
  ∑ w : Tuple (rows κ A),
    ∑ t ∈ range n, event (row ((flatten κ A).symm w)) z (a+t)

omit [DecidableEq κ] in
def moment (A : ι → Finset ℕ) (z : κ → ℤ) (a : ℤ) (n : ℕ) :=
  ∑ t ∈ range n, ∏ k, ρ A (a+t+z k)

omit [DecidableEq κ] in
lemma moment_nonneg (A : ι → Finset ℕ) (z : κ → ℤ) (a : ℤ) (n : ℕ) :
    0 ≤ moment A z a n := sum_nonneg fun _t _ => prod_nonneg fun _k _ => ρ_nonneg ..

omit [DecidableEq ι] [DecidableEq κ] in
lemma combined_rows (A : ι → Finset ℕ) :
    combined (rows κ A) = (combined A)^Fintype.card κ := by
  unfold combined rows
  rw [Fintype.prod_prod_type]
  simp

lemma moment_eq (A : ι → Finset ℕ) (z : κ → ℤ) (a : ℤ) (n : ℕ) :
    moment A z a n = (combined (rows κ A))⁻¹ * raw A z a n := by
  rw [moment,raw, sum_comm (s:=univ),mul_sum]
  apply sum_congr rfl
  intro t _
  rw [← Equiv.sum_comp (flatten κ A),combined_rows]
  simp only [ρ,prod_mul_distrib,prod_const,card_univ,inv_pow,Equiv.symm_apply_apply]
  rw [Fintype.prod_sum]
  rfl

/-- Explicit finite moment bound. R is an upper bound for the number of
rows and K bounds the total number of slots. The final multiplier is 1/P
for the independent-density estimate and 1 for the unrestricted upper bound. -/
def budget (R K n : ℕ) (U H N L d : ℝ) : ℝ :=
  H^K * (N^K + n*d*(1+U+K+(R:ℝ)^2*(2*L))^K)

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
lemma Data.budget_nonneg (h : Data A P U H N) (R K n : ℕ) (hL : 0 ≤ L) {d : ℝ}
    (hd : 0 ≤ d) : 0 ≤ budget R K n U H N L d := by
  have hH := zero_le_one.trans h.hpos
  have hN := zero_le_one.trans h.npos
  have hU := h.upos
  unfold budget
  positivity

private lemma Data.cost_sum (h : Data A P U H N) {R K n : ℕ}
    (hK : Fintype.card (κ × ι) ≤ K) (hL : 0 ≤ L) {d : ℝ} (hd : 0 ≤ d)
    (B : Finset ℕ) (hb : (B.card:ℝ) ≤ (R:ℝ)^2*(2*L)) :
    (combined (rows κ A))⁻¹ *
      (∑ w : Tuple (rows κ A), (1 + n * (d * cost B (primes w)))) ≤
      budget R K n U H N L d := by
  have hm := h.matrix κ
  have hH := zero_le_one.trans h.hpos
  have hU := h.upos
  have hs : (combined (rows κ A))⁻¹ ≤ H^K :=
    hm.combined_inv_le.trans (pow_le_pow_right₀ h.hpos hK)
  have hn : (Fintype.card (Tuple (rows κ A)):ℝ) ≤ N^K :=
    hm.tuple_count.trans (pow_le_pow_right₀ h.npos hK)
  have he : U + (Fintype.card (κ × ι):ℝ) + B.card ≤ 1 + U + K + (R:ℝ)^2*(2*L) := by
    linarith only [hb,(Nat.cast_le.mpr hK : (Fintype.card (κ × ι):ℝ) ≤ K)]
  have hc : 1 ≤ 1 + U + K + (R:ℝ)^2*(2*L) := by
    linarith only [he,hU,Nat.cast_nonneg (Fintype.card (κ × ι)) (α:=ℝ),
      Nat.cast_nonneg B.card (α:=ℝ),hL,show (0:ℝ) ≤ (R:ℝ)^2*(2*L) by positivity,Nat.cast_nonneg K (α:=ℝ)]
  have hcost := (sum_cost B (rows κ A) hU hm.massLe).trans
    ((pow_le_pow_left₀ (by positivity) he _).trans (pow_le_pow_right₀ hc hK))
  apply mul_le_mul hs _ (sum_nonneg fun w _ =>
    (add_nonneg) zero_le_one (mul_nonneg (by positivity) (mul_nonneg hd (cost_nonneg ..))))
    (by positivity)
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,← mul_sum,← mul_sum,mul_assoc]
  exact add_le_add hn (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcost hd)
    (by positivity))

/-- Arbitrary repeated shifts. -/
theorem Data.moment_upper (h : Data A P U H N) {R K : ℕ} (hK : Fintype.card (κ × ι) ≤ K)
    (hL : 0 ≤ L) (z : κ → ℤ) (a : ℤ) (n : ℕ) :
    moment A z a n ≤ budget R K n U H N L 1 := by
  rw [moment_eq]
  refine le_trans ?_ (h.cost_sum hK hL zero_le_one ∅ (by simp; positivity))
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (h.matrix κ).combined_pos.le)
  apply sum_le_sum
  intro w _
  rw [one_mul]
  apply h.event_upper _ _ _ _ (cost_nonneg _ _)
  intro x hx
  rw [Equiv.apply_symm_apply]
  exact cost_bound _ _ fun p hp => ((h.matrix κ).mem w hp).1

/-- Distinct shifts. Exact reciprocal product as main term, with a power
saving in the smallest label size. This allows arbitrarily many slots. -/
theorem Data.moment_distinct (h : Data A P U H N) {R K : ℕ}
    (hR : Fintype.card κ ≤ R) (hK : Fintype.card (κ × ι) ≤ K) (hL : 0 ≤ L)
    (z : κ → ℤ) (hz : Function.Injective z) (hz' : ∀ i j, ((z i-z j).natAbs:ℝ) ≤ Real.exp L)
    (a : ℤ) (n : ℕ) :
    |moment A z a n - n| ≤ budget R K n U H N L P⁻¹ := by
  have hp := zero_le_one.trans h.ppos
  have hb := (bad_card hL hz').trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hR) 2) (by positivity))
  let V := combined (rows κ A)
  have hv : 0 < V := (h.matrix κ).combined_pos
  have hc (m : ℕ) :
      (m:ℝ) = V⁻¹ * ∑ w : Tuple (rows κ A), m * (modulus w:ℝ)⁻¹ := by
    rw [← mul_sum,sum_reciprocal,mul_left_comm,inv_mul_cancel₀ hv.ne',mul_one]
  have he : moment A z a n - n = V⁻¹ * ∑ w : Tuple (rows κ A),
      ((∑ t ∈ range n, event (row ((flatten κ A).symm w)) z (a+t)) -
      n * (modulus w:ℝ)⁻¹) := by
    rw [sum_sub_distrib,mul_sub,← hc n,moment_eq]
    rfl
  rw [he,abs_mul,abs_of_nonneg (inv_nonneg.mpr hv.le)]
  refine le_trans ?_ (h.cost_sum hK hL (inv_nonneg.mpr hp) (bad z) hb)
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hv.le)
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro w _
  simpa only [Equiv.apply_symm_apply] using!
    (h.event_distinct ((flatten κ A).symm w) z hz a n)

end Chowla.MarkedArithmetic
end
end

-- Chowla.MarkedArithmetic.Centered
noncomputable section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A : ι → Finset ℕ} {P U H N L : ℝ}

def centered (A : ι → Finset ℕ) (x : ℤ) := ρ A x - 1
def centeredSum (A : ι → Finset ℕ) (z : κ → ℤ) (a : ℤ) (n : ℕ) :=
  ∑ t ∈ range n, ∏ k, centered A (a+t+z k)

omit [Fintype κ] [DecidableEq κ] in
lemma prod_partial (A : ι → Finset ℕ) (z : κ → ℤ) (a : ℤ) (n : ℕ) (s : Finset κ) :
    ∑ t ∈ range n, ∏ i ∈ s, ρ A (a+t+z i) =
      moment A (fun i : ↥s => z i) a n := by
  apply sum_congr rfl
  intro t _
  rw [← prod_attach,attach_eq_univ]

lemma centered_expansion [Nonempty κ] (A : ι → Finset ℕ)
    (z : κ → ℤ) (a : ℤ) (n : ℕ) (c : ℝ) :
    centeredSum A z a n =
    ∑ s ∈ (univ : Finset κ).powerset,
      (-1:ℝ)^s.card * (moment A (fun i : ↥(univ \ s : Finset κ) => z i) a n - c) := by
  have hzero : ∑ s ∈ (univ : Finset κ).powerset, (-1:ℝ)^s.card = 0 := by
    have he := prod_sub (fun _ : κ => (1:ℝ)) (fun _ => 1) univ
    simpa using he.symm
  simp only [mul_sub,sum_sub_distrib,← sum_mul,hzero,zero_mul,sub_zero]
  unfold centeredSum centered
  simp only [prod_sub,prod_const_one,mul_one]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [← mul_sum,prod_partial]

lemma centered_estimate [Nonempty κ] (A : ι → Finset ℕ)
    (z : κ → ℤ) (a : ℤ) (n : ℕ) (c : ℝ) {B : ℝ}
    (h : ∀ s : Finset κ, |moment A (fun i : ↥s => z i) a n - c| ≤ B) :
    |centeredSum A z a n| ≤ 2^Fintype.card κ * B := by
  rw [centered_expansion A z a n c]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _s ∈ (univ : Finset κ).powerset, B := by
      apply sum_le_sum
      intro s _
      rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      exact h _
    _ = _ := by simp

variable [Nonempty κ]

theorem Data.centered_upper (h : Data A P U H N) {R K : ℕ}
    (hK : Fintype.card (κ × ι) ≤ K)
    (hL : 0 ≤ L) (z : κ → ℤ) (a : ℤ) (n : ℕ) :
    |centeredSum A z a n| ≤ 2^Fintype.card κ * budget R K n U H N L 1 := by
  apply centered_estimate A z a n 0
  intro s
  rw [sub_zero,abs_of_nonneg (moment_nonneg ..)]
  apply h.moment_upper _ hL
  rw [Fintype.card_prod] at hK ⊢
  exact (Nat.mul_le_mul_right _
    (show Fintype.card ↥s ≤ Fintype.card κ by simpa using card_le_univ s)).trans hK

theorem Data.centered_distinct (h : Data A P U H N) {R K : ℕ}
    (hR : Fintype.card κ ≤ R) (hK : Fintype.card (κ × ι) ≤ K)
    (hL : 0 ≤ L) (z : κ → ℤ) (hz : Function.Injective z)
    (hz' : ∀ i j, ((z i-z j).natAbs:ℝ) ≤ Real.exp L) (a : ℤ) (n : ℕ) :
    |centeredSum A z a n| ≤ 2^Fintype.card κ * budget R K n U H N L P⁻¹ := by
  apply centered_estimate A z a n n
  intro s
  have hs : Fintype.card ↥s ≤ Fintype.card κ := by simpa using card_le_univ s
  refine h.moment_distinct (hs.trans hR) ?_ hL _
    (hz.comp Subtype.val_injective) (fun i j => hz' i j) a n
  rw [Fintype.card_prod] at hK ⊢
  exact (Nat.mul_le_mul_right _ hs).trans hK

omit [Fintype κ] [DecidableEq κ] in
lemma centered_abs_pow (A : ι → Finset ℕ) (z : ℤ) (k : ℕ) :
    |centered A z|^k ≤ (ρ A z)^k + 1 := by
  have h0 := ρ_nonneg A z
  unfold centered
  by_cases h : 1 ≤ ρ A z
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_self _ zero_le_one) _).trans
      (le_add_of_nonneg_right zero_le_one)
  · rw [abs_of_nonpos (sub_nonpos.mpr (not_le.mp h).le)]
    have he := pow_le_pow_left₀ (neg_nonneg.mpr (sub_nonpos.mpr (not_le.mp h).le))
      (show -(ρ A z-1) ≤ 1 by linarith only [h0]) k
    rw [one_pow] at he
    exact he.trans (le_add_of_nonneg_left (by positivity))

omit [Fintype κ] [DecidableEq κ] in
theorem Data.centered_pow (h : Data A P U H N)
    (k n : ℕ) (a : ℤ) :
    (∑ t ∈ range n, |centered A (a+t)|^k) ≤
      budget k (k*Fintype.card ι) n U H N 0 1 + n := by
  apply (sum_le_sum (s:=range n) (fun t _ => centered_abs_pow A (a+t) k)).trans
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one]
  refine add_le_add ?_ le_rfl
  have he := h.moment_upper (R:=k) (K:=k*Fintype.card ι)
    (κ:=Fin k) (by simp) (by exact le_refl (0:ℝ)) (fun _ => 0) a n
  simpa only [moment,add_zero,prod_const,card_univ,Fintype.card_fin] using! he

end Chowla.MarkedArithmetic
end
end

-- Chowla.MarkedArithmetic.Envelope
noncomputable section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open Real

/-- An envelope for the arithmetic parameters, so that the whole conclusion
can be used via log-size comparisons with the test parameter p. -/
def perSlot (T i : ℕ) (U H L : ℝ) :=
  H * (1 + U + (↑(T*i:ℕ):ℝ) + (T:ℝ)^2*(2*L))

structure Envelope (T i n : ℕ) (P U H N L p : ℝ) : Prop where
  PP : 1 ≤ P
  UU : 0 ≤ U
  HH : 1 ≤ H
  NN : 1 ≤ N
  LL : 0 ≤ L
  interval : P*(H*N)^(T*i) ≤ n
  small : (perSlot T i U H L)^i ≤ exp (p/128)
  big : 64 ≤ p

variable {T i n : ℕ} {P U H N L p : ℝ}

lemma Envelope.nonneg (e : Envelope T i n P U H N L p) :
    1 ≤ perSlot T i U H L := by
  have h₁ : 0 ≤ (T:ℝ)^2*(2*L) := by have := e.LL; positivity
  exact one_le_mul_of_one_le_of_one_le e.HH
    (by linarith only [h₁,e.UU,Nat.cast_nonneg (T*i) (α:=ℝ)])

lemma Envelope.raw (e : Envelope T i n P U H N L p) {R : ℕ} (hR : R ≤ T)
    {l d : ℝ} (hl : 0 ≤ l) (hlL : l ≤ L) (hd : P⁻¹ ≤ d) :
    budget R (R*i) n U H N l d ≤ 2*n*d*exp ((p/128)*R) := by
  have hH := zero_le_one.trans e.HH
  have hN := zero_le_one.trans e.NN
  have hP : 0 < P := zero_lt_one.trans_le e.PP
  have hU := e.UU
  have hd0 := (inv_nonneg.mpr hP.le).trans hd
  have h₁ : H^(R*i) * N^(R*i) ≤ n*d := by
    rw [← mul_pow]
    have he := pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le e.HH e.NN)
      (Nat.mul_le_mul_right i hR)
    have hx := (le_inv_mul_iff₀ hP).mpr e.interval
    exact he.trans (hx.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hd (by positivity)))
  have h₂ : H^(R*i)*(1+U+(↑(R*i:ℕ):ℝ)+(R:ℝ)^2*(2*l))^(R*i) ≤ exp ((p/128)*R) := by
    rw [← mul_pow,mul_comm (p/128),exp_nat_mul]
    have he : H*(1+U+(↑(R*i:ℕ):ℝ)+(R:ℝ)^2*(2*l)) ≤ perSlot T i U H L := by
      unfold perSlot
      have hr : (R:ℝ) ≤ T := Nat.cast_le.mpr hR
      have hri : (↑(R*i:ℕ):ℝ) ≤ (↑(T*i:ℕ):ℝ) := Nat.cast_le.mpr (Nat.mul_le_mul_right i hR)
      apply mul_le_mul_of_nonneg_left _ hH
      exact add_le_add (add_le_add le_rfl hri)
        (mul_le_mul (pow_le_pow_left₀ (by positivity) hr _) (by linarith only [hlL])
          (by positivity) (by positivity))
    apply (pow_le_pow_left₀ (by positivity) he (R*i)).trans
    rw [Nat.mul_comm,pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans e.nonneg) _) e.small _
  have h₃ : 1 ≤ exp ((p/128)*R) := one_le_exp_iff.mpr (by
    have hp : 0 ≤ p := by linarith only [e.big]
    positivity)
  have h₄ := h₁.trans (le_mul_of_one_le_right (show (0:ℝ) ≤ n*d by positivity) h₃)
  unfold budget
  linarith only [h₄,mul_le_mul_of_nonneg_left h₂ (show (0:ℝ) ≤ n*d by positivity)]

lemma Envelope.input (e : Envelope T i n P U H N L p) {R : ℕ}
    (hR : R ≤ T) (hr : 2 ≤ R) :
    budget R (R*i) n U H N 0 1 + n ≤ n*exp (p*R/32) := by
  have h := e.raw hR (le_refl 0) e.LL (inv_le_one_of_one_le₀ e.PP)
  have hp : 0 ≤ p := by linarith only [e.big]
  have hr' : (2:ℝ) ≤ R := by exact_mod_cast hr
  have he : 3 ≤ exp (p*R/32-(p/128)*R) := by
    linarith only [add_one_le_exp (p*R/32-(p/128)*R),mul_le_mul e.big hr'
      (show (0:ℝ) ≤ 2 by norm_num) hp]
  have he' : 3*exp ((p/128)*R) ≤ exp (p*R/32) := by
    rw [exp_sub] at he
    exact (le_div_iff₀ (exp_pos _)).mp he
  have h1 : 1 ≤ exp ((p/128)*R) := one_le_exp_iff.mpr (by positivity)
  linarith only [h,mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)]

lemma Envelope.second (e : Envelope T i n P U H N L p) (hT : 2 ≤ T) :
    budget 2 (2*i) n U H N 0 1 + n ≤ n*exp (p/16) := by
  have h := e.input hT le_rfl
  rw [Nat.cast_ofNat,show p*2/32=p/16 by ring] at h
  exact h

lemma Envelope.high (e : Envelope T i n P U H N L p)
    {R k : ℕ} (hR : R+k ≤ T) (hr : 2 ≤ R) (hk : R ≤ k) :
    budget (R+k) ((R+k)*i) n U H N 0 1 + n ≤ n*exp (p*k/8) := by
  have hp : 0 ≤ p := by linarith only [e.big]
  apply (e.input hR (by omega)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (show (↑(R+k:ℕ):ℝ) ≤ 4*k by
    exact_mod_cast (show R+k ≤ 4*k by omega)) hp]

private lemma exp_step {R : ℕ} (hr : 1 ≤ R) (hp : 64 ≤ p) {q : ℝ} (hpq : p ≤ q) :
    2^R * 2 * (1+(R:ℝ)^2) * exp (p/128 * R) ≤ exp ((R:ℝ)*q) := by
  have hr' : 1 ≤ (R:ℝ) := by exact_mod_cast hr
  have h1 : (2:ℝ)^R ≤ exp R := by
    have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (show 2 ≤ exp 1 by linarith only [add_one_le_exp 1]) R
    rw [← exp_nat_mul,mul_one] at he
    exact he
  have h2 : 2 ≤ exp R := by linarith only [hr',add_one_le_exp R]
  have h3 : 1+(R:ℝ)^2 ≤ exp R * exp R := by
    have he := add_one_le_exp R
    linarith only [hr',mul_le_mul he he (by positivity) (exp_pos _).le]
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul h1 h2 (by norm_num) (exp_pos _).le)
      h3 (by positivity) (by positivity)) (exp_pos (p/128*R)).le).trans
  rw [← exp_add,← exp_add,← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg R),
    mul_le_mul_of_nonneg_left hpq (Nat.cast_nonneg R)]

lemma Envelope.cube (e : Envelope T i n P U H N L p) {R D : ℕ}
    (hR : R ≤ T) (hr : 1 ≤ R) {q : ℝ} (hpq : p ≤ q)
    (hP : exp (5*R*q) ≤ P) (hD : P ≤ D) :
    2^R * budget R (R*i) n U H N L P⁻¹ +
      ((R:ℝ) * (R*(D:ℝ)⁻¹)) * (2^R * budget R (R*i) n U H N L 1)
      ≤ n * exp (-4*R*q) := by
  have hl : 0 < P := zero_lt_one.trans_le e.PP
  have h₁ := e.raw hR e.LL le_rfl (le_refl P⁻¹)
  have h₂ := e.raw hR e.LL le_rfl (inv_le_one_of_one_le₀ e.PP)
  have h3 : (D:ℝ)⁻¹ ≤ P⁻¹ := inv_anti₀ hl hD
  have h4 := exp_step hr e.big hpq
  calc
    _ ≤ 2^R * (2*n*P⁻¹*exp ((p/128)*R)) +
        ((R:ℝ) * (R*(D:ℝ)⁻¹)) * (2^R * (2*n*1*exp ((p/128)*R))) :=
      (add_le_add) (mul_le_mul_of_nonneg_left h₁ (by positivity))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ (by positivity)) (by positivity))
    _ ≤ 2^R * (2*n*P⁻¹*exp ((p/128)*R)) +
        ((R:ℝ) * (R*P⁻¹)) * (2^R * (2*n*1*exp ((p/128)*R))) :=
      (add_le_add) le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity)) (by positivity))
        (by positivity))
    _ = n * ((2^R * 2 * (1+(R:ℝ)^2) * exp (p/128 * R)) * P⁻¹) := by ring
    _ ≤ n * (exp ((R:ℝ)*q)*(exp (5*R*q))⁻¹) := mul_le_mul_of_nonneg_left
      (mul_le_mul h4 (inv_anti₀ (exp_pos _) hP) (by positivity) (by positivity)) (by positivity)
    _ = _ := by rw [← exp_neg,← exp_add,show (R:ℝ)*q + -(5*R*q) = -4*R*q by ring]

end Chowla.MarkedArithmetic
end
end
