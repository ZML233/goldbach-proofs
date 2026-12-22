import Mathlib
noncomputable section
namespace ConflictMeasure
open Finset Nat

private def row (m : ℕ) (a : ℕ → ℝ) (r : ℕ) := ∑ d ∈ m.divisors, if d ∣ r then a d else 0
private def av (m : ℕ) (a : ℕ → ℝ) := ∑ d ∈ m.divisors, a d / d.totient
private def hit (m : ℕ) (a : ℕ → ℝ) (q : ℕ) := ∑ d ∈ m.divisors, a d / (Nat.lcm d q).totient
private def ok (m : ℕ) (a : ℕ → ℝ) := ∀ r ∈ m.divisors, 0 ≤ row m a r
private def up (p : ℕ) (a : ℕ → ℝ) := fun d => a d + a (p*d)
private def t (p : ℕ) : ℝ := 1 / p.totient
private def nm (m : ℕ) := ∏ p ∈ m.primeFactors, (1 - 1/((p:ℝ)-1)^2)
private def mix (m : ℕ) (a b : ℕ → ℝ) := ∑ d ∈ m.divisors, ∑ e ∈ m.divisors,
    if d.Coprime e then a d * b e / ((d:ℝ)*e) else 0

variable {p m : ℕ}
private lemma spl (hp : p.Prime) (hc : p.Coprime m) (f : ℕ → ℝ) :
    ∑ d ∈ (p*m).divisors, f d =
      (∑ d ∈ m.divisors, f d) + ∑ d ∈ m.divisors, f (p*d) := by
  rw [hc.divisors_mul,sum_map]
  change (∑ d ∈ (p.divisors ×ˢ m.divisors).attach, (fun z : ℕ × ℕ => f (z.1*z.2)) d.val) = _
  rw [sum_attach _ (fun z : ℕ × ℕ => f (z.1*z.2)),sum_product,hp.divisors]
  simp [hp.ne_one,hp.ne_one.symm]

private lemma split_ok (hp : p.Prime) (hc : p.Coprime m) (a : ℕ → ℝ)
    (ha : ok (p*m) a) : ok m a ∧ ok m (up p a) := by
  constructor <;> intro r hr
  · obtain ⟨h1,h2⟩ := mem_divisors.mp hr
    have h := ha r (mem_divisors.mpr ⟨dvd_mul_of_dvd_right h1 _,mul_ne_zero hp.ne_zero h2⟩)
    have hpr := hp.coprime_iff_not_dvd.mp (hc.of_dvd_right h1)
    unfold row at h
    rw [spl hp hc] at h
    simpa [row,show ∀ d, ¬ p*d ∣ r from fun d hd => hpr (dvd_trans (dvd_mul_right _ _) hd)] using h
  · obtain ⟨h1,h2⟩ := mem_divisors.mp hr
    have h := ha (p*r) (mem_divisors.mpr ⟨mul_dvd_mul_left p h1,mul_ne_zero hp.ne_zero h2⟩)
    unfold row at h ⊢
    rw [spl hp hc,← sum_add_distrib] at h
    convert h using 1
    refine sum_congr rfl fun d hd => ?_
    have hc' := (hc.of_dvd_right (mem_divisors.mp hd).1).symm
    simp only [Nat.mul_dvd_mul_iff_left hp.pos,
      show d ∣ p*r ↔ d ∣ r from ⟨hc'.dvd_of_dvd_mul_left,fun h => dvd_mul_of_dvd_right h _⟩]
    split_ifs <;> simp [up]

variable {p m : ℕ}
private lemma slid (hp : p.Prime) (hc : p.Coprime m) (a : ℕ → ℝ) (w : ℕ → ℕ)
    (hw : ∀ d ∈ m.divisors, w (p*d) = p.totient*w d) :
    (∑ d ∈ (p*m).divisors, a d / (w d : ℝ)) =
      (1-t p) * (∑ d ∈ m.divisors, a d / (w d : ℝ)) +
      t p * (∑ d ∈ m.divisors, up p a d / (w d : ℝ)) := by
  rw [spl hp hc,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  rw [hw d hd,cast_mul]
  unfold t up
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

private lemma sav (hp : p.Prime) (hc : p.Coprime m) (a : ℕ → ℝ) :
    av (p*m) a = (1-t p)*av m a + t p*av m (up p a) :=
  slid hp hc a Nat.totient fun d hd => Nat.totient_mul (hc.of_dvd_right (mem_divisors.mp hd).1)

private lemma old_hit (hp : p.Prime) (hc : p.Coprime m) (a : ℕ → ℝ) {q : ℕ}
    (hq : q ∈ m.primeFactors) :
    hit (p*m) a q = (1-t p)*hit m a q + t p*hit m (up p a) q := by
  apply slid hp hc a (fun d => (Nat.lcm d q).totient)
  intro d hd
  have hl : Nat.lcm (p*d) q = p*Nat.lcm d q := by
    apply Nat.dvd_antisymm
    · exact Nat.lcm_dvd (Nat.mul_dvd_mul_left p (Nat.dvd_lcm_left _ _))
        (dvd_mul_of_dvd_right (Nat.dvd_lcm_right _ _) _)
    · exact (hc.of_dvd_right (Nat.lcm_dvd (mem_divisors.mp hd).1 (mem_primeFactors.mp hq).2.1)).mul_dvd_of_dvd_of_dvd
        (dvd_trans (dvd_mul_right p d) (Nat.dvd_lcm_left _ _))
        (Nat.lcm_dvd (dvd_trans (dvd_mul_left d p) (Nat.dvd_lcm_left _ _)) (Nat.dvd_lcm_right _ _))
  rw [hl, Nat.totient_mul (hc.of_dvd_right
    (Nat.lcm_dvd (mem_divisors.mp hd).1 (mem_primeFactors.mp hq).2.1))]

private lemma new_hit (hp : p.Prime) (hc : p.Coprime m) (a : ℕ → ℝ) :
    hit (p*m) a p = t p * av m (up p a) := by
  unfold hit av
  rw [spl hp hc,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun d hd => ?_
  have h := hc.of_dvd_right (mem_divisors.mp hd).1
  rw [Nat.lcm_comm d p,h.lcm_eq_mul,Nat.lcm_eq_left (dvd_mul_right _ _),Nat.totient_mul h,cast_mul]
  simp only [t,up,div_eq_mul_inv,mul_inv_rev]
  ring

variable {p m : ℕ}
private lemma factor (hp : p.Prime) (hm : 0 < m) (hc : p.Coprime m) :
    (p*m).primeFactors = insert p m.primeFactors ∧ p ∉ m.primeFactors := by
  rw [primeFactors_mul hp.ne_zero hm.ne',hp.primeFactors,singleton_union]
  exact ⟨rfl,fun h => hp.coprime_iff_not_dvd.mp hc (mem_primeFactors.mp h).2.1⟩

private lemma mix_simp (hp : p.Prime) (hc : p.Coprime m) (a b : ℕ → ℝ) :
    mix (p*m) a b = (1-2/(p:ℝ))*mix m a b +
      (1/(p:ℝ))*mix m (up p a) b + (1/(p:ℝ))*mix m a (up p b) := by
  unfold mix
  rw [spl hp hc]
  simp only [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  rw [spl hp hc]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun e he => ?_
  have hd' := (hc.of_dvd_right (mem_divisors.mp hd).1).symm
  have he' := hc.of_dvd_right (mem_divisors.mp he).1
  simp only [coprime_mul_iff_left,coprime_mul_iff_right,coprime_self,hp.ne_one,hd',he',
    true_and,false_and,ite_false,cast_mul,up,div_eq_mul_inv,mul_inv_rev]
  split_ifs <;> first | tauto | ring

private def weighted (m : ℕ) (a b : ℕ → ℝ) := nm m * mix m a b

private lemma rec_wt (hp : p.Prime) (hm : 0 < m) (hc : p.Coprime m) (a b : ℕ → ℝ) :
    weighted (p*m) a b =
      (1-t p)^2 * weighted m a b +
      (t p*(1-t p)) * weighted m (up p a) b +
      (t p*(1-t p)) * weighted m a (up p b) := by
  have hp' : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have ht : t p = 1 / ((p:ℝ)-1) := by
    rw [t,totient_prime hp,cast_sub hp.one_lt.le,cast_one]
  obtain ⟨h1,h2⟩ := factor hp hm hc
  have h3 : (1-1/((p:ℝ)-1)^2)*(1-2/(p:ℝ)) = (1-t p)^2 := by
    rw [ht]; field_simp; ring
  have h4 : (1-1/((p:ℝ)-1)^2)*(1/(p:ℝ)) = t p*(1-t p) := by
    rw [ht]; field_simp; ring
  unfold weighted nm
  rw [h1,prod_insert h2,mix_simp hp hc,← h3,← h4]
  ring

private def loss (m : ℕ) (a b : ℕ → ℝ) := av m a * av m b - weighted m a b
private def cost (m : ℕ) (a b : ℕ → ℝ) := ∑ q ∈ m.primeFactors, hit m a q * hit m b q

variable {p m : ℕ}
private lemma rec_cost (hp : p.Prime) (hm : 0 < m) (hc : p.Coprime m) (a b : ℕ → ℝ) :
    cost (p*m) a b = (t p)^2*(av m (up p a)*av m (up p b)) +
      (1-t p)^2 * cost m a b + (t p*(1-t p)) * cost m (up p a) b +
      (t p*(1-t p)) * cost m a (up p b) + (t p)^2 * cost m (up p a) (up p b) := by
  unfold cost
  obtain ⟨h1,h2⟩ := factor hp hm hc
  rw [h1,sum_insert h2,new_hit hp hc,new_hit hp hc]
  simp only [add_assoc,mul_sum,← sum_add_distrib]
  congr 1
  · ring
  · refine sum_congr rfl fun q hq => ?_
    rw [old_hit hp hc a hq,old_hit hp hc b hq]
    ring

private lemma rec_loss (hp : p.Prime) (hm : 0 < m) (hc : p.Coprime m) (a b : ℕ → ℝ) :
    loss (p*m) a b = (t p)^2*(av m (up p a)*av m (up p b)) +
      (1-t p)^2 * loss m a b + (t p*(1-t p)) * loss m (up p a) b +
      (t p*(1-t p)) * loss m a (up p b) := by
  unfold loss
  rw [rec_wt hp hm hc,sav hp hc,sav hp hc]
  ring

private theorem bound (M : ℕ) (h : 0 < M) (ho : Odd M) (hs : Squarefree M) :
    ∀ a b : ℕ → ℝ, ok M a → ok M b →
    0 ≤ av M a ∧ 0 ≤ mix M a b ∧ 0 ≤ loss M a b ∧ loss M a b ≤ cost M a b := by
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    by_cases hM : M = 1
    · subst M
      intro a b ha hb
      have ha' : 0 ≤ a 1 := by simpa [row] using ha 1 (by simp)
      have hb' : 0 ≤ b 1 := by simpa [row] using hb 1 (by simp)
      simp [av,mix,loss,weighted,nm,cost,ha',mul_nonneg ha' hb']
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hM
    obtain ⟨m,rfl⟩ := hd
    have hm : 0 < m := Nat.pos_of_ne_zero fun he => by simp [he] at h
    have hpm : m < p*m := by nlinarith [hp.one_lt]
    obtain ⟨hc,_,hs'⟩ := Nat.squarefree_mul_iff.mp hs
    obtain ⟨hop,hom⟩ := Nat.odd_mul.mp ho
    have h2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
    have h3 : 0 ≤ 1-2/(p:ℝ) := sub_nonneg.mpr ((div_le_one (by linarith)).mpr h2)
    have h4 : 0 ≤ t p := by unfold t; positivity
    have h5 : 0 ≤ 1-t p := by
      have ht : 1 ≤ (p.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hp.pos
      exact sub_nonneg.mpr ((div_le_one (by linarith : 0 < (p.totient:ℝ))).mpr ht)
    intro a b ha hb
    obtain ⟨ha0,ha1⟩ := split_ok hp hc a ha
    obtain ⟨hb0,hb1⟩ := split_ok hp hc b hb
    have IH := ih m hpm hm hom hs'
    obtain ⟨a0,m00,l00,c00⟩ := IH _ _ ha0 hb0
    obtain ⟨a1,m10,l10,c10⟩ := IH _ _ ha1 hb0
    obtain ⟨_,m01,l01,c01⟩ := IH _ _ ha0 hb1
    obtain ⟨_,_,l11,c11⟩ := IH _ _ ha1 hb1
    have b1 := (IH _ _ hb1 ha1).1
    rw [sav hp hc,mix_simp hp hc,rec_loss hp hm hc,rec_cost hp hm hc]
    refine ⟨?_,?_,?_,?_⟩
    · positivity
    · positivity
    · positivity
    · have ht := mul_nonneg h4 h5
      exact le_trans (add_le_add (add_le_add (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left c00 (sq_nonneg _))) (mul_le_mul_of_nonneg_left c10 ht))
        (mul_le_mul_of_nonneg_left c01 ht))
        (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (l11.trans c11)))

end ConflictMeasure

theorem Conjectures.Goldbach.RoughSignedDivisorConflictLoss : (by
  classical
  exact
    ∀ M : ℕ, 0 < M → Odd M → Squarefree M →
    let D := M.divisors
    let nrm := ∏ p ∈ M.primeFactors, (1 - 1/((p:ℝ)-1)^2)
    let row := fun (a : ℕ → ℝ) (r : ℕ) => ∑ d ∈ D, if d ∣ r then a d else 0
    let avg := fun a : ℕ → ℝ => ∑ d ∈ D, a d / (d.totient:ℝ)
    let hit := fun (a : ℕ → ℝ) (p : ℕ) =>
      ∑ d ∈ D, a d / ((Nat.lcm d p).totient:ℝ)
    ∀ a b : ℕ → ℝ, (∀ r ∈ D, 0 ≤ row a r) → (∀ r ∈ D, 0 ≤ row b r) →
    let mix := ∑ d ∈ D, ∑ e ∈ D,
      if d.Coprime e then (a d * b e) / ((d:ℝ) * e) else 0
    let loss := avg a * avg b - nrm * mix
    0 ≤ mix ∧ 0 ≤ loss ∧ loss ≤ ∑ p ∈ M.primeFactors, hit a p * hit b p) := by
  intro M h ho hs D nrm row avg hit a b ha hb
  exact (ConflictMeasure.bound M h ho hs a b ha hb).2
