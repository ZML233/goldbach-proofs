import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.Selberg

section
/- SPDX-License-Identifier: Apache-2.0
   The divisor estimates below use the monic content and degree-box
   counting results from Selberg.Fibers and the Goldbach proof library.
   The vector bound uses division by a shortest solution. -/

open scoped BigOperators Classical Polynomial
open Polynomial Finset OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open FruitG1Affine.Selberg

noncomputable section
namespace FruitG1Affine.RatioBlocks

variable {F : Type*} [Field F] [Fintype F] {P : F[X]}

/-- Polynomial representatives of the additive box. -/
def low (F : Type*) [Field F] [Fintype F] (h : ℕ) : Finset F[X] :=
  (univ : Finset (V F h)).image Subtype.val

lemma mem_low {h : ℕ} {f : F[X]} : f ∈ low F h ↔ f ∈ V F h := by
  constructor
  · intro hf
    obtain ⟨v, _, rfl⟩ := mem_image.mp hf
    exact v.property
  · exact fun hf => mem_image.mpr ⟨⟨f, hf⟩, mem_univ _, rfl⟩

lemma card_low (F : Type*) [Field F] [Fintype F] (h : ℕ) :
    (low F h).card = Fintype.card F ^ h := by
  rw [low, card_image_of_injective _ Subtype.val_injective, card_univ, card_V]

lemma low_degree {h : ℕ} {f : F[X]} (hf : f ≠ 0) :
    f ∈ low F h ↔ f.natDegree < h := by
  rw [mem_low, mem_degreeLT, degree_eq_natDegree hf, Nat.cast_lt]

lemma low_mono {h k : ℕ} (h₁ : h ≤ k) : low F h ⊆ low F k := by
  intro f hf
  rw [mem_low, mem_degreeLT] at hf ⊢
  exact hf.trans_le (Nat.cast_le.mpr h₁)

lemma zero_low (F : Type*) [Field F] [Fintype F] (h : ℕ) : (0 : F[X]) ∈ low F h :=
  mem_low.mpr (V F h).zero_mem

lemma low_sub {h : ℕ} {a b : F[X]} (ha : a ∈ low F h) (hb : b ∈ low F h) :
    a - b ∈ low F h :=
  mem_low.mpr ((V F h).sub_mem (mem_low.mp ha) (mem_low.mp hb))

lemma low_dvd_zero (_hp : P.Monic) {f : F[X]} (hf : f ∈ low F P.natDegree)
    (hd : P ∣ f) : f = 0 := by
  by_contra hn
  exact (not_lt.mpr (natDegree_le_of_dvd hd hn)) ((low_degree hn).mp hf)

def units (P : F[X]) : Finset (V F P.natDegree) :=
  univ.filter fun x => IsCoprime x.val P

lemma units_card (P : F[X]) : (units P).card ≤ Fintype.card F ^ P.natDegree :=
  (card_le_univ _).trans_eq (card_V F _)

lemma card_linear_le (hp : P.Monic) (a b : F[X]) :
    ((units P).filter fun x => P ∣ x.val*a-b).card ≤
      Fintype.card F ^ (content P a).natDegree := by
  let S := (units P).filter fun x => P ∣ x.val*a-b
  change S.card ≤ _
  rcases S.eq_empty_or_nonempty with he | ⟨x₀,h₀⟩
  · rw [he, card_empty]
    exact Nat.zero_le _
  obtain ⟨hD, _, u,v,hbez⟩ := content_spec hp a
  have hd := ((mem_monicDivisors_iff hp.ne_zero).mp hD).1
  obtain ⟨hr, he, _⟩ := div_monic_of_mem_monicDivisors hp hD
  have hdeg := congrArg natDegree he
  rw [hd.natDegree_mul hr] at hdeg
  refine le_trans ?_ ((card_V_dvd_sub_le hr.ne_zero x₀.val P.natDegree).trans
    (Nat.pow_le_pow_right Fintype.card_pos (by omega)))
  refine card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, ?_⟩
  apply (mul_dvd_mul_iff_left hd.ne_zero).mp
  rw [he]
  have hmul : P ∣ a * (x.val - x₀.val) := by
    have ht := dvd_sub (mem_filter.mp hx).2 (mem_filter.mp h₀).2
    rwa [sub_sub_sub_cancel_right, ← sub_mul, mul_comm] at ht
  rw [hbez, add_mul, mul_assoc, mul_assoc]
  exact dvd_add (dvd_mul_of_dvd_right hmul u)
    (dvd_mul_of_dvd_right (dvd_mul_right P (x.val - x₀.val)) v)

lemma card_low_dvd {D : F[X]} (hd : D ≠ 0) (h : ℕ) :
    ((low F h).filter fun a => D ∣ a).card ≤ Fintype.card F ^ (h-D.natDegree) := by
  have hsub : (low F h).filter (fun a => D ∣ a) ⊆
      ((univ : Finset (V F h)).filter (fun a => D ∣ a.val - 0)).image Subtype.val := by
    intro a ha
    obtain ⟨hm,hdv⟩ := mem_filter.mp ha
    exact mem_image.mpr ⟨⟨a,mem_low.mp hm⟩, mem_filter.mpr ⟨mem_univ _, by simpa using hdv⟩, rfl⟩
  exact (card_le_card hsub).trans (card_image_le.trans (card_V_dvd_sub_le hd 0 h))

theorem content_mass (hp : P.Monic) (h : ℕ) :
    (∑ a ∈ (low F h).erase 0, Fintype.card F ^ (content P a).natDegree) ≤
      (monicDivisors P).card * Fintype.card F ^ h := by
  let q := Fintype.card F
  let S := (low F h).erase 0
  calc
    _ ≤ ∑ a ∈ S, ∑ D ∈ monicDivisors P, if D ∣ a then q ^ D.natDegree else 0 := by
      refine sum_le_sum fun a _ => ?_
      obtain ⟨hc,hd,_⟩ := content_spec hp a
      refine le_trans ?_ (single_le_sum (f := fun D : F[X] => if D ∣ a then q ^ D.natDegree else 0)
        (fun _ _ => Nat.zero_le _) hc)
      rw [ite_eq_left hd]
    _ ≤ ∑ _D ∈ monicDivisors P, q ^ h := by
      rw [sum_comm]
      refine sum_le_sum fun D hD => ?_
      have hd := ((mem_monicDivisors_iff hp.ne_zero).mp hD).1
      rw [← sum_filter, sum_const, smul_eq_mul]
      rcases (S.filter (fun a => D ∣ a)).eq_empty_or_nonempty with he | ⟨a,ha⟩
      · rw [he, card_empty, zero_mul]
        exact Nat.zero_le _
      obtain ⟨has, hdv⟩ := mem_filter.mp ha
      obtain ⟨han, hal⟩ := mem_erase.mp has
      have hdh := (natDegree_le_of_dvd hdv han).trans ((low_degree han).mp hal).le
      have hcard : (S.filter (fun a => D ∣ a)).card ≤ q ^ (h-D.natDegree) :=
        (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans (card_low_dvd hd.ne_zero h)
      exact (Nat.mul_le_mul_right _ hcard).trans_eq (by rw [← pow_add, Nat.sub_add_cancel hdh])
    _ = _ := by rw [sum_const, smul_eq_mul]

/-- Nonzero vectors in the kernel of the ratio congruence. -/
def vectors (P x : F[X]) (h k : ℕ) : Finset (F[X] × F[X]) :=
  (low F h ×ˢ low F k).filter fun z => z ≠ (0,0) ∧ P ∣ x*z.1-z.2

variable {h k : ℕ} {x : F[X]} {z w : F[X] × F[X]}

lemma mem_vectors :
    z ∈ vectors P x h k ↔ z.1 ∈ low F h ∧ z.2 ∈ low F k ∧
      z ≠ (0,0) ∧ P ∣ x*z.1-z.2 := by
  rw [vectors, mem_filter, mem_product, and_assoc]

lemma vector_ne (hp : P.Monic) (hx : IsCoprime x P) (hk : h+k ≤ P.natDegree)
    (hz : z ∈ vectors P x h k) : z.1 ≠ 0 ∧ z.2 ≠ 0 := by
  obtain ⟨ha,hb,hn,hd⟩ := mem_vectors.mp hz
  constructor
  · intro h0
    rw [h0, mul_zero, zero_sub, dvd_neg] at hd
    exact hn (Prod.ext h0 (low_dvd_zero hp (low_mono (by omega) hb) hd))
  · intro h0
    rw [h0, sub_zero] at hd
    exact hn (Prod.ext (low_dvd_zero hp (low_mono (by omega) ha)
      (hx.symm.dvd_of_dvd_mul_left hd)) h0)

lemma low_mul {a b : F[X]} (ha : a ∈ low F h) (hb : b ∈ low F k) :
    a*b ∈ low F (h+k) := by
  by_cases h0 : a*b = 0
  · rw [h0]
    exact zero_low _ _
  obtain ⟨han,hbn⟩ := not_or.mp (mt mul_eq_zero.mpr h0)
  rw [low_degree h0, natDegree_mul han hbn]
  exact Nat.add_lt_add ((low_degree han).mp ha) ((low_degree hbn).mp hb)

lemma determinant (hp : P.Monic) (hk : h+k ≤ P.natDegree)
    (hz : z ∈ vectors P x h k) (hw : w ∈ vectors P x h k) :
    z.1 * w.2 = w.1 * z.2 := by
  obtain ⟨ha,hb,_,hd⟩ := mem_vectors.mp hz
  obtain ⟨hc,he,_,hf⟩ := mem_vectors.mp hw
  refine sub_eq_zero.mp (low_dvd_zero hp
    (low_mono hk (low_sub (low_mul ha he) (low_mul hc hb))) ?_)
  obtain ⟨u,hu⟩ := hd
  obtain ⟨v,hv⟩ := hf
  exact ⟨w.1*u-z.1*v, by linear_combination w.1 * hu - z.1 * hv⟩

/-- A vector with minimal first degree generates every vector in the box. -/
theorem shortest_divides (hp : P.Monic) (hx : IsCoprime x P) (hk : h+k ≤ P.natDegree)
    (hz : z ∈ vectors P x h k)
    (hmin : ∀ w ∈ vectors P x h k, z.1.natDegree ≤ w.1.natDegree)
    (hw : w ∈ vectors P x h k) :
    w.1 = z.1 * (w.1 / z.1) ∧ w.2 = z.2 * (w.1 / z.1) := by
  obtain ⟨ha,hb⟩ := vector_ne hp hx hk hz
  have hdet := determinant hp hk hz hw
  let t := w.1 / z.1
  let a := w.1 - z.1*t
  let b := w.2 - z.2*t
  have hcross : a*z.2 = z.1*b := by
    unfold a b
    linear_combination -hdet
  have haz : a = 0 := by
    by_contra han
    have hal : a.natDegree < z.1.natDegree := by
      have hmod : a = w.1 % z.1 := by
        exact sub_eq_iff_eq_add'.mpr (EuclideanDomain.div_add_mod w.1 z.1).symm
      have hlt : a.degree < z.1.degree := hmod.symm ▸ degree_mod_lt w.1 ha
      rwa [degree_eq_natDegree han, degree_eq_natDegree ha, Nat.cast_lt] at hlt
    have hbn : b ≠ 0 := fun he => mul_ne_zero han hb (by rw [hcross,he,mul_zero])
    have hbl : b.natDegree < z.2.natDegree := by
      have hdeg := congrArg natDegree hcross
      rw [natDegree_mul han hb, natDegree_mul ha hbn] at hdeg
      omega
    obtain ⟨h₁,h₂,_,u,hu⟩ := mem_vectors.mp hz
    obtain ⟨_,_,_,v,hv⟩ := mem_vectors.mp hw
    have hr : (a,b) ∈ vectors P x h k := by
      refine mem_vectors.mpr ⟨(low_degree han).mpr (hal.trans ((low_degree ha).mp h₁)),
        (low_degree hbn).mpr (hbl.trans ((low_degree hb).mp h₂)),
        fun he => han (congrArg Prod.fst he), v-t*u, ?_⟩
      change x*a-b = _
      unfold a b
      linear_combination hv - t * hu
    exact (not_lt.mpr (hmin _ hr)) hal
  have hbz : b = 0 := (mul_eq_zero.mp (hcross.symm.trans (by rw [haz, zero_mul]))).resolve_left ha
  exact ⟨sub_eq_zero.mp haz, sub_eq_zero.mp hbz⟩

theorem vector_scale (hp : P.Monic) (hx : IsCoprime x P) (hk : h+k ≤ P.natDegree)
    (hne : (vectors P x h k).Nonempty) :
    ∃ i ∈ range (min h k), ∃ a ∈ (low F (h-i)).erase 0, ∃ b ∈ low F (k-i),
      P ∣ x*a-b ∧ (vectors P x h k).card ≤ Fintype.card F ^ (i+1) := by
  obtain ⟨z,hz,hmin⟩ := exists_min_image (vectors P x h k) (fun z => z.1.natDegree) hne
  obtain ⟨ha,hb⟩ := vector_ne hp hx hk hz
  obtain ⟨h₁,h₂,_,hd⟩ := mem_vectors.mp hz
  have ha' := (low_degree ha).mp h₁
  have hb' := (low_degree hb).mp h₂
  let i := min (h-z.1.natDegree) (k-z.2.natDegree) - 1
  have hi : i+1 = min (h-z.1.natDegree) (k-z.2.natDegree) := by unfold i; omega
  refine ⟨i, mem_range.mpr (by omega), z.1, mem_erase.mpr ⟨ha,(low_degree ha).mpr (by omega)⟩,
    z.2, (low_degree hb).mpr (by omega), hd, ?_⟩
  rw [← card_low]
  have hgen := fun w (hw : w ∈ vectors P x h k) => shortest_divides hp hx hk hz hmin hw
  refine card_le_card_of_injOn (fun w => w.1 / z.1) ?_ ?_
  · intro w hw
    obtain ⟨hc,hd'⟩ := vector_ne hp hx hk hw
    obtain ⟨hw₁,hw₂,_⟩ := mem_vectors.mp hw
    have h₃ := (low_degree hc).mp hw₁
    have h₄ := (low_degree hd').mp hw₂
    obtain ⟨he₁,he₂⟩ := hgen w hw
    have ht : w.1 / z.1 ≠ 0 := fun he => hc (he₁.trans (by rw [he,mul_zero]))
    rw [he₁,natDegree_mul ha ht] at h₃
    rw [he₂,natDegree_mul hb ht] at h₄
    change w.1 / z.1 ∈ low F (i + 1)
    rw [low_degree ht]
    omega
  · intro w hw v hv he
    obtain ⟨hw₁,hw₂⟩ := hgen w hw
    obtain ⟨hv₁,hv₂⟩ := hgen v hv
    exact Prod.ext (hw₁.trans ((congrArg (z.1 * ·) he).trans hv₁.symm))
      (hw₂.trans ((congrArg (z.2 * ·) he).trans hv₂.symm))

private lemma scale_cover (hp : P.Monic) (hx : IsCoprime x P) (hk : h+k ≤ P.natDegree) :
    (vectors P x h k).card ^ 2 ≤
    ∑ i ∈ range (min h k), ∑ a ∈ (low F (h-i)).erase 0, ∑ b ∈ low F (k-i),
      if P ∣ x*a-b then Fintype.card F ^ (2*(i+1)) else 0 := by
  rcases (vectors P x h k).eq_empty_or_nonempty with he | hne
  · rw [he,card_empty]
    simp
  obtain ⟨i,hi,a,ha,b,hb,hd,hcard⟩ := vector_scale hp hx hk hne
  refine le_trans ?_ (single_le_sum (f := fun j =>
    ∑ u ∈ (low F (h-j)).erase 0, ∑ v ∈ low F (k-j),
      if P ∣ x*u-v then Fintype.card F ^ (2*(j+1)) else 0) (fun _ _ => Nat.zero_le _) hi)
  refine le_trans ?_ (single_le_sum (f := fun u =>
    ∑ v ∈ low F (k-i), if P ∣ x*u-v then Fintype.card F ^ (2*(i+1)) else 0)
    (fun _ _ => Nat.zero_le _) ha)
  refine le_trans ?_ (single_le_sum (f := fun v =>
    if P ∣ x*a-v then Fintype.card F ^ (2*(i+1)) else 0) (fun _ _ => Nat.zero_le _) hb)
  rw [ite_eq_left hd, mul_comm 2, pow_mul]
  exact Nat.pow_le_pow_left hcard 2

/-- Nonzero kernel energy, with the field-size loss and divisor factor explicit. -/
theorem energy_le (hp : P.Monic) (hk : h+k ≤ P.natDegree) :
    ∑ x ∈ units P, (vectors P x.val h k).card ^ 2 ≤
      min h k * (monicDivisors P).card * Fintype.card F ^ (h+k+2) := by
  let q := Fintype.card F
  let τ := (monicDivisors P).card
  refine (sum_le_sum (s := units P) (fun x hx =>
    scale_cover (x := x.val) hp (mem_filter.mp hx).2 hk)).trans ?_
  rw [sum_comm, mul_assoc (min h k)]
  suffices hb : ∀ i ∈ range (min h k),
      (∑ a ∈ (low F (h-i)).erase 0, ∑ b ∈ low F (k-i), ∑ x ∈ units P,
        if P ∣ x.val*a-b then q ^ (2*(i+1)) else 0) ≤ τ * q ^ (h+k+2) by
    refine le_trans (b := ∑ _i ∈ range (min h k), τ * q ^ (h+k+2)) ?_ ?_
    · refine sum_le_sum fun i hi => ?_
      rw [sum_comm]
      exact le_trans (le_of_eq (sum_congr rfl fun _ _ => sum_comm)) (hb i hi)
    · rw [sum_const,card_range,smul_eq_mul]
  intro i hi
  have hil := mem_range.mp hi
  calc
    _ ≤ ∑ a ∈ (low F (h-i)).erase 0, ∑ _b ∈ low F (k-i),
          q ^ (content P a).natDegree * q ^ (2*(i+1)) := by
      refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
      rw [← sum_filter, sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_linear_le hp a b)
    _ = q ^ (k-i) * ((∑ a ∈ (low F (h-i)).erase 0, q ^ (content P a).natDegree) *
          q ^ (2*(i+1))) := by
      simp only [sum_const, smul_eq_mul, card_low, ← Finset.mul_sum, ← Finset.sum_mul, q]
    _ ≤ q ^ (k-i) * (τ * q ^ (h-i) * q ^ (2*(i+1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (content_mass hp _))
    _ = τ * q ^ (h+k+2) := by
      rw [mul_assoc τ, mul_left_comm, ← pow_add, ← pow_add,
        show k-i + (h-i + 2*(i+1)) = h+k+2 by omega]

end FruitG1Affine.RatioBlocks
end
end
