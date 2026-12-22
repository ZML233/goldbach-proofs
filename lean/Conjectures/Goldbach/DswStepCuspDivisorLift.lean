import Mathlib

noncomputable section
open Polynomial Finset
open scoped Classical
namespace CuspWindow
variable {K : Type} [Field K] [Fintype K]

def V (K : Type) [Field K] [Fintype K] (n : ℕ) :=
  (univ : Finset (Fin n → K)).image
    (fun x => ∑ i : Fin n, C (x i) * (X : K[X]) ^ i.val)

theorem as_coeff (n : ℕ) :
    V K n = univ.image (fun x => ((degreeLTEquiv K n).symm x).val) := by
  unfold V
  simp only [C_mul_X_pow_eq_monomial]
  rfl

theorem count (n : ℕ) : (V K n).card = (Fintype.card K)^n := by
  rw [as_coeff, card_image_of_injective _ (show Function.Injective (fun x => ((degreeLTEquiv K n).symm x).val) from Subtype.val_injective.comp (degreeLTEquiv K n).symm.injective)]
  simp

theorem mem {n : ℕ} {u : K[X]} : u ∈ V K n ↔ u ∈ degreeLT K n := by
  rw [as_coeff, mem_image]
  constructor
  · rintro ⟨f,-,rfl⟩
    exact ((degreeLTEquiv K n).symm f).property
  · intro h
    exact ⟨degreeLTEquiv K n ⟨u,h⟩,mem_univ _,by simp⟩

theorem mem_iff {n : ℕ} {u : K[X]} : u ∈ V K n ↔ u = 0 ∨ u.natDegree < n := by
  rw [mem,mem_degreeLT]
  by_cases h : u = 0
  · simp [h]
  simp [← natDegree_lt_iff_degree_lt h,h]

def E (ψ : K → ℂ) (c x : K[X]) := ψ ((x % c).coeff (c.natDegree-1))

omit [Fintype K] in
theorem zero_char (ψ : K → ℂ) (hψ : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (hne : ∀ x, ‖ψ x‖ = 1) : ψ 0 = 1 := by
  have hn : ψ 0 ≠ 0 := by intro e; simpa [e] using hne 0
  apply mul_left_cancel₀ hn
  rw [← hψ,add_zero,mul_one]

theorem orth (ψ : K → ℂ) (hψ : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (hne : ∀ x, ‖ψ x‖ = 1) (hnt : ∃ x, ψ x ≠ 1)
    (c y : K[X]) (hc : c ≠ 0) (hy : y.natDegree < c.natDegree) (m : ℕ) :
    (∑ u ∈ V K m, E ψ c (u*y)) =
      if y = 0 ∨ y.natDegree + m < c.natDegree then (Fintype.card K : ℂ)^m else 0 := by
  have hz := zero_char ψ hψ hne
  split
  · next h =>
      have he (u) (hu : u ∈ V K m) : E ψ c (u*y) = 1 := by
        rcases h with rfl|h
        · simp [E,hz]
        rcases mem_iff.mp hu with rfl|hu
        · simp [E,hz]
        have hdeg : (u*y).natDegree < c.natDegree-1 :=
          lt_of_le_of_lt (natDegree_mul_le) (by omega)
        rw [E, (mod_eq_self_iff hc).mpr (degree_lt_degree (by omega)),
          coeff_eq_zero_of_natDegree_lt hdeg,hz]
      rw [sum_congr rfl he, sum_const, count,nsmul_eq_mul,Nat.cast_pow,mul_one]
  · next h =>
      push Not at h
      let r := c.natDegree-1-y.natDegree
      have hr : r < m := by dsimp [r]; omega
      obtain ⟨b,hb⟩ := hnt
      have hl := leadingCoeff_ne_zero.mpr h.1
      have hb' : b ≠ 0 := by rintro rfl; exact hb hz
      let a := b / y.leadingCoeff
      have ha : a ≠ 0 := div_ne_zero hb' hl
      let t : K[X] := C a * X^r
      have ht : t.natDegree = r := by unfold t; rw [natDegree_C_mul ha,natDegree_X_pow]
      have htm : t ∈ degreeLT K m := mem.mp (mem_iff.mpr (.inr (ht.trans_lt hr)))
      have ht0 : t ≠ 0 := mul_ne_zero (C_ne_zero.mpr ha) (pow_ne_zero _ X_ne_zero)
      have hd : (t*y).natDegree = c.natDegree-1 := by
        rw [natDegree_mul ht0 h.1,ht]
        dsimp [r]; omega
      have het : E ψ c (t*y) = ψ b := by
        unfold E
        rw [(mod_eq_self_iff hc).mpr (degree_lt_degree (by omega)), ← hd,coeff_natDegree,
          leadingCoeff_mul]
        simp [t,a,hl]
      let S := ∑ u ∈ V K m, E ψ c (u*y)
      have hs : S * ψ b = S := by
        unfold S
        rw [sum_mul]
        apply sum_nbij' (· + t) (· - t)
        · exact fun u hu => mem.mpr ((degreeLT K m).add_mem (mem.mp hu) htm)
        · exact fun u hu => mem.mpr ((degreeLT K m).sub_mem (mem.mp hu) htm)
        · exact fun u _ => add_sub_cancel_right u t
        · exact fun u _ => sub_add_cancel u t
        intro u _
        rw [← het,add_mul]
        simp only [E,Polynomial.add_mod, coeff_add,hψ]
      exact (mul_eq_zero.mp (show S * (ψ b - 1) = 0 by rw [mul_sub,hs,mul_one,sub_self])).resolve_right
        (sub_ne_zero.mpr hb)

end CuspWindow
end

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace CuspFiber
variable {K : Type} [Field K] [Fintype K]
lemma lower {x c : K[X]} (hc : c ≠ 0) (hx : x ∈ V K c.natDegree) : x % c = x := by
  rw [mod_eq_self_iff hc,degree_eq_natDegree hc]
  exact mem_degreeLT.mp (CuspWindow.mem.mp hx)

lemma window_mul (b c t : K[X]) (hb : b ≠ 0) (hc : c ≠ 0) :
    b*t ∈ V K (b*c).natDegree ↔ t ∈ V K c.natDegree := by
  by_cases h : t = 0
  · simp [CuspWindow.mem_iff,h]
  simp only [CuspWindow.mem_iff, mul_ne_zero hb h, h, false_or,natDegree_mul hb h,
    natDegree_mul hb hc,add_lt_add_iff_left]

lemma lifts (b c : K[X]) (hb : b ≠ 0) (hc : c ≠ 0) (f : K[X] → ℂ) :
    (∑ x ∈ V K (b*c).natDegree, f x) =
      ∑ a ∈ V K c.natDegree, ∑ t ∈ V K b.natDegree, f (a+c*t) := by
  let S := V K c.natDegree ×ˢ V K b.natDegree
  let g (p : K[X] × K[X]) := p.1 + c*p.2
  have res (p : K[X] × K[X]) (hp : p ∈ S) : g p % c = p.1 := by
    unfold g
    rw [Polynomial.add_mod,lower hc (mem_product.mp hp).1,
      EuclideanDomain.mod_eq_zero.mpr (dvd_mul_right _ _),add_zero]
  have inj : Set.InjOn g S := by
    intro p hp q hq e
    have eq : p.1 = q.1 := by rw [← res p hp,← res q hq,e]
    apply Prod.ext eq
    unfold g at e
    rw [eq] at e
    exact mul_left_cancel₀ hc (add_left_cancel e)
  have ht : S.image g = V K (b*c).natDegree := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      obtain ⟨ha,hh⟩ := mem_product.mp hp
      have ha' : p.1 ∈ V K (b*c).natDegree := by
        rw [natDegree_mul hb hc,CuspWindow.mem_iff]
        exact (CuspWindow.mem_iff.mp ha).imp_right fun _ => by omega
      have he := (window_mul c b p.2 hc hb).mpr hh
      rw [mul_comm c b] at he
      exact CuspWindow.mem.mpr ((degreeLT K _).add_mem (CuspWindow.mem.mp ha') (CuspWindow.mem.mp he))
    · rw [card_image_of_injOn inj,show S = _ ×ˢ _ from rfl,card_product,count,count,count,
        natDegree_mul hb hc,pow_add,mul_comm]
  rw [← ht,sum_image inj]
  exact sum_product _ _ (fun p => f (g p))

omit [Fintype K] in
lemma mult_char (ψ : K → ℂ) {b c : K[X]} (hb : b.Monic) (hc : c ≠ 0) (u : K[X]) :
    E ψ (b*c) (b*u) = E ψ c u := by
  unfold E
  rw [mul_mod_mul_left,natDegree_mul hb.ne_zero hc]
  by_cases h : u % c = 0
  · simp [h]
  have hlt : (u % c).natDegree < c.natDegree :=
    (natDegree_lt_iff_degree_lt h).mpr (by rw [← degree_eq_natDegree hc]; exact degree_mod_lt _ hc)
  rw [show b.natDegree + c.natDegree - 1 = b.natDegree + (c.natDegree-1) by omega,
    coeff_mul_add_eq_of_natDegree_le le_rfl (by omega),hb.coeff_natDegree,one_mul]

end CuspFiber
end

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace CuspFiber
variable {K : Type} [Field K] [Fintype K]
lemma full (ψ : K → ℂ) (hψ : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (hn : ∀ x, ‖ψ x‖ = 1) (ht : ∃ x, ψ x ≠ 1)
    (b m : K[X]) (hb : b ≠ 0) :
    (∑ t ∈ V K b.natDegree, E ψ b (t*m)) =
    if b ∣ m then (Fintype.card K : ℂ)^b.natDegree else 0 := by
  by_cases h : b ∣ m
  · have e (t : K[X]) : E ψ b (t*m) = 1 := by
      rw [E, EuclideanDomain.mod_eq_zero.mpr (dvd_mul_of_dvd_right h t),coeff_zero,zero_char ψ hψ hn]
    simp [h,e,count]
  have hne : m % b ≠ 0 := mt EuclideanDomain.mod_eq_zero.mp h
  have hd : (m % b).natDegree < b.natDegree :=
    (natDegree_lt_iff_degree_lt hne).mpr (by rw [← degree_eq_natDegree hb]; exact degree_mod_lt _ hb)
  have e (t : K[X]) : E ψ b (t*m) = E ψ b (t*(m % b)) := by
    have hz : m % b % b = m % b := (mod_eq_self_iff hb).mpr (degree_mod_lt m hb)
    unfold E
    rw [Polynomial.mul_mod t m, Polynomial.mul_mod t (m % b), hz]
  simp_rw [e]
  rw [orth ψ hψ hn ht b _ hb hd]
  simp [h,hne]

lemma multiples (b c : K[X]) (hb : b ≠ 0) (hc : c ≠ 0)
    (f : K[X] → ℂ) :
    (∑ e ∈ V K (b*c).natDegree, if b ∣ e then f e else 0) =
      ∑ y ∈ V K c.natDegree, f (b*y) := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun y _ => b*y) ?_ ?_ ?_ (fun y _ => rfl)
  · exact fun y hy => mem_filter.mpr ⟨(window_mul b c y hb hc).mpr hy,dvd_mul_right _ _⟩
  · exact fun _ _ _ _ e => mul_left_cancel₀ hb e
  · intro e he
    obtain ⟨hv,x,rfl⟩ := mem_filter.mp he
    exact ⟨x,(window_mul b c x hb hc).mp hv,rfl⟩

omit [Fintype K] in
lemma cond {b c H : K[X]} (hb : b ≠ 0) (a t y : K[X]) :
    b*c ∣ (a+c*t)*(b*y)-H ↔ b ∣ H ∧ c ∣ a*y-H/b := by
  have u : b ∣ (a+c*t)*(b*y) := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  by_cases h : b ∣ H
  · rw [and_iff_right h]
    have he : (a+c*t)*(b*y)-H = b * ((a*y-H/b)+c*(t*y)) := by
      linear_combination EuclideanDomain.mul_div_cancel' hb h
    rw [he,mul_dvd_mul_iff_left hb,dvd_add_left (dvd_mul_right _ _)]
  · simp only [h,false_and,iff_false]
    intro e
    exact h ((dvd_sub_right u).mp ((dvd_mul_right b c).trans e))

end CuspFiber
end

open Finset Polynomial CuspWindow CuspFiber
open scoped Classical
theorem Conjectures.Goldbach.DswStepCuspDivisorLift : (by
  classical
  exact ∀ (K : Type) [Field K] [Fintype K],
    let q := Fintype.card K
    let V := fun n : ℕ => (Finset.univ : Finset (Fin n → K)).image
      (fun x => ∑ i : Fin n, Polynomial.C (x i) * (Polynomial.X : Polynomial K) ^ i.val)
    let M := fun n : ℕ => (V n).image (fun x => Polynomial.X ^ n + x)
    ∀ ψ : K → ℂ, (∀ x y, ψ (x+y) = ψ x * ψ y) → (∀ x, ‖ψ x‖ = 1) → (∃ x, ψ x ≠ 1) →
    let E := fun c x : Polynomial K => ψ ((x % c).coeff (c.natDegree - 1))
    let R := fun c b H m l : Polynomial K =>
      ∑ a ∈ V c.natDegree, ∑ e ∈ V c.natDegree,
        if c ∣ a*e-H ∧ b ∣ e then E c (m*a+l*e) else 0
    ∀ b c H m l : Polynomial K, b.Monic → c.Monic →
      R (b*c) b H m l = if b ∣ H ∧ b ∣ m then
        (q : ℂ)^b.natDegree * R c 1 (H/b) (m/b) l else 0) := by
  classical
  intro K _ _ q W _ ψ hψ hn ht χ R b c H m l hb hc
  have ex (a : K[X]) : (∑ e ∈ W (b*c).natDegree,
      if b*c ∣ a*e-H ∧ b ∣ e then χ (b*c) (m*a+l*e) else 0) =
      ∑ y ∈ W c.natDegree, if b*c ∣ a*(b*y)-H then χ (b*c) (m*a+l*(b*y)) else 0 := by
    have h := multiples b c hb.ne_zero hc.ne_zero
      (fun e => if b*c ∣ a*e-H then χ (b*c) (m*a+l*e) else 0)
    refine Eq.trans ?_ h
    apply sum_congr rfl
    intro e _
    split_ifs <;> first | rfl | tauto
  have expand (a t y : K[X]) :
      χ (b*c) (m*(a+c*t)+l*(b*y)) = E ψ b (t*m) * χ (b*c) (m*a+l*(b*y)) := by
    have e : E ψ (b*c) (c*(t*m)) = E ψ b (t*m) := by
      rw [mul_comm b c]; exact mult_char ψ hc hb.ne_zero _
    rw [← e,show m*(a+c*t)+l*(b*y) = c*(t*m)+(m*a+l*(b*y)) by ring]
    unfold χ E
    rw [Polynomial.add_mod,coeff_add,hψ]
  have Ediv (a y : K[X]) (hm : b ∣ m) :
      χ (b*c) (m*a+l*(b*y)) = χ c (m/b*a+l*y) := by
    have e : m*a+l*(b*y) = b*(m/b*a+l*y) := by
      rw [mul_add, ← mul_assoc b (m/b) a, EuclideanDomain.mul_div_cancel' hb.ne_zero hm]; ring
    rw [e]
    exact mult_char ψ hb hc.ne_zero _
  unfold R
  simp_rw [ex]
  change (∑ a ∈ V K (b*c).natDegree, _) = _
  rw [lifts b c hb.ne_zero hc.ne_zero]
  by_cases h : b ∣ H ∧ b ∣ m
  · rw [ite_eq_left h,mul_sum]
    apply sum_congr rfl
    intro a _
    rw [sum_comm,mul_sum]
    apply sum_congr rfl
    intro y _
    simp only [CuspFiber.cond hb.ne_zero,h.1,true_and,one_dvd,and_true,expand,Ediv _ _ h.2]
    by_cases he : c ∣ a*y-H/b
    · simp only [he,ite_true,← sum_mul,full ψ hψ hn ht b m hb.ne_zero,h.2]
      rfl
    simp [he]
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro a _
    rw [sum_comm]
    apply sum_eq_zero
    intro y _
    simp only [CuspFiber.cond hb.ne_zero,expand]
    by_cases e : b ∣ H ∧ c ∣ a*y-H/b
    · have h' : ¬ b ∣ m := fun hm => h ⟨e.1,hm⟩
      simp only [e,and_self,ite_true, ← sum_mul,full ψ hψ hn ht b m hb.ne_zero,h',ite_false,zero_mul]
    simp [e]
