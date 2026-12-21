import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.LowOrbit

/- The comparison is pointwise away from the product boundaries
   and from integers divisible by the square of a large prime. -/
noncomputable section
namespace L4Edge.Low
open Finset
open scoped Classical
variable {L M n p q r : ℕ} {m : ℝ}

def Clean (L n : ℕ) (m : ℝ) : Prop :=
  ∀ p : ℕ, floorExp m ≤ expo L p → ¬ p^2 ∣ n

theorem W_abs (h : Level L m) (hn : n < L) : |W L m n| ≤ 5 := by
  have hr {p : ℕ} (ht : expo L p < m) := rate_le h ht.le
  rw [abs_of_nonneg (W_nn h hn)]
  rcases W_support h n (mem_range.mpr hn) with
    ht|⟨_,ht⟩|⟨p,q,_,_,_,_,ha,ht⟩|⟨p,q,r,hp,hq,_,_,h₁,h₂,_,ha,ht⟩|⟨_,_,_,_,ht⟩
  · linarith
  · linarith
  · linarith [hr ha]
  · have hb := (expo_mono L hq.pos h₂).trans_lt ha
    linarith [hr ((expo_mono L hp.pos h₁).trans_lt hb),hr hb,hr ha]
  exact ht

theorem diff_all (h : Level L m) (hn : n < L) (hp : 0 < n) :
    |W L m n - model L m M n| ≤ 7 * (n.divisors.card:ℝ)^3 := by
  have h₀ : 1 ≤ n.divisors.card :=
    card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd n,hp.ne'⟩⟩
  have h₁ : 1 ≤ (n.divisors.card:ℝ)^3 := one_le_pow₀ (by exact_mod_cast h₀)
  linarith only [abs_sub (W L m n) (model L m M n),W_abs h hn,
    model_abs (L:=L) (m:=m) (M:=M) hp,h₁]

theorem no_terms (h : Level L m) (hn : n < L) (ho : Odd n)
    (hl : 1 - delta ≤ expo L n) (hs : Clean L n m) (ht : terms L m n = ∅) :
    W L m n = 0 := by
  apply le_antisymm _ (W_nn h hn)
  by_contra! hpos
  have hb (x : Point) (hx : x ∈ board L m) (he : prod x = n) : False := by
    have he' : x ∈ terms L m n := mem_filter.mpr ⟨hx,he⟩
    simp [ht] at he'
  rcases W_support h n (mem_range.mpr hn) with
    hz|⟨hp,_⟩|⟨p,q,hp,hq,rfl,h₁,h₂,_⟩|⟨p,q,r,hp,hq,hr,rfl,h₁,h₂,ha,hc,_⟩|⟨p,_,ha,hd,_⟩
  · exact hpos.not_ge hz
  · have hq : m ≤ expo L n := by unfold delta at hl;linarith [h.high]
    exact hb (1,1,n) (board_iff.mpr (Or.inl ⟨rfl,rfl,in_upper ⟨hp,ho,hq⟩ hn⟩))
      (by simp [prod])
  · have hp' : floorExp m ≤ expo L p := by
      unfold pivot span at h₁;unfold floorExp;linarith [span_pos h]
    have hq' : m ≤ expo L q := by
      rw [expo_mul L hp.pos hq.pos] at hl
      unfold delta at hl;linarith [h.high]
    have hv := Nat.odd_mul.mp ho
    have hu := (Nat.le_mul_of_pos_right p hq.pos).trans_lt hn
    have hw := (Nat.le_mul_of_pos_left q hp.pos).trans_lt hn
    exact hb (1,p,q) (board_iff.mpr (Or.inr (Or.inl
      ⟨rfl,in_lower ⟨hp,hv.1,hp',h₂⟩ hu,in_upper ⟨hq,hv.2,hq'⟩ hw⟩))) (by simp [prod])
  · have hv := Nat.odd_mul.mp ho
    have hw := Nat.odd_mul.mp hv.1
    have he := (Nat.le_mul_of_pos_left r (Nat.mul_pos hp.pos hq.pos)).trans_lt hn
    have hy := expo_mono L hp.pos h₁
    have hz := expo_mono L hq.pos h₂
    exact hb (p,q,r) (board_iff.mpr (Or.inr (Or.inr
      ⟨in_lower ⟨hp,hw.1,ha,(hy.trans hz).trans_lt hc⟩ ((h₁.trans h₂).trans_lt he),
       in_lower ⟨hq,hw.2,ha.trans hy,hz.trans_lt hc⟩ (h₂.trans_lt he),
       in_lower ⟨hr,hv.2,ha.trans (hy.trans hz),hc⟩ he⟩))) rfl
  exact hs p ha hd

theorem diff_one (h : Level L m) (hr : r ∈ upper L m)
    (hl : 1 - delta ≤ expo L r) (hv : expo L r*M + 3 ≤ M) :
    W L m r = model L m M r := by
  have hq := (upper_spec hr).1
  have ht := right_orbit (p:=1) (Or.inl rfl) hr
  rw [one_mul] at ht
  have hm := tag_live (p:=1) (q:=1) (L:=L) (M:=M) (by decide) (by decide) hq.pos
    (by simpa using hv)
  rw [W_prime h hq hl,model,ht,sum_singleton,fee,value,ite_eq_left hm]
  rfl

theorem diff_two (h : Level L m) (hM : 0 < M) (hq : q ∈ lower L m)
    (hr : r ∈ upper L m) (hl : 1 - delta ≤ expo L (q*r))
    (hv : expo L (q*r)*M + 3 ≤ M) :
    |W L m (q*r) - model L m M (q*r)| ≤ 200000 / M := by
  obtain ⟨hp,_,ha,hb⟩ := lower_spec hq
  obtain ⟨hp',_,hc⟩ := upper_spec hr
  have he : q ≠ r := fun he => hb.not_ge (he.symm ▸ hc)
  have rough : Rough L m (q*r) := by
    rw [Rough,fac2 hp hp']
    simp [ha,(floor_lt h).le.trans hc]
  have hw : W L m (q*r) = rate m (expo L q) := by
    rw [W,ite_eq_left hl,major,core,ite_eq_left rough,remain,fac2 hp hp',
      sum_insert (by simpa using he),sum_singleton,sum_insert (by simpa using he),
      sum_singleton,part_low _ hb,part_of_mul q hp'.pos hc,charge_small hb,unit_low hb,unit_high hc]
    ring
  have ht := tag_live (p:=1) (L:=L) (M:=M) (by decide) hp.pos hp'.pos (by simpa using hv)
  rw [hw,model,right_orbit (Or.inr hq) hr,sum_singleton,fee,value,ite_eq_left ht]
  simpa [kind,hp.ne_one,tag] using close_cut h hM (lower_spec hq)

theorem diff_three (h : Level L m) (hM : 0 < M) (hp : p ∈ lower L m)
    (hq : q ∈ lower L m) (hr : r ∈ lower L m)
    (hl : 1 - delta ≤ expo L (p*q*r)) (hv : expo L (p*q*r)*M + 3 ≤ M)
    (hs : Clean L (p*q*r) m) :
    |W L m (p*q*r) - model L m M (p*q*r)| ≤ 600000 / M := by
  obtain ⟨ha,_,hp₁,hp₂⟩ := lower_spec hp
  obtain ⟨hb,_,hq₁,hq₂⟩ := lower_spec hq
  obtain ⟨hc,_,hr₁,hr₂⟩ := lower_spec hr
  have hpq : p ≠ q := by
    rintro rfl;apply hs p hp₁;rw [sq];exact dvd_mul_right _ _
  have hpr : p ≠ r := by
    rintro rfl;apply hs p hp₁;rw [sq,mul_comm p q,mul_assoc];exact dvd_mul_left _ _
  have hqr : q ≠ r := by
    rintro rfl;apply hs q hq₁;rw [sq,mul_assoc];exact dvd_mul_left _ _
  have he : Rough L m (p*q*r) := by
    rw [Rough,fac3 ha hb hc]
    simp [hp₁,hq₁,hr₁]
  have hw : W L m (p*q*r) = rate m (expo L p) + rate m (expo L q) + rate m (expo L r) - 2 := by
    rw [W,ite_eq_left hl,major,core,ite_eq_left he,remain,fac3 ha hb hc]
    simp only [sum_insert (by simp [hpq,hpr] : p ∉ ({q,r} : Finset ℕ)),
      sum_insert (by simpa using hqr : q ∉ ({r} : Finset ℕ)),sum_singleton,
      part_low _ hp₂,part_low _ hq₂,part_low _ hr₂,unit_low hp₂,unit_low hq₂,unit_low hr₂]
    ring
  rw [hw,three_model hp hq hr hpq hpr hqr hv,abs_le]
  have h₁ := abs_le.mp (close_cut h hM (lower_spec hp))
  have h₂ := abs_le.mp (close_cut h hM (lower_spec hq))
  have h₃ := abs_le.mp (close_cut h hM (lower_spec hr))
  simp only [div_eq_mul_inv] at h₁ h₂ h₃ ⊢
  constructor <;> linarith only [h₁,h₂,h₃]

theorem diff_small (h : Level L m) (hM : 0 < M) (hn : n < L)
    (ho : Odd n) (hl : 1 - delta ≤ expo L n)
    (hv : expo L n*M + 3 ≤ M) (hs : Clean L n m) :
    |W L m n - model L m M n| ≤ 600000 / M := by
  rcases (terms L m n).eq_empty_or_nonempty with ht|⟨⟨p,q,r⟩,ht⟩
  · rw [no_terms h hn ho hl hs ht,model,ht,sum_empty,sub_zero,abs_zero]
    positivity
  obtain ⟨hb,he⟩ := mem_filter.mp ht
  change p*q*r = n at he
  subst n
  rcases board_iff.mp hb with ⟨rfl,rfl,hr⟩|⟨rfl,hq,hr⟩|⟨hp,hq,hr⟩
  · simp only [one_mul] at hl hv ⊢
    rw [diff_one h hr hl hv,sub_self,abs_zero]
    positivity
  · simp only [one_mul] at hl hv ⊢
    exact (diff_two h hM hq hr hl hv).trans
      (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  exact diff_three h hM hp hq hr hl hv hs

end L4Edge.Low
end
