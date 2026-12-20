import QuarterRemainder14
namespace QuarterFifth.Dyadic11
open Finset Mass12
open scoped Classical
noncomputable section

def activeSet14 (N : ℕ) (z : ℕ × ℕ) :=
  if gate N z.1 then (parents N (base12 N) z.2).filter
    (fun P => allowed N (cutoff14 N) z.2 P z.1) else ∅

def events14 (N : ℕ) := (Icc 1 N ×ˢ Icc 1 N).sigma (activeSet14 N)
abbrev Event14 := Σ _ : ℕ × ℕ, Finset ℕ
def key14 (x : Event14) := (x.1.1,x.2)
def keys14 (N : ℕ) := (events14 N).image key14

theorem eventCount14 {N : ℕ} (hn : 0 < N) :
    total N (canonical12 N (cutoff14 N)) = ((events14 N).card : ℝ) := by
  have hh := collapse12 (X := cutoff14 N) (B := base12 N) hn
    (Icc 1 N ×ˢ Icc 1 N) (fun _ => 1)
  simp only [mul_one, ← cast12] at hh
  apply Complex.ofReal_injective
  unfold total canonical12 events14
  rw [card_sigma,Nat.cast_sum,Complex.ofReal_sum,hh,Complex.ofReal_sum]
  apply sum_congr rfl
  intro z _
  cases h : gate N z.1 <;> simp [multiplicity12,activeSet14,h]

private theorem specs14 {N : ℕ} {x : Event14} (hx : x ∈ events14 N) :
    0 < x.1.2 ∧ gate N x.1.1 = true ∧ x.2 ∈ parents N (base12 N) x.1.2 ∧
      allowed N (cutoff14 N) x.1.2 x.2 x.1.1 := by
  obtain ⟨hz,h⟩ := mem_sigma.mp hx
  refine ⟨(mem_Icc.mp (mem_product.mp hz).2).1,?_⟩
  unfold activeSet14 at h
  split at h
  next hg => exact ⟨hg,mem_filter.mp h⟩
  next => exact False.elim (notMem_empty _ h)

theorem joint14 {N : ℕ} (hn : 0 < N) (hl : 500 ≤ Real.log N) :
    total N (canonical12 N (cutoff14 N)) * Real.log N ≤
      ∑ z ∈ keys14 N, (23.1:ℝ)*N / (z.1 * prodPair z.2 : ℕ) := by
  have hmap : ∀ x ∈ events14 N, key14 x ∈ keys14 N := fun _ hx => mem_image_of_mem _ hx
  rw [eventCount14 hn,← nsmul_eq_mul,← sum_const,← sum_fiberwise_of_maps_to hmap]
  apply sum_le_sum
  rintro ⟨s,P⟩ hk
  obtain ⟨⟨⟨t,v⟩,Q⟩,he,eq⟩ := mem_image.mp hk
  change (t,Q) = (s,P) at eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  obtain ⟨hv,hg,hp,ha⟩ := specs14 he
  rw [sum_const,nsmul_eq_mul]
  refine le_trans ?_ (actualCost14 hn hv hl hg hp ha)
  apply mul_le_mul_of_nonneg_right _ (by linarith : 0 ≤ Real.log N)
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn (fun x : Event14 => x.1.2 / prodPair x.2) ?_ ?_
  · rintro ⟨⟨a,b⟩,R⟩ hx
    obtain ⟨hy,eq⟩ := mem_filter.mp hx
    change (a,R) = (t,Q) at eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨hb,gg,pp,aa⟩ := specs14 hy
    exact actualRem14 hb (of_decide_eq_true gg).1.two_le pp aa
  · rintro ⟨⟨a,b⟩,R⟩ hx ⟨⟨c,d⟩,U⟩ hy eq
    obtain ⟨hx',ex⟩ := mem_filter.mp hx
    obtain ⟨hy',ey⟩ := mem_filter.mp hy
    have heq : (a,R) = (c,U) := ex.trans ey.symm
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
    have hb : prodPair R ∣ b := (parent_dvd (specs14 hx').2.2.1).2
    have hd : prodPair R ∣ d := (parent_dvd (specs14 hy').2.2.1).2
    change b / prodPair R = d / prodPair R at eq
    have hbd := Nat.div_mul_cancel hb
    rw [eq,Nat.div_mul_cancel hd] at hbd
    rw [hbd]

end
end QuarterFifth.Dyadic11
