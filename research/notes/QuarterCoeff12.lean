import QuarterStrip11
import QuarterMass12
namespace QuarterFifth.Dyadic11
open Finset Mass12
open scoped Classical
noncomputable section

def multiplicity12 (N X B s v : ℕ) : ℕ :=
  if gate N s then ((parents N B v).filter (fun P => allowed N X v P s)).card else 0

theorem cast12 (N X B s v : ℕ) :
    (multiplicity12 N X B s v : ℂ) = triples N X B s v := by
  cases he : gate N s <;> simp [multiplicity12, triples, he]

variable {N X B s v : ℕ}

theorem active12 (h : multiplicity12 N X B s v ≠ 0) :
    s.Prime ∧ N^3 < s^50 ∧ ∃ P ∈ parents N B v, allowed N X v P s := by
  unfold multiplicity12 at h
  split at h
  next hg =>
    obtain ⟨a,_,b,_⟩ := of_decide_eq_true hg
    obtain ⟨P,hP⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
    exact ⟨a,b,P,mem_filter.mp hP⟩
  next => contradiction

theorem least12 (hv : 0 < v) (h : multiplicity12 N X B s v ≠ 0)
    (p : ℕ) (hp : p.Prime) (hd : p ∣ s*v) : s ≤ p := by
  obtain ⟨hs,_,P,hP,ha⟩ := active12 h
  obtain ⟨_,_,_,_,hl,hu⟩ := ha
  rcases hp.dvd_mul.mp hd with h1|h1
  · exact ((Nat.dvd_prime hs).mp h1 |>.resolve_left hp.ne_one).symm.le
  have he := Nat.mul_div_cancel' (parent_dvd hP).2
  rw [← he] at h1
  rcases hp.dvd_mul.mp h1 with h2|h2
  · have hh := (mem_powersetCard.mp (mem_filter.mp hP).1).1
    have aux (T : Finset ℕ) (hT : p ∣ prodPair T) : ∃ a ∈ T, p ∣ a := by
      unfold prodPair at hT
      induction T using Finset.induction_on with
      | empty => simp [hp.ne_one] at hT
      | @insert a S has ih =>
        rw [prod_insert has] at hT
        rcases hp.dvd_mul.mp hT with he|he
        · exact ⟨a,mem_insert_self _ _,he⟩
        · obtain ⟨b,hb,hpb⟩ := ih he
          exact ⟨b,mem_insert_of_mem hb,hpb⟩
    obtain ⟨a,ha,hpa⟩ := aux P h2
    have hap := (Nat.mem_primeFactors.mp (mem_filter.mp (hh ha)).1).1
    exact (hl a ha).le.trans (((Nat.dvd_prime hap).mp hpa).resolve_left hp.ne_one).symm.le
  · have hz : v/prodPair P ≠ 0 := by
      intro e
      rw [e,mul_zero] at he
      omega
    exact hu p (Nat.mem_primeFactors.mpr ⟨hp,h2,hz⟩)

theorem unique12 {t u : ℕ} (hv : 0 < v) (hu : 0 < u)
    (h : multiplicity12 N X B s v ≠ 0) (g : multiplicity12 N X B t u ≠ 0)
    (he : s*v = t*u) : s = t ∧ v = u := by
  have hs := (active12 h).1
  have ht := (active12 g).1
  have eq := le_antisymm (least12 hv h t ht (he.symm ▸ dvd_mul_right t u))
    (least12 hu g s hs (he ▸ dvd_mul_right s v))
  subst t
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left hs.pos he⟩

theorem cap12 (hn : 0 < N) (hb : N^3 ≤ B^50) (hv : 0 < v) :
    multiplicity12 N X B s v ≤ 105 := by
  by_cases hz : multiplicity12 N X B s v = 0
  · omega
  obtain ⟨_,hs,P,_,ha⟩ := active12 hz
  have hw := ha.2.1
  have hvs : v*s < N := by rw [mul_comm]; omega
  have hB : 1 ≤ B := by
    by_contra! h
    rw [show B = 0 by omega, zero_pow (by decide : 50 ≠ 0)] at hb
    exact (not_le.mpr (pow_pos hn 3)) hb
  unfold multiplicity12
  split
  · exact (card_filter_le _ _).trans ((card_filter_le _ _).trans
      ((parent_pool v B 15 2 hv hB (strip_cut hvs hs.le hb)).trans (by decide)))
  · decide

def coeff12 (N X B : ℕ) (D : Finset (ℕ × ℕ)) (n : ℕ) : ℝ :=
  ∑ z ∈ D with z.1*z.2 = n, (multiplicity12 N X B z.1 z.2 : ℝ)

variable {D : Finset (ℕ × ℕ)}

theorem coeff_spec12 (hn : 0 < N) (hb : N^3 ≤ B^50)
    (hmin : (B-1)^50 ≤ N^3) (hd : ∀ z ∈ D, 0 < z.2) (n : ℕ)
    (h : coeff12 N X B D n ≠ 0) :
    coeff12 N X B D n ≤ 105 ∧ ∀ p : ℕ, p.Prime → p ∣ n → B ≤ p := by
  unfold coeff12 at *
  obtain ⟨⟨s,v⟩,hm,hc⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨hz,he⟩ := mem_filter.mp hm
  have hv : 0 < v := hd _ hz
  have hs : multiplicity12 N X B s v ≠ 0 := by exact_mod_cast hc
  constructor
  · rw [sum_eq_single_of_mem _ hm]
    · exact_mod_cast (cap12 (s := s) (X := X) hn hb hv)
    · rintro ⟨t,u⟩ hg hne
      obtain ⟨ht,hu⟩ := mem_filter.mp hg
      by_cases htu : multiplicity12 N X B t u = 0
      · simp [htu]
      obtain ⟨rfl,rfl⟩ := unique12 hv (hd _ ht) hs htu (he.trans hu.symm)
      contradiction
  · intro p hp hpn
    have hl := least12 hv hs p hp (he.symm ▸ hpn)
    by_contra! hlt
    exact (not_le.mpr (active12 hs).2.1)
      ((Nat.pow_le_pow_left (show s ≤ B-1 by omega) 50).trans hmin)

theorem triples_transfer12 (hn : 0 < N) (hb : N^3 ≤ B^50)
    (hmin : (B-1)^50 ≤ N^3) (hd : ∀ z ∈ D, 0 < z.2)
    (T : Finset ℕ) (A w : ℕ → ℝ) (L E : ℝ)
    (hq : ∀ q ∈ T, 0 < q) (hw : ∀ q ∈ T, 0 ≤ w q)
    (hl : ∑ q ∈ T, w q * q.primeFactors.card ≤ L)
    (he : ∑ q ∈ T, |A q - w q * reduced N q (coeff12 N X B D)| ≤ E) :
    ∑ q ∈ T, |A q - w q * total N (coeff12 N X B D)| ≤ E + L * ((N/B : ℕ) * 105) := by
  have hB : 0 < B := by
    by_contra! h
    rw [show B = 0 by omega, zero_pow (by decide : 50 ≠ 0)] at hb
    exact (not_le.mpr (pow_pos hn 3)) hb
  refine transfer12 N B hB T _ A w 105 L E (by norm_num) ?_ ?_ ?_ hq hw hl he
  · intro n _
    by_cases h : coeff12 N X B D n = 0
    · simp [h]
    exact (coeff_spec12 hn hb hmin hd n h).1
  · intro n _
    exact sum_nonneg fun _ _ => Nat.cast_nonneg _
  · exact fun n _ h => (coeff_spec12 hn hb hmin hd n h).2

theorem collapse12 (hn : 0 < N) (D : Finset (ℕ × ℕ)) (f : ℕ → ℂ) :
    (∑ n ∈ Icc 1 N, (coeff12 N X B D n : ℂ) * f n) =
    ∑ z ∈ D, triples N X B z.1 z.2 * f (z.1*z.2) := by
  simp only [coeff12, Complex.ofReal_sum, sum_mul, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : multiplicity12 N X B z.1 z.2 = 0
  · simp [← cast12, h]
  obtain ⟨_,_,P,_,ha⟩ := active12 h
  have hl := ha.1
  have hu := ha.2.1
  have hm : z.1*z.2 ∈ Icc 1 N := mem_Icc.mpr (by omega)
  rw [sum_eq_single_of_mem _ hm]
  · simp [cast12]
  · intro i _ hi
    simp [Ne.symm hi]

#print axioms unique12
#print axioms coeff_spec12
#print axioms triples_transfer12
#print axioms collapse12
end
end QuarterFifth.Dyadic11
