import QuarterCover11
namespace QuarterFifth.Dyadic11
open Finset DirichletCharacter
open scoped Classical
noncomputable section

theorem lift_value {r : ℕ} (ψ : DirichletCharacter ℂ r) (q x : ℕ) :
    changeLevel (r.dvd_mul_right q) ψ (x : ZMod (r*q)) =
      if x.Coprime q then ψ x else 0 := by
  by_cases h : x.Coprime (r*q)
  · rw [ite_eq_left (Nat.coprime_mul_iff_right.mp h).2]
    simpa using changeLevel_eq_cast_of_dvd' ψ (r.dvd_mul_right q)
      (Nat.isCoprime_iff_coprime.mpr h)
  rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime x (r*q)).mp h)]
  split
  next hx =>
    have hr : ¬ x.Coprime r := fun hr => h (hr.mul_right hx)
    exact (MulChar.map_nonunit ψ (mt (ZMod.isUnit_iff_coprime x r).mp hr)).symm
  next => rfl

def prodPair (p : Finset ℕ) := ∏ a ∈ p, a

def parents (N B : ℕ) : Parents := fun v =>
  (powersetCard 2 (v.primeFactors.filter fun p => B ≤ p)).filter fun P =>
    ∀ a ∈ P, a^5 ≤ N ∧ a.Coprime N

def allowed (N X v : ℕ) (P : Finset ℕ) (s : ℕ) : Prop :=
  N ≤ 4*(s*v) ∧ 4*(s*v) ≤ 3*N ∧ X < s*prodPair P ∧
  N^4999 < s^22000 * prodPair P ^ 10000 ∧
  (∀ a ∈ P, s < a) ∧ (∀ a ∈ (v/prodPair P).primeFactors, s ≤ a)

set_option exponentiation.threshold 22000 in
theorem between {N X v a b c : ℕ} {P : Finset ℕ}
    (ha : allowed N X v P a) (hc : allowed N X v P c)
    (hab : a ≤ b) (hbc : b ≤ c) : allowed N X v P b := by
  obtain ⟨h1,_,h3,h4,_,_⟩ := ha
  obtain ⟨_,h2,_,_,h5,h6⟩ := hc
  exact ⟨h1.trans (by gcongr), le_trans (by gcongr) h2,
    h3.trans_le (Nat.mul_le_mul_right _ hab),
    h4.trans_le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hab 22000)),
    fun x hx => hbc.trans_lt (h5 x hx), fun x hx => hbc.trans (h6 x hx)⟩

def spanSet (N X M v : ℕ) (P : Finset ℕ) :=
  (range M).filter (allowed N X v P)

def lo11 (A : Finset ℕ) := if h : A.Nonempty then A.min' h else 0
def hi11 (A : Finset ℕ) := if h : A.Nonempty then A.max' h + 1 else 0

theorem top_le (N X M v : ℕ) (P : Finset ℕ) : hi11 (spanSet N X M v P) ≤ M := by
  unfold hi11
  split
  next h => exact mem_range.mp (mem_filter.mp (max'_mem _ h)).1
  next => exact Nat.zero_le _

theorem span_iff (N X M v s : ℕ) (P : Finset ℕ) (hs : s < M) :
    allowed N X v P s ↔ lo11 (spanSet N X M v P) ≤ s ∧ s < hi11 (spanSet N X M v P) := by
  let A := spanSet N X M v P
  unfold lo11 hi11
  by_cases h : A.Nonempty
  · rw [dite_eq_left h, dite_eq_left h]
    constructor
    · intro hx
      have hm : s ∈ A := mem_filter.mpr ⟨mem_range.mpr hs,hx⟩
      exact ⟨min'_le _ _ hm, Nat.lt_succ_of_le (le_max' _ _ hm)⟩
    · intro hx
      exact between (mem_filter.mp (min'_mem A h)).2 (mem_filter.mp (max'_mem A h)).2
        hx.1 (Nat.le_of_lt_succ hx.2)
  · rw [dite_eq_right h, dite_eq_right h]
    exact ⟨fun hx => (h ⟨s,mem_filter.mpr ⟨mem_range.mpr hs,hx⟩⟩).elim,
      fun hx => (Nat.not_lt_zero _ hx.2).elim⟩

def gate (N s : ℕ) : Bool :=
  decide (s.Prime ∧ s.Coprime N ∧ N^3 < s^50 ∧ s^100 < N^9)

def triples (N X B s v : ℕ) : ℂ :=
  if gate N s then ((parents N B v).filter (fun P => allowed N X v P s)).card else 0

def gated (N q s : ℕ) : Bool := gate N s && decide (s.Coprime q)
def masked (N B q : ℕ) : Parents := fun v =>
  if v.Coprime q then parents N B v else ∅
def lowerE (N X M : ℕ) : Endpoint := fun v P => lo11 (spanSet N X M v P)
def upperE (N X M : ℕ) : Endpoint := fun v P => hi11 (spanSet N X M v P)

theorem identity11 (N X B q m l k : ℕ) {r : ℕ} (ψ : DirichletCharacter ℂ r) :
    bilinear (Ico m (m+l)) (Ico 1 (1+k)) (triples N X B)
      (fun s => changeLevel (r.dvd_mul_right q) ψ (s : ZMod (r*q)))
      (fun v => changeLevel (r.dvd_mul_right q) ψ (v : ZMod (r*q))) =
    bilinear (Ico m (m+l)) (Ico 1 (1+k))
      (raw (gated N q) (masked N B q) (lowerE N X (m+l)) (upperE N X (m+l)))
      (fun s => ψ s) (fun v => ψ v) := by
  unfold bilinear
  refine sum_congr rfl fun s hs => sum_congr rfl fun v _ => ?_
  have ht (P : Finset ℕ) : allowed N X v P s ↔
      lowerE N X (m+l) v P ≤ s ∧ s < upperE N X (m+l) v P :=
    span_iff _ _ _ _ _ _ (mem_Ico.mp hs).2
  simp only [lift_value]
  simp only [triples, raw, gated, masked, Bool.and_eq_true, decide_eq_true_eq, ht]
  split_ifs <;> simp_all

theorem induced_strip (m l k D B N J X q : ℕ)
    (hd : 0 < D) (hb : N^3 ≤ B^50) (hn : 0 < N)
    (hv : ∃ s : ℕ, k*s < N ∧ N^3 ≤ s^50) (hh : m+l < 2^J) :
    (∑ r ∈ Icc 1 (2*D), |weight D r| *
      ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
        ‖bilinear (Ico m (m+l)) (Ico 1 (1+k)) (triples N X B)
          (fun s => changeLevel (r.dvd_mul_right q) ψ (s : ZMod (r*q)))
          (fun v => changeLevel (r.dvd_mul_right q) ψ (v : ZMod (r*q)))‖) ≤
    J * (1 / (D : ℝ) * (Real.sqrt l + 2*D) * (Real.sqrt k + 2*D) *
      (Real.sqrt l * Real.sqrt ((k : ℝ) * 22050))) := by
  simp_rw [identity11]
  refine strip_total m l k D B N J _ _ _ _ hd hb hn hv ?_ ?_
  · intro v _
    unfold masked
    split
    · exact filter_subset _ _
    · exact empty_subset _
  · intro v _ P _
    exact (top_le _ _ _ _ _).trans_lt hh

#print axioms identity11
#print axioms induced_strip
theorem conductor_mask {n : ℕ} (χ : DirichletCharacter ℂ n) (x : ℕ) :
    χ x = if x.Coprime (n / χ.conductor) then χ.primitiveCharacter x else 0 := by
  have h := χ.conductor_dvd_level
  have he : ∀ (q : ℕ), n = χ.conductor*q →
      χ x = if x.Coprime q then χ.primitiveCharacter x else 0 := by
    intro q hq
    have aux {r t : ℕ} (ψ : DirichletCharacter ℂ r)
        (hd : r ∣ t) (eq : t = r*q) :
        changeLevel hd ψ (x : ZMod t) = if x.Coprime q then ψ x else 0 := by
      subst t
      exact lift_value ψ q x
    have hh := aux χ.primitiveCharacter h hq
    rw [changeLevel_primitiveCharacter] at hh
    exact hh
  exact he _ (Nat.mul_div_cancel' h).symm
#print axioms conductor_mask
theorem parent_dvd {N B v : ℕ} {P : Finset ℕ} (hp : P ∈ parents N B v) :
    P.card = 2 ∧ prodPair P ∣ v := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp (mem_filter.mp hp).1
  have hsub : P ⊆ v.primeFactors := hs.trans (filter_subset _ _)
  exact ⟨hc, dvd_trans (prod_dvd_prod_of_subset _ _ _ hsub) (Nat.prod_primeFactors_dvd v)⟩
#print axioms parent_dvd
end
end QuarterFifth.Dyadic11
