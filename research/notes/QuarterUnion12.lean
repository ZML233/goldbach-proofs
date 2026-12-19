import QuarterFinish12
import QuarterCoeff12

namespace QuarterFifth.Dyadic11
open Finset Mass12
open scoped Classical
noncomputable section

structure Strip12 where
  m : ℕ
  l : ℕ
  k : ℕ
  J : ℕ

def Strip12.rows (d : Strip12) := Ico d.m (d.m+d.l)
def Strip12.cols (d : Strip12) := Ico 1 (1+d.k)
def box12 (d : Strip12) := d.rows ×ˢ d.cols
def domain12 (I : Finset Strip12) := I.biUnion box12
def massAP12 (N : ℕ) (c : ℕ → ℝ) {q : ℕ} (a : ZMod q) : ℝ :=
  ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => a = (n : ZMod q)), c n

variable {N X B Q R : ℕ} {I : Finset Strip12}

theorem filter_union12 (hn : 0 < N) (hd : Set.PairwiseDisjoint (I : Set Strip12) box12)
    (P : ℕ → Prop) [DecidablePred P] :
    ((∑ n ∈ Icc 1 N with P n, coeff12 N X B (domain12 I) n : ℝ) : ℂ) =
      ∑ d ∈ I, ∑ s ∈ d.rows, ∑ v ∈ d.cols,
        if P (s*v) then triples N X B s v else 0 := by
  have h := collapse12 (X := X) (B := B) hn (domain12 I) (fun n => if P n then 1 else 0)
  rw [domain12, sum_biUnion hd] at h
  simpa only [domain12, apply_ite Complex.ofReal, Complex.ofReal_zero, Complex.ofReal_sum, sum_filter, mul_ite, mul_one, mul_zero, box12,
    sum_product] using h

theorem union_identity12 (hn : 0 < N) (hd : Set.PairwiseDisjoint (I : Set Strip12) box12)
    {q : ℕ} (a : ZMod q) :
    ((massAP12 N (coeff12 N X B (domain12 I)) a -
      invPhi q * reduced N q (coeff12 N X B (domain12 I)) : ℝ) : ℂ) =
      ∑ d ∈ I, deviation12 d.rows d.cols (triples N X B) a := by
  unfold massAP12 reduced deviation12 progression12 reduced12
  rw [Complex.ofReal_sub, Complex.ofReal_mul, filter_union12 hn hd, filter_union12 hn hd,
    mul_sum, sum_sub_distrib]
  simp only [← ZMod.isUnit_iff_coprime, Nat.cast_mul]

def penalty12 (Q : ℕ) : ℝ := (1+Real.log Q)^2 * Nat.log 2 Q
theorem omega_total12 (T : Finset ℕ) (ht : T ⊆ Icc 1 Q) :
    (∑ q ∈ T, invPhi q * q.primeFactors.card) ≤ penalty12 Q := by
  have hp (q : ℕ) : 0 ≤ invPhi q := by unfold invPhi; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (Conjectures.Goldbach.SelbergSharpLargeSieve_aux.GoldbachEstermann.sum_inv_totient_le Q)
    (Nat.cast_nonneg (Nat.log 2 Q)))
  rw [sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg ht
    (fun q _ _ => mul_nonneg (hp q) (Nat.cast_nonneg _)))
  refine sum_le_sum fun q hq => mul_le_mul_of_nonneg_left ?_ (hp q)
  obtain ⟨h1,h2⟩ := mem_Icc.mp (ht hq)
  have h3 : 2^q.primeFactors.card ≤ ∏ p ∈ q.primeFactors, p :=
    pow_card_le_prod _ id 2 fun p h => (Nat.mem_primeFactors.mp h).1.two_le
  exact_mod_cast Nat.le_log_of_pow_le (by decide : 1 < 2)
    (h3.trans ((Nat.le_of_dvd h1 (Nat.prod_primeFactors_dvd q)).trans h2))

def Strip12.valid (N Q R : ℕ) (d : Strip12) : Prop :=
  (R:ℝ) ≤ Real.sqrt d.l ∧ (R:ℝ) ≤ Real.sqrt d.k ∧
  (Q:ℝ)*R ≤ Real.sqrt d.l * Real.sqrt d.k ∧ d.l*d.k ≤ N ∧
  (∃ s : ℕ, d.k*s < N ∧ N^3 ≤ s^50) ∧ d.m+d.l < 2^d.J

def stripCost12 (C : ℝ) (N Q R : ℕ) (d : Strip12) : ℝ :=
  (1 + Real.log Q)^2 * ((R:ℝ)*R * (d.k*(105*windowCap12 C Q (d.m+d.l) N))) +
    (1 + Real.log ↑(Q/R : ℕ))^2 * d.J * 149 *
      (10 + 4*((Nat.log 2 (Q/R) : ℝ)+1)) * N / R

theorem grhUnion12 (hg : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N X B Q R : ℕ) (I : Finset Strip12) (T : Finset ℕ),
      0 < N → N^3 ≤ B^50 → (B-1)^50 ≤ N^3 → 0 < R → R ≤ Q →
      Set.PairwiseDisjoint (I : Set Strip12) box12 →
      (∀ d ∈ I, d.valid N Q R) → T ⊆ Icc 1 Q → (∀ q ∈ T, N.Coprime q) →
      (∑ q ∈ T, |massAP12 N (coeff12 N X B (domain12 I)) (N : ZMod q) -
        invPhi q * total N (coeff12 N X B (domain12 I))|) ≤
      (∑ d ∈ I, stripCost12 C N Q R d) + penalty12 Q * ((N/B : ℕ) * 105) := by
  obtain ⟨C,hC,hgrh⟩ := grhStrip12 hg
  refine ⟨C,hC,?_⟩
  intro N X B Q R I T hn hb hmin hr hQ hd hv ht hc
  let a : (q : ℕ) → ZMod q := fun q => if N.Coprime q then N else 1
  have ha (q : ℕ) (_ : q ∈ Icc 1 Q) : IsUnit (a q) := by
    unfold a
    split
    next h => exact (ZMod.isUnit_iff_coprime _ _).mpr h
    next => exact isUnit_one
  have hz : ∀ z ∈ domain12 I, 0 < z.2 := by
    intro z h
    obtain ⟨d,_,hm⟩ := mem_biUnion.mp h
    exact (mem_Ico.mp (mem_product.mp hm).2).1
  refine triples_transfer12 (X := X) hn hb hmin hz T
    (fun q => massAP12 N (coeff12 N X B (domain12 I)) (N : ZMod q))
    invPhi _ _ (fun q h => (mem_Icc.mp (ht h)).1)
    (by intros; unfold invPhi; positivity) (omega_total12 T ht) ?_
  let F := fun (q : ℕ) (d : Strip12) =>
    ‖deviation12 d.rows d.cols (triples N X B) (a q)‖
  refine le_trans (b := ∑ q ∈ T, ∑ d ∈ I, F q d) ?_ ?_
  · refine sum_le_sum fun q h => ?_
    have eq : a q = (N : ZMod q) := ite_eq_left (hc q h)
    unfold F
    rw [eq, ← Real.norm_eq_abs, ← Complex.norm_real, union_identity12 hn hd]
    exact norm_sum_le _ _
  rw [sum_comm]
  refine sum_le_sum fun d h => ?_
  obtain ⟨hl,hk,hq,hs,hu,hj⟩ := hv d h
  exact (sum_le_sum_of_subset_of_nonneg ht (f := fun q => F q d)
    (fun _ _ _ => norm_nonneg _)).trans
    (hgrh d.m d.l d.k B N d.J X Q R a ha hr hQ hl hk hq hs hb hn hu hj)

def doubling12 (N S : ℕ) : Strip12 :=
  ⟨S,S,(N-1)/S,Nat.log 2 (S+S)+1⟩

def family12 (N B t : ℕ) :=
  (range t).image (fun i => doubling12 N (2^i*B))

theorem separated12 (N B t : ℕ) :
    Set.PairwiseDisjoint (family12 N B t : Set Strip12) box12 := by
  have aux (i j : ℕ) (h : i < j) :
      Disjoint (box12 (doubling12 N (2^i*B))) (box12 (doubling12 N (2^j*B))) := by
    apply disjoint_left.mpr
    intro z hi hj
    have h1 : z.1 < 2^i*B + 2^i*B := (mem_Ico.mp (mem_product.mp hi).1).2
    have h2 : 2^j*B ≤ z.1 := (mem_Ico.mp (mem_product.mp hj).1).1
    have h3 := Nat.mul_le_mul_right B (Nat.pow_le_pow_right (by decide : 0 < 2) h)
    rw [pow_succ', mul_assoc, two_mul] at h3
    exact (not_le.mpr h1) (h3.trans h2)
  intro d hd e he hne
  obtain ⟨i,_,rfl⟩ := mem_image.mp hd
  obtain ⟨j,_,rfl⟩ := mem_image.mp he
  rcases lt_trichotomy i j with h|h|h
  · exact aux i j h
  · subst j
    contradiction
  · exact (aux j i h).symm

theorem double_valid12 {S : ℕ} (hn : 0 < N) (hb : N^3 ≤ S^50)
    (hl : (R:ℝ) ≤ Real.sqrt S) (hk : (R:ℝ) ≤ Real.sqrt ↑((N-1)/S : ℕ))
    (hq : (Q:ℝ)*R ≤ Real.sqrt S * Real.sqrt ↑((N-1)/S : ℕ)) :
    (doubling12 N S).valid N Q R := by
  have he := (Nat.div_mul_le_self (N-1) S).trans_lt (Nat.sub_lt hn (by decide : 0 < 1))
  exact ⟨hl,hk,hq,by change S*((N-1)/S) ≤ N; rw [mul_comm]; exact he.le,
    ⟨S,he,hb⟩,Nat.lt_pow_succ_log_self (by decide : 1 < 2) _⟩

theorem coverage12 {s v t : ℕ} (hn : 0 < N) (hb : 0 < B)
    (hmin : (B-1)^50 ≤ N^3) (ht : N^9 ≤ (2^t*B)^100)
    (h : multiplicity12 N X B s v ≠ 0) :
    (s,v) ∈ domain12 (family12 N B t) := by
  obtain ⟨_,hs,_,_,ha⟩ := active12 h
  have hu : s^100 < N^9 := by
    unfold multiplicity12 at h
    split at h
    next hg => exact (of_decide_eq_true hg).2.2.2
    next => contradiction
  have h1 : B ≤ s := by
    by_contra! he
    exact (not_le.mpr hs) ((Nat.pow_le_pow_left (show s ≤ B-1 by omega) 50).trans hmin)
  have h2 : s < 2^t*B := by
    by_contra! he
    exact (not_le.mpr hu) (ht.trans (Nat.pow_le_pow_left he 100))
  let i := Nat.log 2 (s/B)
  have hi : 2^i*B ≤ s := (Nat.le_div_iff_mul_le hb).mp
    (Nat.pow_log_le_self 2 (Nat.div_pos h1 hb).ne')
  have hit : i < t := by
    by_contra! he
    exact (not_le.mpr h2) ((Nat.mul_le_mul_right B (Nat.pow_le_pow_right
      (by decide : 0 < 2) he)).trans hi)
  have hj : s < 2^i*B + 2^i*B := by
    have hx := (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (s/B))
    rw [pow_succ', mul_assoc, two_mul] at hx
    exact hx
  have hv : 0 < v := by
    have := ha.1
    by_contra! he
    simp [show v = 0 by omega] at this
    omega
  have huv : v ≤ (N-1)/(2^i*B) := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    rw [mul_comm]
    have := ha.2.1
    exact (Nat.mul_le_mul_right v hi).trans (by omega)
  exact mem_biUnion.mpr ⟨doubling12 N (2^i*B),mem_image.mpr ⟨i,mem_range.mpr hit,rfl⟩,
    mem_product.mpr ⟨mem_Ico.mpr ⟨hi,hj⟩,mem_Ico.mpr ⟨hv,by
      change v < 1+(N-1)/(2^i*B)
      omega⟩⟩⟩

#print axioms union_identity12
#print axioms omega_total12
#print axioms grhUnion12
#print axioms separated12
#print axioms double_valid12
#print axioms coverage12
end
end QuarterFifth.Dyadic11
