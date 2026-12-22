import Mathlib
import Conjectures.Goldbach.RoughSignedDivisorConflictLoss
import Conjectures.Goldbach.RoughTwoSidedSiftedDivisorTransfer

noncomputable section
open Finset TS
namespace PairedSieve
variable {M u N B : ℕ} {a : ℕ → ℝ}

/- Use the progression estimate TS.box_bound of RoughTwoSidedSiftedDivisorTransfer
on the complete interval, then account for common prime hits with
RoughSignedDivisorConflictLoss. The same pushforward groups both squares,
including the extra divisibility condition in the right square. -/

def D (N B : ℕ) := (Icc 1 B).filter fun d => Squarefree d ∧ d.Coprime N
def primes (N B : ℕ) := (Icc 2 B).filter fun p => p.Prime ∧ ¬p ∣ N
def modulus (N B : ℕ) := ∏ p ∈ primes N B, p
def G (N u B : ℕ) (a : ℕ → ℝ) :=
  ∑ d ∈ D N B, ∑ e ∈ D N B, a d * a e / ((Nat.lcm (Nat.lcm d e) u).totient:ℝ)
def F (N : ℕ) (a : ℕ → ℝ) (B x : ℕ) := ∑ d ∈ (D N B).filter (fun d => d ∣ x), a d
def coeff (N B u : ℕ) (a : ℕ → ℝ) (i : ℕ) :=
  ∑ d ∈ D N B, ∑ e ∈ D N B, if (d.lcm e).lcm u = i then a d * a e else 0

lemma modData (N B) : Squarefree (modulus N B) ∧ (modulus N B).Coprime N ∧
    (modulus N B).primeFactors = primes N B := by
  have he : (modulus N B).primeFactors = primes N B :=
    Nat.primeFactors_prod fun p hp => (mem_filter.mp hp).2.1
  have hs := Nat.squarefree_prod_primeFactors (modulus N B)
  rw [he] at hs
  refine ⟨hs, Nat.Coprime.prod_left ?_,he⟩
  intro p hp
  exact (mem_filter.mp hp).2.1.coprime_iff_not_dvd.mpr (mem_filter.mp hp).2.2

lemma divides {d R} (hd : d ∈ D N R) (hr : R ≤ B) : d ∣ modulus N B := by
  obtain ⟨h,hs,hc⟩ := mem_filter.mp hd
  have hh := mem_Icc.mp h
  rw [←Nat.prod_primeFactors_of_squarefree hs]
  apply prod_dvd_prod_of_subset
  intro p hp
  have hq := Nat.prime_of_mem_primeFactors hp
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hq.two_le,(Nat.le_of_mem_primeFactors hp).trans (hh.2.trans hr)⟩,
    hq,hq.coprime_iff_not_dvd.mp (hc.of_dvd_left (Nat.dvd_of_mem_primeFactors hp))⟩

def room (M N B u : ℕ) := 0 < M ∧ (∀ d ∈ D N B, d ∣ M) ∧ u ∣ M
lemma inside (h : room M N B u) {d e} (hd : d ∈ D N B) (he : e ∈ D N B) :
    (d.lcm e).lcm u ∈ M.divisors :=
  Nat.mem_divisors.mpr ⟨Nat.lcm_dvd (Nat.lcm_dvd (h.2.1 _ hd) (h.2.1 _ he)) h.2.2,h.1.ne'⟩

lemma group (h : room M N B u) (a w : ℕ → ℝ) :
    (∑ i ∈ M.divisors, coeff N B u a i * w i) =
      ∑ d ∈ D N B, ∑ e ∈ D N B, a d * a e * w ((d.lcm e).lcm u) := by
  simp only [coeff,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun d hd => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e he => ?_
  rw [sum_ite_eq,ite_eq_left (inside h hd he)]

lemma l1 (h : room M N B u) (a : ℕ → ℝ) :
    size M (coeff N B u a) ≤ (∑ d ∈ D N B, |a d|)^2 := by
  calc
    _ ≤ ∑ i ∈ M.divisors, coeff N B u (fun d => |a d|) i * (fun _ => (1:ℝ)) i := by
      apply sum_le_sum
      intro i _
      rw [mul_one]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd =>
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he => ?_))
      split <;> simp
    _ = _ := by rw [group h, pow_two,sum_mul]; simp only [mul_sum,mul_one]

lemma rowEq (h : room M N B u) (a : ℕ → ℝ) (x : ℕ) :
    row M.divisors (coeff N B u a) x = if u ∣ x then F N a B x ^ 2 else 0 := by
  have he := group h a (fun i => if i ∣ x then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero,Nat.lcm_dvd_iff] at he
  rw [row,he]
  by_cases hx : u ∣ x
  · rw [ite_eq_left hx,F,pow_two,sum_filter,sum_mul]
    simp only [mul_sum]
    refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
    split_ifs <;> simp_all
  · simp [hx]

def hit (M : ℕ) (a : ℕ → ℝ) (p : ℕ) := ∑ i ∈ M.divisors, a i / ((i.lcm p).totient : ℝ)
lemma avgEq (h : room M N B u) (a : ℕ → ℝ) :
    avg M (coeff N B u a) = G N u B a := by
  simpa only [avg,G,div_eq_mul_inv] using group h a (fun d => (d.totient:ℝ)⁻¹)
lemma hitEq (h : room M N B u) (a : ℕ → ℝ) (p : ℕ) :
    hit M (coeff N B u a) p = G N (Nat.lcm p u) B a := by
  have he := group h a (fun d => ((d.lcm p).totient:ℝ)⁻¹)
  simpa only [hit,G,div_eq_mul_inv,Nat.lcm_assoc,Nat.lcm_comm u p] using he

def actual (N R T m : ℕ) (a b : ℕ → ℝ) :=
  ∑ x ∈ (Ico 1 N).filter (fun x => x.Coprime N ∧ m ∣ N-x),
    F N a R x ^ 2 * F N b T (N-x) ^ 2

lemma boxEq {R T m} (hN : 2 ≤ N) (hR : room M N R 1) (hT : room M N T m) (a b) :
    box N M 0 N 1 1 (coeff N R 1 a) (coeff N T m b) = actual N R T m a b := by
  have he : TS.I N 0 N = (Ico 1 N).filter fun x => x.Coprime N := by
    ext x
    simp only [TS.I,mem_filter,mem_Ico]
    by_cases hx : x = 0
    · subst x; simp; omega
    omega
  unfold TS.box actual
  rw [he, ← filter_filter]
  conv_rhs => rw [sum_filter]
  apply sum_congr rfl
  intro x _
  rw [rowEq hR,rowEq hT]
  simp [mul_ite]

lemma bound {R T m} (hN : 2 ≤ N) (hM : M.Coprime N)
    (hR : room M N R 1) (hT : room M N T m) (a b) :
    |actual N R T m a b - (N.totient:ℝ) * mix M (coeff N R 1 a) (coeff N T m b)| ≤
      (N.divisors.card:ℝ) * (∑ d ∈ D N R, |a d|)^2 * (∑ d ∈ D N T, |b d|)^2 := by
  have hp : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hs : scale N 0 N 1 1 = (N.totient:ℝ) := by
    simp [scale,L,Nat.coprime_one_left, mul_div_cancel_left₀ _ hp.ne']
  rw [←boxEq hN hR hT,←hs]
  refine (box_bound _ _ _ _ _ _ (by omega) (by omega) le_rfl hM
    (by decide) (by decide) (Nat.coprime_one_left _) (Nat.coprime_one_left _) _ _).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact mul_le_mul (l1 hR a) (l1 hT b) (by unfold size; positivity) (by positivity)

lemma pos (h : room M N B u) (a : ℕ → ℝ) : good M (coeff N B u a) := by
  intro i _
  rw [rowEq h]
  split <;> positivity

lemma finalEstimate (w t y j a b : ℝ) (ht : 0 < t) (hw : 0 ≤ w)
    (h : |j - w*y| ≤ a) (hl : 0 ≤ b - t*y)
    (e : ℝ) (hu : b - t*y ≤ e) :
    -a ≤ w/t * b - j ∧ w/t * b - j ≤ a + w/t * e := by
  have E : w/t*b - j = w/t*(b-t*y) - (j-w*y) := by field_simp; ring
  rw [E]
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  have ha := mul_nonneg (div_nonneg hw ht.le) hl
  have hb := mul_le_mul_of_nonneg_left hu (div_nonneg hw ht.le)
  constructor <;> linarith

lemma main {R T m} (hN : 2 ≤ N) (he : Even N) (hm : 1 ≤ m) (hsm : Squarefree m)
    (hcm : m.Coprime N) (a b : ℕ → ℝ) :
    let B := max (max R T) m
    let P := primes N B
    let C := (N.totient:ℝ) / (∏ p ∈ P, (1 - 1/((p:ℝ)-1)^2))
    let A := (N.divisors.card:ℝ) * (∑ d ∈ D N R, |a d|)^2 * (∑ d ∈ D N T, |b d|)^2
    let E := C * G N 1 R a * G N m T b - actual N R T m a b
    (-A ≤ E) ∧ E ≤ A + C * (∑ p ∈ P, G N p R a * G N (Nat.lcm p m) T b) := by
  intro B P C A E
  let M := modulus N B
  obtain ⟨hs,hc,hp⟩ := modData N B
  have hm' : 0 < M := Nat.pos_of_ne_zero hs.ne_zero
  have ho : Odd M := Nat.coprime_two_right.mp (hc.of_dvd_right (even_iff_two_dvd.mp he))
  have hR : room M N R 1 := ⟨hm',fun _ h => divides h (by unfold B; omega),one_dvd _⟩
  have hdm : m ∈ D N m := mem_filter.mpr ⟨mem_Icc.mpr ⟨hm,le_rfl⟩,hsm,hcm⟩
  have hT : room M N T m := ⟨hm',fun _ h => divides h (by unfold B; omega),
    divides hdm (le_max_right _ _)⟩
  let x := coeff N R 1 a
  let y := coeff N T m b
  have hh := Conjectures.Goldbach.RoughSignedDivisorConflictLoss M hm' ho hs x y
    (pos hR a) (pos hT b)
  change 0 ≤ mix M x y ∧ 0 ≤ avg M x * avg M y - normP M * mix M x y ∧
    avg M x * avg M y - normP M * mix M x y ≤
      ∑ p ∈ M.primeFactors, hit M x p * hit M y p at hh
  have hq := finalEstimate _ _ _ _ _ _ (wp M ho).1 (by positivity)
    (bound hN hc hR hT a b) hh.2.1 _ hh.2.2
  have ec : (N.totient:ℝ) / normP M = C := by unfold normP M; rw [hp]
  rw [ec,← mul_assoc C] at hq
  simpa only [x,y,avgEq hR,avgEq hT,hitEq hR,hitEq hT,Nat.lcm_one_right,
    show M.primeFactors = P from hp] using hq

end PairedSieve
end

theorem Conjectures.Goldbach.RoughPairedDivisorSquaresWithCollisionBounds : (by
  classical
  exact
    ∀ N R T m : ℕ, 2 ≤ N → Even N → 1 ≤ R → 1 ≤ T →
    1 ≤ m → Squarefree m → m.Coprime N →
    let D := fun B : ℕ => (Finset.Icc 1 B).filter (fun d => Squarefree d ∧ d.Coprime N)
    let P := (Finset.Icc 2 (max (max R T) m)).filter (fun p => p.Prime ∧ ¬p ∣ N)
    let C := (N.totient : ℝ) / (∏ p ∈ P, (1 - 1 / ((p:ℝ)-1)^2))
    let G := fun (u B : ℕ) (a : ℕ → ℝ) =>
      ∑ d ∈ D B, ∑ e ∈ D B, a d * a e / ((Nat.lcm (Nat.lcm d e) u).totient:ℝ)
    let F := fun (a : ℕ → ℝ) (B x : ℕ) => ∑ d ∈ (D B).filter (fun d => d ∣ x), a d
    ∀ a b : ℕ → ℝ,
    let A := (N.divisors.card:ℝ) * (∑ d ∈ D R, |a d|)^2 * (∑ e ∈ D T, |b e|)^2
    let J := ∑ x ∈ (Finset.Ico 1 N).filter (fun x => x.Coprime N ∧ m ∣ N-x),
      (F a R x)^2 * (F b T (N-x))^2
    let E := C * G 1 R a * G m T b - J
    (-A ≤ E) ∧ E ≤ A + C * (∑ p ∈ P, G p R a * G (Nat.lcm p m) T b)) := by
  intro N R T m hN he hR hT hm hs hc D P C G F a b
  exact PairedSieve.main (R:=R) (T:=T) hN he hm hs hc a b
