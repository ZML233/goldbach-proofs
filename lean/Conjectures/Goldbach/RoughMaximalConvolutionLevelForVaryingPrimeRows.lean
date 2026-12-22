import Mathlib
import Conjectures.Goldbach.RoughMaximalTripleReflectedRows
import Main
import Conjectures.Goldbach.RoughLargeSieveWithCharacterDependentPrimeTwists

/- Use short logarithmic slices of the prime variable. Each slice has two
   constant rows, one for its left endpoint and one for its variation.
   The sum of the latter rows is controlled by monotonicity in each column.
   Apply primitive character separation to both rows. On large primes use
   the GRH bound for every character. Otherwise combine it at low conductors
   with the hyperbolic conductor sieve above the cutoff. A divisor moment
   and Cauchy-Schwarz restore the weight in the modulus. -/

section
noncomputable section
open Finset
open scoped BigOperators
namespace M3

def L (N : ℕ) := 1 + Real.log N
def P (N : ℕ) := (Icc 2 N).filter Nat.Prime
def F (N : ℕ) (w : ℕ → ℕ → ℂ) (n : ℕ) :=
  ∑ p ∈ P N, if p ∣ n then w p (n/p) else 0
def AP (N Q : ℕ) (a l r : ℕ → ℕ) := ∀ q ∈ Icc 1 Q,
  (a q).Coprime q ∧ 1 ≤ l q ∧ l q ≤ r q ∧ r q ≤ N
def D (a l r : ℕ → ℕ) (f : ℕ → ℂ) (q : ℕ) :=
  (∑ n ∈ (Icc (l q) (r q)).filter (fun n => n ≡ a q [MOD q]), f n) -
  (∑ n ∈ (Icc (l q) (r q)).filter (fun n => n.Coprime q), f n) / (q.totient : ℂ)
def Row (N : ℕ) (w : ℕ → ℕ → ℂ) := ∀ m ∈ Icc 1 N, ∃ V : ℕ → ℝ,
  (∀ p ∈ P N, ‖w p m‖ ≤ 4 ∧ V p ∈ Set.Icc (0 : ℝ) (32*L N)) ∧
  ∀ p ∈ P N, ∀ r ∈ P N, p ≤ r → ‖w p m - w r m‖ ≤ V r - V p
def Supp (N B : ℕ) (w : ℕ → ℕ → ℂ) :=
  ∀ p ∈ P N, ∀ m ∈ Icc 1 N, w p m ≠ 0 → L N ^ B ≤ (p : ℝ) ∧ p*m ≤ N
def ps (Y Z : ℕ) := (Icc Y Z).filter Nat.Prime
def hit (l r : ℕ → ℕ) (q n : ℕ) : ℂ := if l q ≤ n ∧ n ≤ r q then 1 else 0

end M3
end
end

section

end

section
noncomputable section
namespace M3
open Finset DirichletCharacter
open scoped Classical
def ker (a q n : ℕ) : ℂ :=
  (if n ≡ a [MOD q] then 1 else 0) - (if n.Coprime q then 1 else 0) / (q.totient : ℂ)
def pair (a l r : ℕ → ℕ) (q n : ℕ) := hit l r q n * ker (a q) q n
def box (N Y Z : ℕ) (a l r : ℕ → ℕ) (w : ℕ → ℕ → ℂ) (q : ℕ) :=
  ∑ p ∈ ps Y Z, ∑ m ∈ Icc 1 N, w p m * pair a l r q (p*m)
def rect (N Y Z : ℕ) (a l r : ℕ → ℕ) (b : ℕ → ℂ) (q : ℕ) :=
  box N Y Z a l r (fun _ => b) q
def U (N Y Z : ℕ) (l r : ℕ → ℕ) (b : ℕ → ℂ) (q d : ℕ) (i : Fin (PR.k d)) :=
  ∑ p ∈ ps Y Z, ∑ m ∈ Icc 1 N,
    if (p*m).Coprime (q/d) then b m * PR.X d i (p*m) * hit l r q (p*m) else 0
def mass (N Y Z : ℕ) (l r : ℕ → ℕ) (b : ℕ → ℂ) (q d : ℕ) :=
  ∑ i : Fin (PR.k d), ‖U N Y Z l r b q d i‖
def top (N Y Z A : ℕ) (l r : ℕ → ℕ) (b : ℕ → ℂ) (q : ℕ) :=
  (∑ d ∈ q.divisors.filter (A < ·), mass N Y Z l r b q d) / (q.totient : ℝ)

lemma char_eq {q d : ℕ} [NeZero q] [NeZero d] (hd : d ∣ q)
    (i : Fin (PR.k d)) (n : ℕ) :
    changeLevel hd (PR.idx d i).val (n : ZMod q) =
      if n.Coprime (q/d) then PR.X d i n else 0 := by
  simpa [PR.xval] using PR.induce hd (PR.idx d i).val 1 1 n (Nat.coprime_one_left q)

lemma expand_ker {q a : ℕ} [NeZero q] (ha : a.Coprime q) (n : ℕ) :
    ker a q n =
    (∑ d ∈ q.divisors, ∑ i : Fin (PR.k d), star (PR.X d i a) *
      (if n.Coprime (q/d) then PR.X d i n else 0)) / (q.totient : ℂ) := by
  let f (χ : DirichletCharacter ℂ q) := star (χ (a:ℕ)) * χ (n:ℕ)
  have he := PR.separate f (fun d i => star (PR.X d i a) *
      (if n.Coprime (q/d) then PR.X d i n else 0)) (by
    intro d _ hd i
    unfold f
    rw [char_eq hd, char_eq hd, ite_eq_left (ha.coprime_dvd_right (Nat.div_dvd_of_dvd hd))])
  have hp : f 1 = if n.Coprime q then 1 else 0 := by
    unfold f
    rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr ha),star_one,one_mul]
    split
    next h => exact MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr h)
    next h => exact MulChar.map_nonunit _ ((ZMod.isUnit_iff_coprime _ _).not.mpr h)
  rw [eq_sub_of_add_eq' he.symm, hp, sub_div, show ∑ χ, f χ = _ from PR.ortho a n ha]
  have hn : (q.totient:ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  unfold ker
  split_ifs <;> simp [hn]

lemma r_bound {N Y Z q : ℕ} {a l r : ℕ → ℕ} (b : ℕ → ℂ)
    (hq : 1 ≤ q) (ha : (a q).Coprime q) :
    ‖rect N Y Z a l r b q‖ ≤
    (∑ d ∈ q.divisors, mass N Y Z l r b q d) / (q.totient : ℝ) := by
  letI : NeZero q := ⟨by omega⟩
  have he : rect N Y Z a l r b q =
      (∑ d ∈ q.divisors, ∑ i : Fin (PR.k d),
        star (PR.X d i (a q)) * U N Y Z l r b q d i) / (q.totient : ℂ) := by
    unfold rect box pair U
    simp_rw [expand_ker ha, ← mul_div_assoc, ← sum_div, mul_sum]
    rw [sum_comm (s := ps Y Z)]
    simp_rw [sum_comm (s := ps Y Z) (t := q.divisors),
      sum_comm (s := Icc 1 N) (t := q.divisors)]
    congr 1
    refine sum_congr rfl fun d _ => ?_
    simp_rw [sum_comm (s := ps Y Z) (t := (univ : Finset (Fin (PR.k d)))),
      sum_comm (s := Icc 1 N) (t := (univ : Finset (Fin (PR.k d))))]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun p _ => sum_congr rfl fun m _ => ?_
    split <;> ring
  rw [he,norm_div,Complex.norm_natCast]
  refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans (sum_le_sum fun d hd =>
    (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_))) (by positivity)
  letI : NeZero d := ⟨(Nat.pos_of_mem_divisors hd).ne'⟩
  have ht : ‖PR.X d i (a q)‖ = 1 := by
    rw [PR.xval]
    exact (PR.idx d i).val.unit_norm_eq_one
      (ZMod.unitOfCoprime (a q) (ha.coprime_dvd_right (Nat.dvd_of_mem_divisors hd)))
  rw [norm_mul,norm_star,ht,one_mul]
end M3
end
end

section
noncomputable section
namespace M3
open Finset
open scoped Classical

lemma hit_bv (l r : ℕ → ℕ) (q K j : ℕ) :
    ‖hit l r q j / 4‖ + ∑ h ∈ Ico 1 K,
      ‖hit l r q (h+1) / 4 - hit l r q h / 4‖ ≤ 1 := by
  have h1 : ‖hit l r q j / 4‖ ≤ 1/4 := by unfold hit; split <;> norm_num
  have h2 : (∑ h ∈ Ico 1 K, ‖hit l r q (h+1) / 4 - hit l r q h / 4‖) ≤
      ∑ h ∈ Ico 1 K, ((if h = l q - 1 then 1/4 else 0) + (if h = r q then 1/4 else 0) : ℝ) := by
    refine sum_le_sum fun h _ => ?_
    unfold hit
    split_ifs <;> first | omega | norm_num
  rw [sum_add_distrib, sum_ite_eq', sum_ite_eq'] at h2
  split_ifs at h2 <;> linarith

lemma tau_one {n : ℕ} (hn : 1 ≤ n) : 1 ≤ (n.divisors.card : ℝ) := by
  exact_mod_cast show 1 ≤ n.divisors.card from card_pos.mpr
    ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩⟩

def HProp (C : ℝ) := ∀ N Q Y Z A : ℕ, 16 ≤ N → 100 ≤ L N → 1 ≤ Q → Q ≤ N →
  2 ≤ Y → Y ≤ Z → Z ≤ N → 1 ≤ A → ∀ (l r : ℕ → ℕ), (∀ q ∈ Icc 1 Q, r q ≤ N) →
  ∀ b : ℕ → ℂ, (∀ m ∈ Icc 1 N, ‖b m‖ ≤ 32 * L N) →
  (∑ q ∈ Icc 1 Q, top N Y Z A l r b q) ≤
    C * L N ^ 10 * N * (1/(A:ℝ) + 1/Real.sqrt Y + Real.sqrt ((Z : ℝ)/N) + (Q:ℝ)/Real.sqrt N)

theorem high : ∃ C : ℝ, 0 < C ∧ HProp C := by
  obtain ⟨C,hC,h⟩ := Conjectures.Goldbach.RoughHyperbolicHighConductorTotal
  refine ⟨128*C, by positivity, ?_⟩
  intro N Q Y Z A hn hL hq hqn hy hyz hz ha l r hr b hb
  have hl : 0 < L N := by linarith
  let a (p : ℕ) : ℂ := if p.Prime then 1 else 0
  let c (m : ℕ) : ℂ := b m / (32 * (L N : ℂ))
  let u (q d : ℕ) (_ : Fin (PR.k d)) (n : ℕ) := hit l r q n / 4
  specialize h N N Y Z Q A (by omega) (by omega) hyz hz le_rfl hq hqn ha PR.k PR.X (by
    intro d hd
    letI : NeZero d := ⟨by omega⟩
    refine ⟨PR.sep d, fun i => ?_⟩
    simp only [PR.xval]
    obtain ⟨h1,h2,h3,h4,h5,h6,_⟩ := PR.props _ (PR.idx d i).2.1 (PR.idx d i).2.2
    exact ⟨h1,h2,h3,h4,h5,h6⟩) a c (by
      intro p hp
      unfold a
      split
      · rw [norm_one]; exact tau_one (mem_Icc.mp hp).1
      · rw [norm_zero]; positivity) (by
      intro m hm
      refine le_trans ?_ (tau_one (mem_Icc.mp hm).1)
      rw [(show c m = b m / (32 * (L N:ℂ)) from rfl),norm_div,norm_mul,
         Complex.norm_real,Real.norm_eq_abs,abs_of_pos hl]
      norm_num
      exact (div_le_one (by positivity)).mpr (hb m hm)) u (by
      intro q hq' d hd _ i
      refine ⟨fun j _ => hit_bv l r q _ j,fun j hj => ?_⟩
      simp [u, hit, show ¬ j ≤ r q by have := hr q hq'; omega])
  let S (q d : ℕ) (i : Fin (PR.k d)) := ∑ p ∈ Icc Y Z, ∑ m ∈ Icc 1 N,
    if (p*m).Coprime (q/d) then a p * c m * PR.X d i (p*m) * u q d i (p*m) else 0
  have he (q d : ℕ) (i : Fin (PR.k d)) :
      ‖U N Y Z l r b q d i‖ = 128 * L N * ‖S q d i‖ := by
    have et : U N Y Z l r b q d i = (128 * (L N:ℂ)) * S q d i := by
      unfold U S ps
      rw [sum_filter,mul_sum]
      refine sum_congr rfl fun p _ => ?_
      by_cases hp : p.Prime
      · rw [ite_eq_left hp,mul_sum]
        refine sum_congr rfl fun m _ => ?_
        unfold a c u
        rw [ite_eq_left hp]
        have hne : (L N:ℂ) ≠ 0 := by exact_mod_cast hl.ne'
        split <;> field_simp <;> ring
      · simp [a,hp]
    rw [et,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hl]
    norm_num
  unfold top mass
  simp_rw [he,← mul_sum,mul_div_assoc,← mul_sum]
  refine (mul_le_mul_of_nonneg_left h (show 0 ≤ 128 * L N by positivity)).trans ?_
  unfold L
  exact le_of_eq (by ring)
end M3
end
end

section
namespace M3
open Finset
lemma low_big {x y l t C Q : ℝ} (hl : 100 ≤ l) (hc : C ≤ l) (ht : 1 ≤ t)
    (hx : 0 < x) (hy : 0 < y) (hq : 0 < Q) (h : Q * (t^4)^8 ≤ Real.sqrt x)
    (hb : x ≤ y * (t^4)^2) :
    C*l^6*x / Real.sqrt y * Q ≤ 10*l^11*x / t^4 := by
  have hlp : 0 < l := by linarith
  have htp : 0 < t := by linarith
  have sq : Real.sqrt x ≤ Real.sqrt y * t^4 := by
    rw [← Real.sqrt_sq (show 0 ≤ t^4 by positivity), ← Real.sqrt_mul hy.le]
    exact Real.sqrt_le_sqrt hb
  have hq' : Q * t^4 ≤ Real.sqrt y := by
    apply le_of_mul_le_mul_right _ (show 0 < t^4 by positivity)
    rw [mul_assoc, ← pow_two]
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_pow₀ ht)
      (by decide : 2 ≤ 8)) hq.le) (h.trans sq)
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = C*l^6*x*(Q*t^4) := by ring
    _ ≤ l*l^6*x*Real.sqrt y :=
      mul_le_mul (by gcongr) hq' (by positivity) (by positivity)
    _ ≤ _ := by
      rw [show l*l^6 = l^7 by ring]
      have hp := pow_le_pow_right₀ (show 1 ≤ l by linarith) (by decide : 7 ≤ 11)
      gcongr
      nlinarith [show 0 ≤ l^11 by positivity]

lemma small_terms {x y z t Q A : ℝ} (ht : 1 ≤ t) (hx : 0 < x) (_hy : 0 < y)
    (hq : 0 < Q) (ha : t^4 ≤ A) (hz : z ≤ 2*y)
    (h : Q * (t^4)^8 ≤ Real.sqrt x) (hb : y*(t^4)^2 ≤ x) (hp : (t^4)^8 ≤ y) :
    1/A + 1/Real.sqrt y + Real.sqrt (z/x) + Q/Real.sqrt x ≤ 5/t^4 := by
  have ht1 : 1 ≤ t^4 := one_le_pow₀ ht
  have ht0 : 0 < t^4 := by linarith
  have hy' : (t^4)^4 ≤ Real.sqrt y := by
    apply Real.le_sqrt_of_sq_le
    simpa only [← pow_mul, show 4*2=8 by decide] using hp
  have a1 : 1/A ≤ 1/t^4 := one_div_le_one_div_of_le ht0 ha
  have a2 : 1/Real.sqrt y ≤ 1/t^4 :=
    one_div_le_one_div_of_le ht0 ((le_self_pow₀ ht1 (by decide : 4 ≠ 0)).trans hy')
  have a3 : Real.sqrt (z/x) ≤ 2/t^4 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [div_pow,div_le_div_iff₀ hx (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hz (sq_nonneg (t^4))]
  have a4 : Q/Real.sqrt x ≤ 1/t^4 := by
    rw [div_le_div_iff₀ (by positivity) ht0,one_mul]
    exact (mul_le_mul_of_nonneg_left (le_self_pow₀ ht1 (by decide : 8 ≠ 0)) hq.le).trans h
  exact (add_le_add (add_le_add (add_le_add a1 a2) a3) a4).trans (le_of_eq (by ring))

lemma small_combine {x y l t C D A R : ℝ} (hl : 100 ≤ l) (hc : C ≤ l) (hd : D ≤ l)
    (hD : 0 < D) (ht : 1 ≤ t) (hx : 0 < x) (_hy : 0 < y) (ha : 0 < A)
    (ha' : A ≤ 2*t^4) (hp : (t^4)^8 ≤ y) (hr : R ≤ 5/t^4) :
    C*l^6*x/Real.sqrt y*A^2*l^2 + D*l^10*x*R ≤ 10*l^11*x/t^4 := by
  have hlp : 0 < l := by linarith
  have htp : 0 < t := by linarith
  have hy' : (t^4)^4 ≤ Real.sqrt y := by
    apply Real.le_sqrt_of_sq_le
    simpa only [← pow_mul, show 4*2=8 by decide] using hp
  have t4 : 1 ≤ t^4 := one_le_pow₀ ht
  calc
    _ ≤ l*l^6*x/((t^4)^4)*(2*t^4)^2*l^2 + l*l^10*x*(5/t^4) := by
      apply add_le_add
      · gcongr
      · exact (mul_le_mul_of_nonneg_left hr (by positivity)).trans (by gcongr)
    _ = 4*l^9*x/((t^4)^2) + 5*l^11*x/t^4 := by field_simp;ring
    _ ≤ 4*l^11*x/t^4 + 5*l^11*x/t^4 := by
      have eq := le_self_pow₀ t4 (by decide : 2 ≠ 0)
      have hll : 1 ≤ l := by linarith
      gcongr; norm_num
    _ ≤ _ := by
      rw [← add_div]
      gcongr
      nlinarith [show 0 ≤ l^11*x by positivity]

lemma numerical {N Q Y Z G : ℕ} {C D : ℝ} (hL : 100 ≤ L N) (hC : C ≤ L N)
    (hD : D ≤ L N) (hD' : 0 < D) (hG : 20 ≤ G)
    (hn : 16 ≤ N) (hq : 1 ≤ Q) (hy : 2 ≤ Y) (hz : Z ≤ 2*Y)
    (hh : (Q:ℝ)*L N ^ (G*4*8) ≤ Real.sqrt N) (hp : L N ^ (G*4*8) ≤ (Y:ℝ))
    (u v : ℝ) (hu : u ≤ C * L N ^ 6 * N / Real.sqrt Y * Q)
    (hv : u ≤ C * L N ^ 6 * N / Real.sqrt Y * (⌈(L N^G)^4⌉₊:ℝ)^2 * L N^2 + v)
    (hv' : v ≤ D * L N ^ 10 * N * (1/(⌈(L N^G)^4⌉₊:ℝ) + 1/Real.sqrt Y +
      Real.sqrt ((Z : ℝ)/N) + (Q:ℝ)/Real.sqrt N)) : u ≤ (N:ℝ) / (L N^G)^2 := by
  have hl : 1 ≤ L N := by linarith
  have ht : 1 ≤ L N^G := one_le_pow₀ hl
  have ht' : 1 ≤ (L N^G)^4 := one_le_pow₀ ht
  have hn' : 0 < (N:ℝ) := by positivity
  have hy' : 0 < (Y:ℝ) := by positivity
  have hq' : 0 < (Q:ℝ) := by positivity
  simp only [pow_mul] at hh hp
  have ha := Nat.le_ceil ((L N^G)^4)
  refine le_trans (b := 10*L N^11*N/(L N^G)^4) ?_ ?_
  · rcases le_total (N:ℝ) ((Y:ℝ)*((L N^G)^4)^2) with h|h
    · exact hu.trans (low_big hL hC ht hn' hy' hq' hh h)
    · have hb : (⌈(L N^G)^4⌉₊:ℝ) ≤ 2*(L N^G)^4 := by
        linarith [Nat.ceil_lt_add_one (show 0 ≤ (L N^G)^4 by positivity)]
      have he := small_terms ht hn' hy' hq' ha (show (Z:ℝ) ≤ 2*Y by exact_mod_cast hz) hh h hp
      exact hv.trans ((add_le_add le_rfl hv').trans
        (small_combine hL hC hD hD' ht hn' hy' (by linarith) hb hp he))
  · have hg : 10*L N^11 ≤ (L N^G)^2 := by
      calc
        _ ≤ L N*L N^11 := by gcongr; linarith
        _ = L N^12 := by ring
        _ ≤ _ := by rw [←pow_mul]; exact pow_le_pow_right₀ hl (by omega)
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hg hn'.le)
      (by positivity)).trans (le_of_eq (by field_simp))
end M3
end

section
noncomputable section
namespace M3
open Finset
open scoped Classical

private lemma prime_segment {C : ℝ} (hc : 0 < C) (h : TLS.PrimeBlock.Raw C)
    {N q Y Z : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hN : 16 ≤ N) (hq : q ≤ N) (hχ : χ ≠ 1) (hy : 2 ≤ Y) (hz : Z ≤ N)
    (hzy : Z ≤ 2*Y) (l r m : ℕ) :
    ‖∑ p ∈ (ps Y Z).filter (fun p => l ≤ p*m ∧ p*m ≤ r), χ (p:ZMod q)‖ ≤
      (1+54*C) * L N^3 * Real.sqrt Y := by
  have hL : 1 ≤ L N := le_add_of_nonneg_right (Real.log_natCast_nonneg _)
  let T := (ps Y Z).filter (fun p => l ≤ p*m ∧ p*m ≤ r)
  change ‖∑ p ∈ T, χ (p:ZMod q)‖ ≤ _
  rcases T.eq_empty_or_nonempty with hT|hT
  · rw [hT,sum_empty,norm_zero]; positivity
  let u := T.min' hT
  let v := T.max' hT
  obtain ⟨hu,hu'⟩ := mem_filter.mp (show u ∈ T from T.min'_mem hT)
  obtain ⟨hv,hv'⟩ := mem_filter.mp (show v ∈ T from T.max'_mem hT)
  obtain ⟨huY,huZ⟩ := mem_Icc.mp (mem_filter.mp hu).1
  obtain ⟨hvY,hvZ⟩ := mem_Icc.mp (mem_filter.mp hv).1
  have huv : u ≤ v := T.min'_le v (T.max'_mem hT)
  have he : T = (Icc u v).filter Nat.Prime := by
    ext p
    constructor
    · intro hp
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨T.min'_le p hp,T.le_max' p hp⟩,
        (mem_filter.mp (mem_filter.mp hp).1).2⟩
    · intro hp
      obtain ⟨hp,hprime⟩ := mem_filter.mp hp
      obtain ⟨hup,hpv⟩ := mem_Icc.mp hp
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
        ⟨huY.trans hup,hpv.trans hvZ⟩,hprime⟩,
        hu'.1.trans (Nat.mul_le_mul_right m hup),(Nat.mul_le_mul_right m hpv).trans hv'.2⟩
  have hb := h N q χ hN hq hχ 0 u v (hy.trans huY) huv (by omega) (hvZ.trans hz)
  simp only [TLS.PrimeBlock.f,TLS.PrimeBlock.E,neg_zero,zero_mul,Complex.ofReal_zero,
    Complex.exp_zero,mul_one] at hb
  have hG : TLS.PrimeBlock.G N 0 ≤ 3*L N := by
    unfold TLS.PrimeBlock.G L
    rw [Real.log_mul (by positivity) (by positivity),abs_zero,add_zero]
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<3 by norm_num),
      Real.log_natCast_nonneg N]
  have hus : Real.sqrt u ≤ 2*Real.sqrt Y := by
    calc
      _ ≤ Real.sqrt ((4:ℝ)*Y) := Real.sqrt_le_sqrt (by
        exact_mod_cast (show u ≤ 4*Y by omega))
      _ = _ := by rw [Real.sqrt_mul (by norm_num),
        show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]
  have hG0 := TLS.PrimeBlock.one_G hN 0
  rw [he,sum_filter,← Finset.add_sum_Ioc_eq_sum_Icc huv,ite_eq_left (mem_filter.mp hu).2]
  calc
    _ ≤ 1 + C * TLS.PrimeBlock.G N 0 ^3 * Real.sqrt u :=
      (norm_add_le _ _).trans (add_le_add (χ.norm_le_one _) hb)
    _ ≤ L N ^ 3 * Real.sqrt Y + C*(3*L N)^3*(2*Real.sqrt Y) :=
      (add_le_add) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL)
        (Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ Y by omega))))
        (mul_le_mul (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (zero_le_one.trans hG0) hG _) hc.le) hus
          (Real.sqrt_nonneg _) (by positivity))
    _ = _ := by ring

theorem prime_bound : ∃ C : ℝ, 0 < C ∧ ∀ N Q Y Z : ℕ,
    16 ≤ N → 1 ≤ Q → Q ≤ N → 2 ≤ Y → Y ≤ Z → Z ≤ N → Z ≤ 2*Y →
    ∀ l r : ℕ → ℕ, (∀ q ∈ Icc 1 Q, r q ≤ N) →
    ∀ q ∈ Icc 1 Q, ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
    ∀ b : ℕ → ℂ, (∀ m ∈ Icc 1 N, ‖b m‖ ≤ 32 * L N) →
      ‖∑ p ∈ ps Y Z, ∑ m ∈ Icc 1 N, b m * χ ((p*m : ℕ) : ZMod q) * hit l r q (p*m)‖ ≤
        C * L N ^ 6 * N / Real.sqrt Y := by
  obtain ⟨C,hc,hc'⟩ := TLS.PrimeBlock.raw
  refine ⟨32*(1+54*C),by positivity,?_⟩
  intro N Q Y Z hN _ hQN hy _ hz hzy l r hr q hq χ hχ b hb
  obtain ⟨hq1,hqQ⟩ := mem_Icc.mp hq
  have : NeZero q := ⟨by omega⟩
  have hL : 1 ≤ L N := le_add_of_nonneg_right (Real.log_natCast_nonneg _)
  have hy0 : 0 < Y := by omega
  let D := 32 * L N * ((1+54*C) * L N^3 * Real.sqrt Y)
  rw [sum_comm]
  refine (norm_sum_le _ _).trans (le_trans (b :=
    ∑ m ∈ Icc 1 N, if m ≤ N/Y then D else 0) (sum_le_sum ?_) ?_)
  · intro m hm
    by_cases hm' : m ≤ N/Y
    · rw [ite_eq_left hm']
      have he : (∑ p ∈ ps Y Z, b m * χ ((p*m : ℕ) : ZMod q) * hit l r q (p*m)) =
          (b m * χ (m:ZMod q)) *
            ∑ p ∈ (ps Y Z).filter (fun p => l q ≤ p*m ∧ p*m ≤ r q), χ (p:ZMod q) := by
        rw [sum_filter,mul_sum]
        refine sum_congr rfl fun p _ => ?_
        rw [Nat.cast_mul,map_mul,hit]
        split <;> ring
      rw [he,norm_mul,norm_mul]
      exact mul_le_mul ((mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)).trans
        (hb m hm)) (prime_segment hc hc' χ hN (hqQ.trans hQN) hχ hy hz hzy (l q) (r q) m)
        (norm_nonneg _) (by positivity)
    · rw [ite_eq_right hm',sum_eq_zero,norm_zero]
      intro p hp
      have hpy := (mem_Icc.mp (mem_filter.mp hp).1).1
      have hmy : N < m*Y := lt_of_not_ge (fun hh => hm' ((Nat.le_div_iff_mul_le hy0).mpr hh))
      have hpr : r q < p*m := lt_of_le_of_lt (hr q hq) (hmy.trans_le (by
        rw [mul_comm m]; exact Nat.mul_le_mul_right _ hpy))
      simp [hit,not_le.mpr hpr]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hsub : (Icc 1 N).filter (fun m => m ≤ N/Y) ⊆ Icc 1 (N/Y) := by
    intro m hm
    obtain ⟨hm,hm'⟩ := mem_filter.mp hm
    exact mem_Icc.mpr ⟨(mem_Icc.mp hm).1,hm'⟩
  have hcard := card_le_card hsub
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hcard
  have hs : (((Icc 1 N).filter (fun m => m ≤ N/Y)).card:ℝ) ≤ (N:ℝ)/Y :=
    (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast (Nat.le_div_iff_mul_le hy0).mp hcard)
  calc
    _ ≤ (N:ℝ)/Y * D := mul_le_mul_of_nonneg_right hs (by unfold D; positivity)
    _ = 32 * (1+54*C) * L N^4 * N / Real.sqrt Y := by
      unfold D
      field_simp
      rw [Real.sq_sqrt (by positivity)]
    _ ≤ _ := by
      gcongr
      decide

end M3
end
end

section
/- SPDX-License-Identifier: Apache-2.0
   Divisor-moment helpers adapted from PortHarmonicDivisorMoment by pravda-86,
   upstream commit 46be97d24cf9084b5e794722e30265b1b07d3fec.
   Local namespace and omission of the standalone task statement. -/

open Finset Real

namespace M3Harmonic

noncomputable def tau (k : ℕ) : ℝ := (k.divisors.card : ℝ)

theorem tau_nonneg (n : ℕ) : 0 ≤ tau n := Nat.cast_nonneg _

theorem tau_mul_le (a b : ℕ) : tau (a * b) ≤ tau a * tau b := by
  unfold tau
  rw [Nat.divisors_mul]
  exact_mod_cast Finset.card_mul_le

theorem harmonic_le_one_add_log (N : ℕ) :
    ∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (max 1 (N : ℝ)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rcases N with _ | N
    · simp
    · have hN1 : 1 ≤ N + 1 := by omega
      have hNpos : (0 : ℝ) < (N + 1 : ℕ) := by exact_mod_cast hN1
      have hN2pos : (0 : ℝ) < (N + 2 : ℕ) := by positivity
      have hset : Icc 1 (N + 2) = insert (N + 2) (Icc 1 (N + 1)) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      have hnot : N + 2 ∉ Icc 1 (N + 1) := by simp
      rw [hset, Finset.sum_insert hnot]
      have hmax1 : max (1 : ℝ) ((N + 1 : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ) :=
        max_eq_right (by exact_mod_cast hN1)
      have hmax2 : max (1 : ℝ) ((N + 2 : ℕ) : ℝ) = ((N + 2 : ℕ) : ℝ) :=
        max_eq_right (by exact_mod_cast (show 1 ≤ N + 2 by omega))
      rw [hmax1] at ih
      rw [hmax2]
      have hlog_step : (1 : ℝ) / ((N + 2 : ℕ) : ℝ) ≤
          Real.log ((N + 2 : ℕ) : ℝ) - Real.log ((N + 1 : ℕ) : ℝ) := by
        rw [← Real.log_div hN2pos.ne' hNpos.ne']
        have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hN2pos hNpos)
        have h2 : 1 - (((N + 2 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ))⁻¹ =
            1 / ((N + 2 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        linarith
      linarith

theorem sum_dvd_Icc_eq (N : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ Icc 1 N, tau n * f n =
      ∑ d ∈ Icc 1 N, ∑ k ∈ Icc 1 (N / d), f (d * k) := by
  have h1 : ∑ n ∈ Icc 1 N, tau n * f n =
      ∑ n ∈ Icc 1 N, ∑ d ∈ Icc 1 N, if d ∣ n then f n else 0 := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnpos : 0 < n := by simp only [mem_Icc] at hn; omega
    have hNle : n ≤ N := (mem_Icc.1 hn).2
    have hsub : n.divisors = (Icc 1 N).filter (fun d => d ∣ n) := by
      ext d
      simp only [Nat.mem_divisors, mem_filter, mem_Icc, hnpos.ne', and_true, ne_eq,
        not_false_eq_true]
      exact ⟨fun hd => ⟨⟨Nat.pos_of_dvd_of_pos hd hnpos, (Nat.le_of_dvd hnpos hd).trans hNle⟩, hd⟩,
        fun h => h.2⟩
    rw [← Finset.sum_filter, ← hsub, Finset.sum_const, nsmul_eq_mul]
    rfl
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdpos : 0 < d := by simp only [mem_Icc] at hd; omega
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun n _ => n / d) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [mem_filter, mem_Icc] at hn ⊢
    exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hn.2) hdpos, Nat.div_le_div_right hn.1.2⟩
  · intro n₁ hn₁ n₂ hn₂ heq
    simp only [mem_filter] at hn₁ hn₂
    rw [← Nat.mul_div_cancel' hn₁.2, ← Nat.mul_div_cancel' hn₂.2, heq]
  · intro k hk
    simp only [mem_Icc] at hk
    refine ⟨d * k, ?_, Nat.mul_div_cancel_left k hdpos⟩
    simp only [mem_filter, mem_Icc]
    refine ⟨⟨Nat.mul_pos hdpos hk.1, ?_⟩, dvd_mul_right d k⟩
    rw [mul_comm]; exact (Nat.le_div_iff_mul_le hdpos).1 hk.2
  · intro n hn
    simp only [mem_filter] at hn
    rw [Nat.mul_div_cancel' hn.2]

theorem sum_tau_pow_div_le (r N : ℕ) :
    ∑ n ∈ Icc 1 N, tau n ^ r / (n : ℝ) ≤ (1 + Real.log (max 1 (N : ℝ))) ^ (2 ^ r) := by
  induction r generalizing N with
  | zero =>
    simpa only [pow_zero, pow_one] using harmonic_le_one_add_log N
  | succ r ih =>
    have hsplit : ∑ n ∈ Icc 1 N, tau n ^ (r + 1) / (n : ℝ) =
        ∑ n ∈ Icc 1 N, tau n * (tau n ^ r / (n : ℝ)) :=
      Finset.sum_congr rfl fun n _ => by ring
    rw [hsplit, sum_dvd_Icc_eq N (fun n => tau n ^ r / (n : ℝ))]
    calc ∑ d ∈ Icc 1 N, ∑ k ∈ Icc 1 (N / d), tau (d * k) ^ r / ((d * k : ℕ) : ℝ)
        ≤ ∑ d ∈ Icc 1 N, (tau d ^ r / (d : ℝ)) * ∑ k ∈ Icc 1 N, tau k ^ r / (k : ℝ) := by
          refine Finset.sum_le_sum fun d _ => ?_
          rw [Finset.mul_sum]
          have hsub : Icc 1 (N / d) ⊆ Icc 1 N := Finset.Icc_subset_Icc_right (Nat.div_le_self N d)
          refine le_trans (Finset.sum_le_sum fun k _ => ?_)
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ =>
              mul_nonneg (div_nonneg (pow_nonneg (tau_nonneg _) _) (Nat.cast_nonneg _))
                (div_nonneg (pow_nonneg (tau_nonneg _) _) (Nat.cast_nonneg _)))
          have hτ : tau (d * k) ^ r ≤ tau d ^ r * tau k ^ r := by
            rw [← mul_pow]
            exact pow_le_pow_left₀ (tau_nonneg _) (tau_mul_le d k) r
          rw [Nat.cast_mul, show tau d ^ r / (d : ℝ) * (tau k ^ r / (k : ℝ)) =
            (tau d ^ r * tau k ^ r) / ((d : ℝ) * (k : ℝ)) by ring]
          exact div_le_div_of_nonneg_right hτ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      _ = (∑ d ∈ Icc 1 N, tau d ^ r / (d : ℝ)) ^ 2 := by rw [← Finset.sum_mul, sq]
      _ ≤ ((1 + Real.log (max 1 (N : ℝ))) ^ (2 ^ r)) ^ 2 :=
          pow_le_pow_left₀
            (Finset.sum_nonneg fun _ _ => div_nonneg (pow_nonneg (tau_nonneg _) _) (Nat.cast_nonneg _))
            (ih N) 2
      _ = (1 + Real.log (max 1 (N : ℝ))) ^ (2 ^ (r + 1)) := by rw [← pow_mul, pow_succ]

end M3Harmonic
end

section
noncomputable section
namespace M3
open Finset

lemma F_bound {N n : ℕ} {w : ℕ → ℕ → ℂ} (hw : Row N w) (hn : n ∈ Icc 1 N) :
    ‖F N w n‖ ≤ 8 * L N := by
  obtain ⟨hn,hN⟩ := mem_Icc.mp hn
  have hs : (P N).filter (fun p => p ∣ n) ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hp,hpn⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hp).2,hpn,by omega⟩
  have hprod : (2:ℕ)^n.primeFactors.card ≤ N := by
    refine le_trans ?_ ((Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)).trans hN)
    rw [← prod_const]
    exact prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have hlog := Real.log_le_log (by positivity : (0:ℝ) < 2^n.primeFactors.card)
    (show (2:ℝ)^n.primeFactors.card ≤ N by exact_mod_cast hprod)
  rw [Real.log_pow] at hlog
  unfold F
  rw [← sum_filter]
  refine (norm_sum_le _ _).trans (le_trans (sum_le_sum (g:=fun _ => (4:ℝ)) ?_) ?_)
  · intro p hp
    obtain ⟨hp,hpn⟩ := mem_filter.mp hp
    have hpm : n/p ∈ Icc 1 N := mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn hpn)
      (Nat.prime_of_mem_primeFactors (Nat.mem_primeFactors.mpr
        ⟨(mem_filter.mp hp).2,hpn,by omega⟩)).pos,(Nat.div_le_self _ _).trans hN⟩
    obtain ⟨_,h,_⟩ := hw _ hpm
    exact (h p hp).1
  · rw [sum_const,nsmul_eq_mul]
    have hc := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hs)
    unfold L
    nlinarith only [hlog,Real.log_two_gt_d9,hc,Nat.cast_nonneg (α:=ℝ) n.primeFactors.card]

lemma phi_div {q : ℕ} (hq : 1 ≤ q) :
    1 / (q.totient : ℝ) ≤ (q.divisors.card:ℝ)/q := by
  have hφ : 0 < q.totient := Nat.totient_pos.mpr hq
  have hs : q ≤ q.divisors.card * q.totient := calc
    q = ∑ d ∈ q.divisors, d.totient := (Nat.sum_totient q).symm
    _ ≤ ∑ _ ∈ q.divisors, q.totient := sum_le_sum fun d hd =>
      Nat.le_of_dvd hφ (Nat.totient_dvd_of_dvd (Nat.mem_divisors.mp hd).1)
    _ = _ := by simp
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast hs

lemma moment_div (N Q a : ℕ) (hn : 3 ≤ N) (hq : Q ≤ N) :
    (∑ q ∈ Icc 1 Q, (q.divisors.card:ℝ)^a / q) ≤ L N ^ (2^a) := by
  have hh := M3Harmonic.sum_tau_pow_div_le a N
  rw [max_eq_right (by exact_mod_cast (by omega : 1 ≤ N) : (1:ℝ) ≤ N)] at hh
  refine le_trans ?_ hh
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hq)
    (fun q _ _ => by positivity)

theorem phi_sum (N Q : ℕ) (hn : 3 ≤ N) (hq : Q ≤ N) :
    (∑ q ∈ Icc 1 Q, 1 / (q.totient : ℝ)) ≤ L N ^ 2 := by
  have hm := moment_div N Q 1 hn hq
  simp only [pow_one] at hm
  exact le_trans (sum_le_sum fun _ h => phi_div (mem_Icc.mp h).1) hm
end M3
end
end

section
noncomputable section
namespace M3
open Finset DirichletCharacter
open scoped Classical

private lemma lo_count (q : ℕ) [NeZero q] :
    (∑ d ∈ q.divisors, (PR.k d : ℝ)) ≤ q.totient := by
  have he := PR.separate (v := q) (fun _ => 1) (fun _ _ => 1) (fun _ _ _ _ => rfl)
  have hφ : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card,card_eq_totient_of_hasEnoughRootsOfUnity]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,hφ] at he
  have he' : q.totient = 1 + ∑ d ∈ q.divisors, PR.k d := by exact_mod_cast he
  exact_mod_cast show (∑ d ∈ q.divisors, PR.k d) ≤ q.totient by omega

private lemma lo_count_cut (q A : ℕ) :
    (∑ d ∈ q.divisors.filter (fun d => ¬ A < d), (PR.k d : ℝ)) ≤ (A:ℝ)^2 := by
  have hsub : q.divisors.filter (fun d => ¬ A < d) ⊆ Icc 1 A := by
    intro d hd
    obtain ⟨hd,hA⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,not_lt.mp hA⟩
  calc
    _ ≤ ∑ d ∈ Icc 1 A, (PR.k d : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ ∑ _ ∈ Icc 1 A, (A:ℝ) := by
      refine sum_le_sum fun d hd => ?_
      obtain ⟨hd,hd'⟩ := mem_Icc.mp hd
      have : NeZero d := ⟨by omega⟩
      exact_mod_cast (PR.kl d).trans hd'
    _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,sq]

theorem low : ∃ C : ℝ, 0 < C ∧ ∀ N Q Y Z A : ℕ, 16 ≤ N → 100 ≤ L N →
    1 ≤ Q → Q ≤ N → 2 ≤ Y → Y ≤ Z → Z ≤ N → Z ≤ 2*Y → 1 ≤ A →
    ∀ (a l r : ℕ → ℕ), AP N Q a l r → ∀ b : ℕ → ℂ,
    (∀ m ∈ Icc 1 N, ‖b m‖ ≤ 32*L N) →
    (∑ q ∈ Icc 1 Q, ‖rect N Y Z a l r b q‖) ≤ C * L N ^ 6 * N / Real.sqrt Y * Q ∧
    (∑ q ∈ Icc 1 Q, ‖rect N Y Z a l r b q‖) ≤ C * L N ^ 6 * N / Real.sqrt Y *
      (A:ℝ)^2 * L N^2 + ∑ q ∈ Icc 1 Q, top N Y Z A l r b q := by
  obtain ⟨C,hc,hp⟩ := prime_bound
  refine ⟨C,hc,?_⟩
  intro N Q Y Z A hN hL hQ hQN hy hyz hz hzy _ a l r ha b hb
  specialize hp N Q Y Z hN hQ hQN hy hyz hz hzy l r (fun q hq => (ha q hq).2.2.2)
  let B := C * L N ^ 6 * N / Real.sqrt Y
  have hB : 0 ≤ B := by unfold B; positivity
  have hm (q : ℕ) (hq : q ∈ Icc 1 Q) (T : Finset ℕ) (ht : T ⊆ q.divisors) :
      (∑ d ∈ T, mass N Y Z l r b q d) ≤ B * ∑ d ∈ T, (PR.k d : ℝ) := by
    have : NeZero q := ⟨by have := (mem_Icc.mp hq).1; omega⟩
    rw [mul_sum]
    refine sum_le_sum fun d hd => ?_
    have : NeZero d := ⟨(Nat.pos_of_mem_divisors (ht hd)).ne'⟩
    have hdq := Nat.dvd_of_mem_divisors (ht hd)
    calc
      _ ≤ ∑ _ : Fin (PR.k d), B := by
        refine sum_le_sum fun i _ => ?_
        have hn : changeLevel hdq (PR.idx d i).val ≠ 1 := by
          rw [ne_eq,changeLevel_eq_one_iff]
          exact (PR.idx d i).2.2
        have he : U N Y Z l r b q d i =
            ∑ p ∈ ps Y Z, ∑ m ∈ Icc 1 N,
              b m * changeLevel hdq (PR.idx d i).val ((p*m:ℕ) : ZMod q) * hit l r q (p*m) := by
          unfold U
          refine sum_congr rfl fun p _ => sum_congr rfl fun m _ => ?_
          rw [char_eq hdq]
          split <;> simp
        rw [he]
        exact hp q hq _ hn b hb
      _ = _ := by rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,mul_comm]
  constructor
  · refine le_trans (b := ∑ _ ∈ Icc 1 Q, B) (sum_le_sum ?_) ?_
    · intro q hq
      have hq1 := (mem_Icc.mp hq).1
      have : NeZero q := ⟨by omega⟩
      have hφ : 0 < q.totient := Nat.totient_pos.mpr hq1
      refine (r_bound b hq1 (ha q hq).1).trans ((div_le_iff₀ (by positivity)).mpr ?_)
      exact (hm q hq _ (Subset.refl _)).trans (mul_le_mul_of_nonneg_left (lo_count q) hB)
    · rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,mul_comm]
  · refine le_trans (b :=
        ∑ q ∈ Icc 1 Q, (B * (A:ℝ)^2 * (1 / (q.totient:ℝ)) + top N Y Z A l r b q))
      (sum_le_sum ?_) ?_
    · intro q hq
      refine (r_bound b (mem_Icc.mp hq).1 (ha q hq).1).trans ?_
      rw [← sum_filter_add_sum_filter_not q.divisors (fun d => A < d),add_div,add_comm,
        mul_one_div]
      refine add_le_add_left (div_le_div_of_nonneg_right ?_ (by positivity)) _
      exact (hm q hq _ (filter_subset _ _)).trans
        (mul_le_mul_of_nonneg_left (lo_count_cut q A) hB)
    · rw [sum_add_distrib,← mul_sum]
      exact add_le_add_left
        (mul_le_mul_of_nonneg_left (phi_sum N Q (by omega) hQN) (by positivity)) _

end M3
end
end

section
noncomputable section
namespace M3
open Finset

def T (N B : ℕ) := (P N).filter fun p : ℕ => L N ^ B ≤ (p:ℝ)

structure Slices (N B G : ℕ) (w : ℕ → ℕ → ℂ) where
  s : Finset ℕ
  tag : ℕ → ℕ
  Y : ℕ → ℕ
  Z : ℕ → ℕ
  b : ℕ → ℕ → ℂ
  v : ℕ → ℕ → ℝ
  cover : ∀ p ∈ T N B, tag p ∈ s
  slice : ∀ i ∈ s, (T N B).filter (fun p => tag p = i) = ps (Y i) (Z i)
  card : (s.card:ℝ) ≤ 2 * L N ^ (G+1)
  bounds : ∀ i ∈ s, 2 ≤ Y i ∧ Y i ≤ Z i ∧ Z i ≤ N ∧ L N ^ B ≤ (Y i:ℝ) ∧ Z i ≤ 2*Y i
  bound : ∀ i ∈ s, ∀ m ∈ Icc 1 N, ‖b i m‖ ≤ 4 ∧ 0 ≤ v i m ∧ v i m ≤ 32*L N
  diff : ∀ i ∈ s, ∀ p ∈ ps (Y i) (Z i), ∀ m ∈ Icc 1 N, p*m ≤ N → ‖w p m - b i m‖ ≤ v i m
  loss : (∑ i ∈ s, ((ps (Y i) (Z i)).card:ℝ) * ∑ m ∈ Icc 1 N, v i m) ≤
    1000*(N:ℝ)*L N^2/L N^G

end M3
end
end

section
noncomputable section
namespace M3
open Finset

lemma D_pair {N Q : ℕ} {a l r : ℕ → ℕ} (hap : AP N Q a l r) (f : ℕ → ℂ)
    (q : ℕ) (hq : q ∈ Icc 1 Q) :
    D a l r f q = ∑ n ∈ Icc 1 N, f n * pair a l r q n := by
  obtain ⟨_,h1,_,h2⟩ := hap q hq
  have hi : (Icc 1 N).filter (fun n => l q ≤ n ∧ n ≤ r q) = Icc (l q) (r q) := by
    ext n
    simp only [mem_filter,mem_Icc]
    omega
  unfold D
  rw [← hi]
  simp only [sum_filter,sum_div,← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  unfold pair hit ker
  split_ifs <;> simp [div_eq_mul_inv]
  ring

private lemma switch_prime {N B p : ℕ} {w : ℕ → ℕ → ℂ} (hw : Supp N B w)
    (hp : p ∈ P N) (g : ℕ → ℂ) :
    (∑ n ∈ Icc 1 N, (if p ∣ n then w p (n/p) else 0) * g n) =
      ∑ m ∈ Icc 1 N, w p m * g (p*m) := by
  have hp0 := (mem_filter.mp hp).2.pos
  simp only [ite_mul,zero_mul,← sum_filter]
  let U := (Icc 1 N).filter (fun m => p*m ≤ N)
  calc
    _ = ∑ m ∈ U, w p m * g (p*m) := by
      refine sum_bij (fun n _ => n / p) ?_ ?_ ?_ ?_
      · intro n hn
        obtain ⟨hn,hd⟩ := mem_filter.mp hn
        obtain ⟨hn,hn'⟩ := mem_Icc.mp hn
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn hd) hp0,
          (Nat.div_le_self _ _).trans hn'⟩,(Nat.mul_div_cancel' hd).le.trans hn'⟩
      · intro n hn m hm he
        exact (Nat.mul_div_cancel' (mem_filter.mp hn).2).symm.trans
          ((congrArg (p*·) he).trans (Nat.mul_div_cancel' (mem_filter.mp hm).2))
      · intro m hm
        obtain ⟨hm,hm'⟩ := mem_filter.mp hm
        exact ⟨p*m,mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp0 (mem_Icc.mp hm).1,hm'⟩,
          dvd_mul_right _ _⟩,Nat.mul_div_cancel_left _ hp0⟩
      · intro n hn
        rw [Nat.mul_div_cancel' (mem_filter.mp hn).2]
    _ = _ := by
      refine sum_subset (filter_subset _ _) ?_
      intro m hm hn
      have he : w p m = 0 := by
        by_contra h
        exact hn (mem_filter.mpr ⟨hm,(hw p hp m hm h).2⟩)
      rw [he,zero_mul]

theorem glue {N Q B G : ℕ} {w : ℕ → ℕ → ℂ} {a l r : ℕ → ℕ}
    (S : Slices N B G w) (hw : Supp N B w) (hap : AP N Q a l r)
    (q : ℕ) (hq : q ∈ Icc 1 Q) :
    D a l r (F N w) q = ∑ i ∈ S.s, box N (S.Y i) (S.Z i) a l r w q := by
  rw [D_pair hap _ q hq]
  simp only [F,sum_mul]
  rw [sum_comm]
  let g (p : ℕ) := ∑ m ∈ Icc 1 N, w p m * pair a l r q (p*m)
  calc
    _ = ∑ p ∈ P N, g p := sum_congr rfl fun _ hp => switch_prime hw hp _
    _ = ∑ p ∈ T N B, g p := by
      symm
      refine sum_subset (filter_subset _ _) ?_
      intro p hp hn
      refine sum_eq_zero fun m hm => ?_
      have he : w p m = 0 := by
        by_contra h
        exact hn (mem_filter.mpr ⟨hp,(hw p hp m hm h).1⟩)
      rw [he,zero_mul]
    _ = _ := by
      rw [← sum_fiberwise_of_maps_to S.cover g]
      exact sum_congr rfl fun i hi => by rw [S.slice i hi];rfl
end M3
end
end

section
noncomputable section
namespace M3
open Finset

private lemma cap {N q l r a : ℕ} (hr : r ≤ N) (hq : q ≤ N) :
    ((Icc l r).filter (fun n => n ≡ a [MOD q])).card * q.totient ≤ 2*N := by
  have hc : ((Icc l r).filter (fun n => n ≡ a [MOD q])).card ≤ N/q+1 := by
    rw [← card_range (N/q+1)]
    refine card_le_card_of_injOn (fun n => n/q) ?_ ?_
    · intro n hn
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
        ((mem_Icc.mp (mem_filter.mp hn).1).2.trans hr)))
    · intro n hn m hm he
      have hnm : n % q = m % q := (mem_filter.mp hn).2.trans (mem_filter.mp hm).2.symm
      change n/q = m/q at he
      exact (Nat.mod_add_div n q).symm.trans (by rw [hnm,he,Nat.mod_add_div])
  refine (Nat.mul_le_mul hc (Nat.totient_le q)).trans ?_
  rw [add_mul,one_mul]
  have := Nat.div_mul_le_self N q
  omega

private lemma d_limit {N Q q : ℕ} {w : ℕ → ℕ → ℂ} {a l r : ℕ → ℕ}
    (hl : 100 ≤ L N) (hq : q ∈ Icc 1 Q) (hqN : Q ≤ N)
    (hw : Row N w) (ha : AP N Q a l r) :
    ‖D a l r (F N w) q‖ ≤ 24 * L N * N * ((q.divisors.card : ℝ)/q) := by
  obtain ⟨_,hlq,_,hrq⟩ := ha _ hq
  obtain ⟨hp,hqq⟩ := mem_Icc.mp hq
  have hL : 0 < L N := by linarith
  have hp' : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hp)
  have hs {s : Finset ℕ} (h : s ⊆ Icc (l q) (r q)) :
      ‖∑ n ∈ s, F N w n‖ ≤ 8 * L N * (s.card : ℝ) := by
    refine (norm_sum_le _ _).trans (le_trans (sum_le_sum (g:=fun _ => 8 * L N) ?_) ?_)
    · exact fun n hn => F_bound hw ((Icc_subset_Icc hlq hrq) (h hn))
    · rw [sum_const,nsmul_eq_mul,mul_comm]
  let U := (Icc (l q) (r q)).filter (fun n => n ≡ a q [MOD q])
  let V := (Icc (l q) (r q)).filter (fun n => n.Coprime q)
  have hu : (U.card : ℝ) * q.totient ≤ 2*N := by
    exact_mod_cast (cap (a:=a q) (l:=l q) hrq (hqq.trans hqN))
  have hv : (V.card : ℝ) ≤ N := by
    have hv' : V ⊆ Icc 1 N := Subset.trans (filter_subset _ _) (Icc_subset_Icc hlq hrq)
    exact_mod_cast (show V.card ≤ N from (card_le_card hv').trans (by simp))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (phi_div hp) (by positivity : (0:ℝ) ≤ 24*L N*N))
  unfold D
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div,show ‖(q.totient : ℂ)‖ = (q.totient:ℝ) by simp]
  refine (add_le_add (hs (s:=U) (filter_subset _ _))
    (div_le_div_of_nonneg_right (hs (s:=V) (filter_subset _ _)) hp'.le)).trans ?_
  rw [← mul_div_assoc,mul_one,le_div_iff₀ hp',add_mul,div_mul_cancel₀ _ hp'.ne']
  linarith only [mul_le_mul_of_nonneg_left hu hL.le,mul_le_mul_of_nonneg_left hv hL.le]

lemma weighted_limit {N Q : ℕ} {w : ℕ → ℕ → ℂ} {a l r : ℕ → ℕ} (h : ℕ)
    (hl : 100 ≤ L N) (hn : 3 ≤ N) (hqN : Q ≤ N)
    (hw : Row N w) (ha : AP N Q a l r) :
    (∑ q ∈ Icc 1 Q, (q.divisors.card : ℝ)^(2*h) * ‖D a l r (F N w) q‖) ≤
      24 * L N * N * L N ^ (2^(2*h+1)) := by
  have hL : 0 < L N := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (moment_div N Q (2*h+1) hn hqN)
    (by positivity : (0:ℝ) ≤ 24 * L N * N))
  rw [mul_sum]
  refine sum_le_sum fun q hq => ?_
  refine (mul_le_mul_of_nonneg_left (d_limit hl hq hqN hw ha) (by positivity :
    (0:ℝ) ≤ (q.divisors.card:ℝ)^(2*h))).trans_eq ?_
  rw [pow_succ];ring
end M3
end
end

section
namespace M3
open Finset

private lemma absorb_weight (x y : ℝ) (A B : ℕ) (hy : 100 ≤ y) :
    x / y^(2*A + B + 2) * (24*y*x*y^B) ≤ (x/y^A)^2 := by
  have hy' : 0 < y := by linarith
  rw [pow_add,pow_add,Nat.mul_comm 2 A,pow_mul]
  calc
    _ = (x/y^A)^2 * (24/y) := by field_simp
    _ ≤ _ := mul_le_of_le_one_right (sq_nonneg _) ((div_le_one hy').mpr (by linarith))

theorem weights (A h : ℕ) : ∃ E : ℕ, ∀ N Q : ℕ, 100 ≤ L N → 3 ≤ N → 1 ≤ Q → Q ≤ N →
    ∀ w a l r, Row N w → AP N Q a l r →
    (∑ q ∈ Icc 1 Q, ‖D a l r (F N w) q‖) ≤ N / L N ^ E →
    (∑ q ∈ Icc 1 Q, (q.divisors.card : ℝ)^h * ‖D a l r (F N w) q‖) ≤ N / L N ^ A := by
  refine ⟨2*A + 2^(2*h+1) + 2,?_⟩
  intro N Q hl hn _ hq w a l r hw ha hu
  have hp : 0 < L N := by linarith
  apply le_of_sq_le_sq _ (by positivity)
  refine le_trans ?_ (absorb_weight (N:ℝ) (L N) A (2^(2*h+1)) hl)
  refine le_trans ?_ (mul_le_mul hu (weighted_limit h hl hn hq hw ha)
    (sum_nonneg fun _ _ => by positivity) (by positivity))
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => norm_nonneg _)
    (fun _ _ => by positivity)
  intro q _
  rw [Nat.mul_comm 2 h,pow_mul]
  exact le_of_eq (by ring)
end M3
end

section
noncomputable section
namespace M3
open Finset

lemma end_cost {x y : ℝ} (E G : ℕ) (he : G = E+20) (hx : 0 ≤ x) (hy : 100 ≤ y) :
    2*y^(G+1)*(x/(y^G)^2+x/(y^G)^2) + 2*(1000*x*y^2/y^G)*y^2 ≤ x/y^E := by
  have hy' : 0 < y := by linarith
  have hp : 1 ≤ y := by linarith
  have h : 4*y+2000*y^4 ≤ y^20 := by
    calc
      _ ≤ 2004*y^4 := by linarith [le_self_pow₀ hp (by decide : 4 ≠ 0)]
      _ ≤ y^2*y^4 := by gcongr; nlinarith
      _ = y^6 := by ring
      _ ≤ _ := pow_le_pow_right₀ hp (by decide)
  rw [pow_succ]
  calc
    _ = x/y^G*(4*y+2000*y^4) := by field_simp;ring
    _ ≤ x/y^G*y^20 := by gcongr
    _ = x/y^E := by rw [he,pow_add];field_simp

def RectOK (N Q G : ℕ) (a l r : ℕ → ℕ) :=
  ∀ Y Z : ℕ, 2 ≤ Y → Y ≤ Z → Z ≤ N → L N ^ (G*4*8) ≤ (Y:ℝ) → Z ≤ 2*Y →
  ∀ b : ℕ → ℂ, (∀ m ∈ Icc 1 N, ‖b m‖ ≤ 32 * L N) →
    (∑ q ∈ Icc 1 Q, ‖rect N Y Z a l r b q‖) ≤ (N:ℝ) / (L N^G)^2

lemma combine {N Q G E : ℕ} {w : ℕ → ℕ → ℂ} {a l r : ℕ → ℕ}
    (S : Slices N (G*4*8) G w) (hw : Supp N (G*4*8) w) (hap : AP N Q a l r)
    (he : G = E+20) (hl : 100 ≤ L N) (hn : 3 ≤ N) (hq : Q ≤ N)
    (hr : RectOK N Q G a l r)
    (hb : ∀ q ∈ Icc 1 Q, ∀ i ∈ S.s,
      ‖box N (S.Y i) (S.Z i) a l r w q‖ ≤ ‖rect N (S.Y i) (S.Z i) a l r (S.b i) q‖ +
        ‖rect N (S.Y i) (S.Z i) a l r (fun m => (S.v i m : ℂ)) q‖ +
        2 * (((ps (S.Y i) (S.Z i)).card:ℝ) * ∑ m ∈ Icc 1 N, S.v i m) * (1 / (q.totient:ℝ))) :
    (∑ q ∈ Icc 1 Q, ‖D a l r (F N w) q‖) ≤ N / L N ^ E := by
  have hp : 0 < L N := by linarith
  let t := (N:ℝ) / (L N^G)^2
  let v (i : ℕ) := ((ps (S.Y i) (S.Z i)).card:ℝ) * ∑ m ∈ Icc 1 N, S.v i m
  have one (i : ℕ) (hi : i ∈ S.s) :
      (∑ q ∈ Icc 1 Q, ‖box N (S.Y i) (S.Z i) a l r w q‖) ≤
        (t+t) + 2 * v i * L N ^ 2 := by
    have ⟨hy,hyz,hz,hu,hzy⟩ := S.bounds i hi
    have h := hr _ _ hy hyz hz hu hzy
    refine (sum_le_sum fun q hq => hb q hq i hi).trans ?_
    rw [sum_add_distrib,sum_add_distrib,← mul_sum]
    refine add_le_add (add_le_add (h _ fun m hm => ?_) (h _ fun m hm => ?_))
      (mul_le_mul_of_nonneg_left (phi_sum N Q hn hq) ?_)
    · exact (S.bound i hi m hm).1.trans (by linarith)
    · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (S.bound i hi m hm).2.1]
      exact (S.bound i hi m hm).2.2
    · have hv := sum_nonneg (s := Icc 1 N) (fun m hm => (S.bound i hi m hm).2.1)
      positivity
  refine (sum_le_sum (fun q hq => (congrArg norm (glue S hw hap q hq)).le.trans
    (norm_sum_le _ _))).trans ?_
  rw [sum_comm]
  refine (sum_le_sum one).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,←sum_mul,← mul_sum]
  exact (add_le_add (mul_le_mul_of_nonneg_right S.card (by unfold t;positivity))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left S.loss (by norm_num)) (sq_nonneg _))).trans
      (end_cost E G he (by positivity) hl)
end M3
end
end

section
noncomputable section
namespace M3
open Finset

private lemma kernel_cost (a q n : ℕ) (d : ℂ) (v : ℝ) (hv : 0 ≤ v) (hd : ‖d‖ ≤ v) :
    ‖d * ker a q n‖ ≤ ((v:ℂ) * ker a q n).re + 2*v*(1/(q.totient:ℝ)) := by
  have h0 : 0 ≤ 1/(q.totient:ℝ) := by positivity
  have hm := mul_nonneg hv h0
  unfold ker
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg d)).trans ?_
  refine (mul_le_mul_of_nonneg_right hd (by positivity)).trans ?_
  rw [norm_div,Complex.norm_natCast]
  split_ifs <;> simp only [Complex.norm_real,norm_one,norm_zero,zero_div,sub_zero,zero_sub,mul_sub,
    mul_zero,mul_one,Complex.sub_re,Complex.ofReal_re,Complex.zero_re,mul_neg,Complex.neg_re,
    ← Complex.ofReal_natCast,← Complex.ofReal_one,← Complex.ofReal_div,← Complex.ofReal_mul,
    Complex.ofReal_re] <;> linarith only [hm]

private lemma pair_cost {N Q B G : ℕ} {w : ℕ → ℕ → ℂ} {a l r : ℕ → ℕ}
    (S : Slices N B G w) (hap : AP N Q a l r) (q : ℕ) (hq : q ∈ Icc 1 Q)
    (i : ℕ) (hi : i ∈ S.s) (p : ℕ) (hp : p ∈ ps (S.Y i) (S.Z i))
    (m : ℕ) (hm : m ∈ Icc 1 N) :
    ‖(w p m - S.b i m) * pair a l r q (p*m)‖ ≤
      ((S.v i m:ℂ) * pair a l r q (p*m)).re + 2*S.v i m*(1/(q.totient:ℝ)) := by
  have hv := (S.bound i hi m hm).2.1
  unfold pair hit
  split
  · rename_i h
    rw [one_mul]
    exact kernel_cost _ _ _ _ _ hv (S.diff i hi p hp m hm (h.2.trans (hap _ hq).2.2.2))
  · rw [zero_mul,mul_zero,mul_zero,norm_zero,Complex.zero_re,zero_add]
    positivity

theorem box_err {N Q B G : ℕ} {w : ℕ → ℕ → ℂ} {a l r : ℕ → ℕ}
    (S : Slices N B G w) (hap : AP N Q a l r) (q : ℕ) (hq : q ∈ Icc 1 Q)
    (i : ℕ) (hi : i ∈ S.s) :
    ‖box N (S.Y i) (S.Z i) a l r w q‖ ≤
      ‖rect N (S.Y i) (S.Z i) a l r (S.b i) q‖ +
      ‖rect N (S.Y i) (S.Z i) a l r (fun m => (S.v i m : ℂ)) q‖ +
      2 * (((ps (S.Y i) (S.Z i)).card:ℝ) * ∑ m ∈ Icc 1 N, S.v i m) * (1 / (q.totient:ℝ)) := by
  let U := ps (S.Y i) (S.Z i)
  let c := rect N (S.Y i) (S.Z i) a l r (S.b i) q
  let t := rect N (S.Y i) (S.Z i) a l r (fun m => (S.v i m : ℂ)) q
  have he : box N (S.Y i) (S.Z i) a l r w q =
      c + ∑ p ∈ U, ∑ m ∈ Icc 1 N, (w p m - S.b i m)*pair a l r q (p*m) := by
    simp only [c,rect,box,U,sub_mul,sum_sub_distrib,add_sub_cancel]
  rw [he,add_assoc]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  refine (norm_sum_le _ _).trans (le_trans
    (sum_le_sum fun p hp => (norm_sum_le _ _).trans (sum_le_sum (pair_cost S hap q hq i hi p hp))) ?_)
  refine le_trans ?_ (add_le_add (Complex.re_le_norm t) le_rfl)
  simp only [sum_add_distrib,← sum_mul,← mul_sum, sum_const,nsmul_eq_mul,
    t,rect,box,U,Complex.re_sum]
  exact le_of_eq (by ring)
end M3
end
end

section
-- Adapted the logarithmic partition from Conjectures.Goldbach.RoughLowRankConvolutionLevel.
noncomputable section
namespace M3.Sl
open Finset Real
variable {N B G i j p r a b : ℕ}

def tag (N G p : ℕ) := ⌊log p * L N^G⌋₊
def tags (N B G : ℕ) := (T N B).image (tag N G)
def slice (N B G i : ℕ) := (T N B).filter fun p => tag N G p = i
def Y (N B G i : ℕ) := if h : (slice N B G i).Nonempty then (slice N B G i).min' h else 0
def Z (N B G i : ℕ) := if h : (slice N B G i).Nonempty then (slice N B G i).max' h else 0

lemma memT : p ∈ T N B ↔ 2 ≤ p ∧ p ≤ N ∧ p.Prime ∧ L N^B ≤ (p:ℝ) := by
  simp only [T,P,mem_filter,mem_Icc]
  tauto

lemma tag_mono (N G : ℕ) (hp : 1 ≤ p) (hr : p ≤ r) : tag N G p ≤ tag N G r := by
  have h : 0 < L N := by unfold L; linarith [log_natCast_nonneg N]
  exact Nat.floor_mono (mul_le_mul_of_nonneg_right
    (log_le_log (by positivity) (Nat.cast_le.mpr hr)) (by positivity))

lemma tags_small (hl : 100 ≤ L N) (B G : ℕ) : ((tags N B G).card:ℝ) ≤ 2 * L N ^ (G+1) := by
  have hs : tags N B G ⊆ range (tag N G N + 1) := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    have hh := memT.mp hp
    exact mem_range.mpr (Nat.lt_succ_of_le (tag_mono N G (by omega : 1 ≤ p) hh.2.1))
  refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
  rw [card_range,Nat.cast_add_one]
  have h₀ : 0 ≤ L N^G := pow_nonneg (by linarith) _
  have hf : (tag N G N:ℝ) ≤ log N * L N^G :=
    Nat.floor_le (mul_nonneg (log_natCast_nonneg _) h₀)
  have h₁ : 1 ≤ L N ^ (G+1) := one_le_pow₀ (by linarith)
  have h₂ := mul_le_mul_of_nonneg_right (show log N ≤ L N by unfold L; linarith) h₀
  rw [pow_succ] at h₁ ⊢
  linarith

set_option maxHeartbeats 1200000 in
lemma small_width (hl : 100 ≤ L N) (hg : 1 ≤ G) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (he : tag N G a = tag N G b) :
    ((b:ℝ)-a)*L N^G ≤ b ∧ (b:ℝ) ≤ 2*a := by
  have hsc : 2 ≤ L N^G :=
    (show 2 ≤ L N by linarith).trans (le_self_pow₀ (by linarith) (by omega : G ≠ 0))
  have h : log b * L N^G ≤ log a * L N^G + 1 := by
    have hf : (tag N G a:ℝ) ≤ log a * L N^G :=
      Nat.floor_le (mul_nonneg (log_natCast_nonneg _) (by linarith))
    have h' : log b * L N^G < (tag N G b:ℝ) + 1 := Nat.lt_floor_add_one _
    rw [← he] at h'
    linarith
  have hv := log_le_sub_one_of_pos (by positivity : (0:ℝ) < a / (b:ℝ))
  rw [log_div (by positivity) (by positivity)] at hv
  have hd := mul_le_mul_of_nonneg_right hv (show 0 ≤ L N^G by linarith)
  have hb' : (0:ℝ) < b := by positivity
  have ht : (1 - (a:ℝ)/b)*L N^G ≤ 1 := by linarith
  field_simp at ht
  refine ⟨by linarith,?_⟩
  by_cases hl' : (b:ℝ) ≤ a
  · linarith [Nat.cast_nonneg (α:=ℝ) a]
  nlinarith

lemma edges (hi : i ∈ tags N B G) : Y N B G i ∈ slice N B G i ∧ Z N B G i ∈ slice N B G i ∧
    ∀ p ∈ slice N B G i, Y N B G i ≤ p ∧ p ≤ Z N B G i := by
  have hs : (slice N B G i).Nonempty := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    exact ⟨p,mem_filter.mpr ⟨hp,rfl⟩⟩
  simp only [Y,Z,dite_eq_left hs]
  exact ⟨min'_mem _ hs,max'_mem _ hs,fun p hp => ⟨min'_le _ _ hp,le_max' _ _ hp⟩⟩

lemma inP (hp : p ∈ slice N B G i) : p ∈ P N := (mem_filter.mp (mem_filter.mp hp).1).1

lemma slice_lt (hp : p ∈ slice N B G i) (hr : r ∈ slice N B G j) (h : i < j) : p < r := by
  by_contra! h'
  have hm := (memT.mp (mem_filter.mp hr).1).1
  have hv := tag_mono N G (by omega : 1 ≤ r) h'
  rw [(mem_filter.mp hp).2,(mem_filter.mp hr).2] at hv
  omega

lemma slice_eq (hi : i ∈ tags N B G) : slice N B G i = ps (Y N B G i) (Z N B G i) := by
  obtain ⟨hy,hz,he⟩ := edges hi
  obtain ⟨hy₁,hy₂⟩ := mem_filter.mp hy
  obtain ⟨hz₁,hz₂⟩ := mem_filter.mp hz
  obtain ⟨hy₀,-,-,hyt⟩ := memT.mp hy₁
  have hzn := (memT.mp hz₁).2.1
  ext p
  constructor
  · intro hp
    exact mem_filter.mpr ⟨mem_Icc.mpr (he p hp), (mem_filter.mp (inP hp)).2⟩
  intro hp
  obtain ⟨h,hp'⟩ := mem_filter.mp hp
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp h
  refine mem_filter.mpr ⟨memT.mpr ⟨hy₀.trans h₁,h₂.trans hzn,hp',hyt.trans (Nat.cast_le.mpr h₁)⟩,?_⟩
  exact le_antisymm ((tag_mono N G (by omega : 1 ≤ p) h₂).trans hz₂.le)
    (hy₂.ge.trans (tag_mono N G (by omega) h₁))

lemma bounds (hl : 100 ≤ L N) (hg : 1 ≤ G) (hi : i ∈ tags N B G) :
    2 ≤ Y N B G i ∧ Y N B G i ≤ Z N B G i ∧ Z N B G i ≤ N ∧
      L N ^ B ≤ (Y N B G i:ℝ) ∧ Z N B G i ≤ 2 * Y N B G i := by
  obtain ⟨hy,hz,he⟩ := edges hi
  obtain ⟨hy₁,hy₂⟩ := mem_filter.mp hy
  obtain ⟨hz₁,hz₂⟩ := mem_filter.mp hz
  obtain ⟨hy₀,-,-,hyt⟩ := memT.mp hy₁
  obtain ⟨hz₀,hzn,-,-⟩ := memT.mp hz₁
  refine ⟨hy₀,(he _ hy).2,hzn,hyt,?_⟩
  have h := (small_width hl hg (by omega) (by omega) (hy₂.trans hz₂.symm)).2
  exact_mod_cast h

end M3.Sl
end
end

section
noncomputable section
namespace M3.Sl
open Finset Real
variable {N B G i m : ℕ} {C : ℝ} {w : ℕ → ℕ → ℂ}
lemma budget (S : Finset ℕ) (u v : ℕ → ℝ) (hC : 0 ≤ C)
    (hu : ∀ i ∈ S, 0 ≤ u i) (hv : ∀ i ∈ S, v i ≤ C)
    (h : ∀ i ∈ S, ∀ j ∈ S, i < j → v i ≤ u j) :
    (∑ i ∈ S, (v i - u i)) ≤ C := by
  induction S using Finset.induction_on_max generalizing C with
  | empty => simpa
  | insert a S ha ih =>
    have hs (i : ℕ) (hi : i ∈ S) : i ∈ insert a S := mem_insert_of_mem hi
    have hb := ih (hu a (mem_insert_self ..)) (fun i hi => hu i (hs i hi))
      (fun i hi => h i (hs i hi) a (mem_insert_self ..) (ha i hi))
      (fun i hi j hj => h i (hs i hi) j (hs j hj))
    rw [sum_insert (fun hh => lt_irrefl _ (ha a hh))]
    linarith [hv a (mem_insert_self ..)]

set_option maxHeartbeats 1200000 in
lemma slice_size (hl : 100 ≤ L N) (hg : 1 ≤ G) (hi : i ∈ tags N B G)
    (hm : m ∈ Icc 1 N) (hlt : Y N B G i < Z N B G i) (hsm : Y N B G i * m ≤ N) :
    ((slice N B G i).card:ℝ) ≤ 4 * N / L N ^ G * (m:ℝ)⁻¹ := by
  let S := slice N B G i
  let a := Y N B G i
  let b := Z N B G i
  obtain ⟨ha,hb,he⟩ := edges hi
  have ha' : 1 ≤ a := le_trans (by decide : 1 ≤ 2) (bounds hl hg hi).1
  have hab : a ≤ b := hlt.le
  have h₁ : (S.card:ℝ) ≤ 2*((b:ℝ)-a) := by
    have hs : S ⊆ Icc a b := fun p hp => mem_Icc.mpr (he p hp)
    refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
    rw [Nat.card_Icc,Nat.cast_sub (by omega),Nat.cast_add_one]
    have : (a:ℝ)+1 ≤ b := by exact_mod_cast hlt
    linarith
  obtain ⟨h₂,h₃⟩ := small_width hl hg ha' (ha'.trans hab)
    ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have hm' := (mem_Icc.mp hm).1
  have hsm' : (a:ℝ) * m ≤ N := by exact_mod_cast hsm
  have hsc : 0 < L N ^ G := pow_pos (by linarith) _
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),le_div_iff₀ hsc]
  change ((S.card:ℝ)*m)*L N ^ G ≤ _
  have hu : (S.card:ℝ)*L N ^ G ≤ 4*a :=
    (mul_le_mul_of_nonneg_right h₁ hsc.le).trans (by linarith)
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right hu (by positivity : (0:ℝ) ≤ m)).trans (by linarith)

set_option maxHeartbeats 1200000 in
lemma make_v (B : ℕ) (hl : 100 ≤ L N) (hg : 1 ≤ G) (hw : Row N w)
    (m : ℕ) (hm : m ∈ Icc 1 N) :
    ∃ v : ℕ → ℝ, (∀ i ∈ tags N B G, ‖w (Y N B G i) m‖ ≤ 4 ∧ 0 ≤ v i ∧ v i ≤ 32 * L N) ∧
      (∀ i ∈ tags N B G, ∀ p ∈ slice N B G i, p*m ≤ N → ‖w p m - w (Y N B G i) m‖ ≤ v i) ∧
      (∑ i ∈ tags N B G, ((slice N B G i).card:ℝ) * v i) ≤
        4 * N / L N ^ G * (m:ℝ)⁻¹ * (32 * L N) := by
  obtain ⟨V,hV,hd⟩ := hw m hm
  have hmono (p) (hp : p ∈ P N) (r) (hr : r ∈ P N) (hle : p ≤ r) :
      V p ≤ V r := sub_nonneg.mp ((norm_nonneg _).trans (hd p hp r hr hle))
  let v (i : ℕ) := if Y N B G i*m ≤ N then V (Z N B G i) - V (Y N B G i) else 0
  have hy (i) (hi : i ∈ tags N B G) := inP (edges hi).1
  have hz (i) (hi : i ∈ tags N B G) := inP (edges hi).2.1
  have hv (i) (hi : i ∈ tags N B G) : 0 ≤ v i ∧ v i ≤ V (Z N B G i) - V (Y N B G i) := by
    have h := sub_nonneg.mpr (hmono _ (hy i hi) _ (hz i hi) (bounds hl hg hi).2.1)
    dsimp [v]
    split
    exacts [⟨h,le_rfl⟩,⟨le_rfl,h⟩]
  refine ⟨v,?_,?_,?_⟩
  · intro i hi
    have h₁ := hV _ (hy i hi)
    have h₂ := hV _ (hz i hi)
    exact ⟨h₁.1,(hv i hi).1,(hv i hi).2.trans ((sub_le_self _ h₁.2.1).trans h₂.2.2)⟩
  · intro i hi p hp hpm
    obtain ⟨h₁,h₂⟩ := (edges hi).2.2 p hp
    dsimp [v]
    rw [ite_eq_left ((Nat.mul_le_mul_right _ h₁).trans hpm),norm_sub_rev]
    exact (hd _ (hy i hi) _ (inP hp) h₁).trans
      (sub_le_sub (hmono _ (inP hp) _ (hz i hi) h₂) le_rfl)
  have hsum : (∑ i ∈ tags N B G, v i) ≤ 32*L N := by
    refine le_trans (sum_le_sum (s := tags N B G) fun i hi => (hv i hi).2) ?_
    exact budget (tags N B G) (fun i => V (Y N B G i)) (fun i => V (Z N B G i)) (by linarith)
      (fun i hi => (hV _ (hy i hi)).2.1) (fun i hi => (hV _ (hz i hi)).2.2)
      (fun i hi j hj hij => hmono _ (hz i hi) _ (hy j hj)
        (slice_lt (edges hi).2.1 (edges hj).1 hij).le)
  have hl' : 0 < L N := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (by positivity :
    (0:ℝ) ≤ 4 * N / L N ^ G * (m:ℝ)⁻¹))
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rcases (hv i hi).1.eq_or_lt with h|h
  · rw [← h,mul_zero,mul_zero]
  have hsm : Y N B G i*m ≤ N := by
    by_contra h'
    simp [v,h'] at h
  have hlt : Y N B G i < Z N B G i := by
    refine lt_of_le_of_ne (bounds hl hg hi).2.1 ?_
    intro he
    simp [v,he] at h
  exact mul_le_mul_of_nonneg_right (slice_size hl hg hi hm hlt hsm) h.le

end M3.Sl
end
end

section
noncomputable section
namespace M3
open Finset Real Sl

set_option maxHeartbeats 1200000 in
theorem slicing {N B G : ℕ} {w : ℕ → ℕ → ℂ}
    (hL : 100 ≤ L N) (_hN : 3 ≤ N) (hG : 1 ≤ G) (_hB : G ≤ B) (hw : Row N w) :
    Nonempty (Slices N B G w) := by
  choose! v hv hd hs using make_v B hL hG hw
  refine ⟨⟨tags N B G,tag N G,Y N B G,Z N B G,(fun i => w (Y N B G i)),
    (fun i m => v m i),fun p hp => mem_image_of_mem _ hp,fun i hi => slice_eq hi,
    tags_small hL B G,fun i hi => Sl.bounds hL hG hi,fun i hi m hm => hv m hm i hi,?_,?_⟩⟩
  · intro i hi p hp m hm hpm
    exact hd m hm i hi p ((slice_eq hi).symm ▸ hp) hpm
  have hl : 0 < L N := by linarith
  calc
    _ = ∑ i ∈ tags N B G, ∑ m ∈ Icc 1 N, ((slice N B G i).card:ℝ) * v m i := by
      refine sum_congr rfl fun i hi => ?_
      rw [slice_eq hi,mul_sum]
    _ ≤ ∑ m ∈ Icc 1 N, 4*N / L N ^ G * (m:ℝ)⁻¹ * (32*L N) := by
      rw [sum_comm]
      exact sum_le_sum hs
    _ ≤ 4*N / L N ^ G * L N * (32*L N) := by
      rw [← sum_mul,← mul_sum]
      have hh := harmonic_le_one_add_log N
      simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at hh
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity)) (by positivity)
    _ = 128*N*L N^2 / L N ^ G := by ring
    _ ≤ _ := by gcongr; norm_num

end M3
end
end

section
open Filter Finset M3
theorem Conjectures.Goldbach.RoughMaximalConvolutionLevelForVaryingPrimeRows : (by
  classical
  exact
    ∀ A h : ℕ, ∃ B K : ℕ, 1 ≤ B ∧
    ∀ N Q : ℕ, K ≤ N → 3 ≤ N → 1 ≤ Q →
    let L := 1 + Real.log N
    (Q : ℝ) * L^B ≤ Real.sqrt N →
    let P := (Finset.Icc 2 N).filter Nat.Prime
    ∀ w : ℕ → ℕ → ℂ,
      (∀ p ∈ P, ∀ m ∈ Finset.Icc 1 N, w p m ≠ 0 → L^B ≤ (p : ℝ) ∧ p*m ≤ N) →
      (∀ m ∈ Finset.Icc 1 N, ∃ V : ℕ → ℝ,
        (∀ p ∈ P, ‖w p m‖ ≤ 4 ∧ V p ∈ Set.Icc (0 : ℝ) (32*L)) ∧
        ∀ p ∈ P, ∀ r ∈ P, p ≤ r → ‖w p m - w r m‖ ≤ V r - V p) →
    let f := fun n : ℕ => ∑ p ∈ P, if p ∣ n then w p (n/p) else 0
    ∀ a l r : ℕ → ℕ, (∀ q ∈ Finset.Icc 1 Q,
      (a q).Coprime q ∧ 1 ≤ l q ∧ l q ≤ r q ∧ r q ≤ N) →
    let D := fun q : ℕ =>
      (∑ n ∈ (Finset.Icc (l q) (r q)).filter (fun n => n ≡ a q [MOD q]), f n) -
      (∑ n ∈ (Finset.Icc (l q) (r q)).filter (fun n => n.Coprime q), f n) /
        (q.totient : ℂ)
    (∑ q ∈ Finset.Icc 1 Q, (q.divisors.card : ℝ)^h * ‖D q‖) ≤ (N : ℝ) / L^A) := by
  classical
  intro A h
  obtain ⟨E,hE⟩ := weights A h
  let G := E+20
  obtain ⟨C,_,hC⟩ := low
  obtain ⟨D,hD0,hD⟩ := high
  have hLt : Tendsto L atTop atTop :=
    tendsto_const_nhds.add_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨K,hK⟩ := eventually_atTop.1 ((eventually_ge_atTop 16).and
    (hLt.eventually_ge_atTop (max 100 (max C D))))
  have hg : 20 ≤ G := by unfold G; omega
  refine ⟨G*4*8,K,by omega,?_⟩
  intro N Q hnK hn hq L' hscale P' w hw hv f a l r hap
  obtain ⟨hn',hl⟩ := hK N hnK
  obtain ⟨hl,hc,hd⟩ := (show 100 ≤ L N ∧ C ≤ L N ∧ D ≤ L N by simpa only [max_le_iff] using hl)
  change (Q:ℝ) * L N ^ (G*4*8) ≤ Real.sqrt N at hscale
  have hqn : Q ≤ N := by
    suffices (Q:ℝ) ≤ N by exact_mod_cast this
    apply le_trans (le_trans (le_mul_of_one_le_right (Nat.cast_nonneg Q)
      (one_le_pow₀ (show 1 ≤ L N by linarith))) hscale)
    have h1 : 1 ≤ (N:ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  refine hE N Q hl hn hq hqn w a l r hv hap ?_
  obtain ⟨S⟩ := slicing hl hn (show 1 ≤ G by omega) (show G ≤ G*4*8 by omega) (w := w) hv
  refine combine S hw hap rfl hl hn hqn ?_ (box_err S hap)
  intro Y Z hy hyz hz hp hzy b hb
  let M := ⌈(L N^G)^4⌉₊
  have hM : 1 ≤ M := Nat.ceil_pos.mpr (by have h : 0 < L N := (by linarith); positivity)
  obtain ⟨h1,h2⟩ := hC N Q Y Z M hn' hl hq hqn hy hyz hz hzy hM a l r hap b hb
  have h3 := hD N Q Y Z M hn' hl hq hqn hy hyz hz hM l r
    (fun q h => (hap q h).2.2.2) b hb
  exact numerical hl hc hd hD0 hg hn' hq hy hzy hscale hp _ _ h1 h2 h3
end
