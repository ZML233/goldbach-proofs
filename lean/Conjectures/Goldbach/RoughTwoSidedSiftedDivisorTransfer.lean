import Mathlib
import Conjectures.Goldbach.FareyCoprimeProgressionCount
import Conjectures.Goldbach.RoughSignedDivisorConflictLoss

noncomputable section
namespace TS
open Finset
open scoped Classical

def I (N l r : ℕ) := (Ico l r).filter fun n => n.Coprime N
def W (M : ℕ) := ∏ p ∈ M.primeFactors, (1 - 1/((p:ℝ)-1))
def V (M : ℕ) := ∏ p ∈ M.primeFactors, (1 - 2/(p:ℝ))
def normP (M : ℕ) := ∏ p ∈ M.primeFactors, (1 - 1/((p:ℝ)-1)^2)
def row (S : Finset ℕ) (a : ℕ → ℝ) (r : ℕ) := ∑ d ∈ S, if d ∣ r then a d else 0
def avg (M : ℕ) (a : ℕ → ℝ) := ∑ d ∈ M.divisors, a d / (d.totient:ℝ)
def H (M n : ℕ) := if n.Coprime M then (1:ℝ) else 0
def L (N l r : ℕ) := ((r-l:ℕ):ℝ)*N.totient/N
def J (U Z : Finset ℕ) (a b : ℕ → ℝ) := ∑ d ∈ U, ∑ e ∈ Z,
    if d.Coprime e then a d * b e / ((d:ℝ)*e) else 0
def mix (M : ℕ) := J M.divisors M.divisors
def good (M : ℕ) (a : ℕ → ℝ) := ∀ d ∈ M.divisors, 0 ≤ row M.divisors a d
def mob (d : ℕ) := (ArithmeticFunction.moebius d:ℝ)
def size (M : ℕ) (a : ℕ → ℝ) := ∑ d ∈ M.divisors, |a d|
def ConfProp : Prop :=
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
    0 ≤ mix ∧ 0 ≤ loss ∧ loss ≤ ∑ p ∈ M.primeFactors, hit a p * hit b p

lemma mob_row {M : ℕ} (hM : 0 < M) (n : ℕ) : row M.divisors mob n = H M n := by
  have he : (M.divisors.filter fun h => h ∣ n) = (Nat.gcd n M).divisors := by
    ext h
    simp only [mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff]
    exact ⟨fun h => ⟨⟨h.2,h.1.1⟩,(Nat.gcd_pos_of_pos_right _ hM).ne'⟩,
      fun h => ⟨⟨h.1.2,hM.ne'⟩,h.1.1⟩⟩
  rw [row,← sum_filter,he]
  have hh := DFunLike.congr_fun ArithmeticFunction.moebius_mul_coe_zeta (Nat.gcd n M)
  rw [ArithmeticFunction.coe_mul_zeta_apply,ArithmeticFunction.one_apply] at hh
  unfold mob
  rw [← Int.cast_sum,hh]
  simp [H,Nat.Coprime]

lemma row_gcd {M : ℕ} (a : ℕ → ℝ) (n : ℕ) :
    row M.divisors a (Nat.gcd n M) = row M.divisors a n := by
  refine sum_congr rfl fun d hd => ?_
  simp only [Nat.dvd_gcd_iff,Nat.dvd_of_mem_divisors hd,and_true]

lemma row_sub {M : ℕ} (a b : ℕ → ℝ) (n : ℕ) :
    row M.divisors (a-b) n = row M.divisors a n - row M.divisors b n := by
  unfold row
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  simp only [Pi.sub_apply]
  split <;> simp

lemma mix_sub (M : ℕ) (a b c : ℕ → ℝ) :
    mix M (a-b) c = mix M a c - mix M b c ∧ mix M c (a-b) = mix M c a - mix M c b := by
  unfold mix J
  constructor <;> rw [← sum_sub_distrib] <;> refine sum_congr rfl fun d _ => ?_
  all_goals
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun e _ => ?_
    simp only [Pi.sub_apply]
    split <;> ring


variable {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (hc : p.Coprime n)
include hp hn hc

lemma split_sum (f : ℕ → ℝ) :
    ∑ d ∈ (p*n).divisors, f d = ∑ d ∈ n.divisors, (f d + f (p*d)) := by
  have hh : (p*n).divisors = n.divisors ∪ n.divisors.image (p*·) := by
    ext d
    simp only [Nat.mem_divisors,mem_union,mem_image, ne_eq,hn.ne',mul_ne_zero hp.ne_zero hn.ne',not_false_eq_true,and_true]
    constructor
    · intro h
      by_cases he : p ∣ d
      · obtain ⟨r,rfl⟩ := he
        exact .inr ⟨r,(Nat.dvd_of_mul_dvd_mul_left hp.pos h),rfl⟩
      · exact .inl ((hp.coprime_iff_not_dvd.mpr he).symm.dvd_of_dvd_mul_left h)
    · rintro (h|⟨r,hr,rfl⟩)
      · exact dvd_mul_of_dvd_right h _
      · exact Nat.mul_dvd_mul_left _ hr
  have hd : Disjoint n.divisors (n.divisors.image (p*·)) := by
    rw [disjoint_left];intro i hi hj
    obtain ⟨r,_,rfl⟩ := mem_image.mp hj
    exact hp.coprime_iff_not_dvd.mp hc (dvd_trans (dvd_mul_right p r) (Nat.mem_divisors.mp hi).1)
  rw [hh,sum_union hd,sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h),sum_add_distrib]

lemma primes : (p*n).primeFactors = insert p n.primeFactors ∧ p ∉ n.primeFactors := by
  refine ⟨?_,fun h => hp.coprime_iff_not_dvd.mp hc (Nat.dvd_of_mem_primeFactors h)⟩
  rw [Nat.primeFactors_mul hp.ne_zero hn.ne',hp.primeFactors,singleton_union]

lemma mob_mul {d : ℕ} (hd : d ∈ n.divisors) : mob (p*d) = -mob d := by
  unfold mob
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
    (hc.of_dvd_right (Nat.dvd_of_mem_divisors hd)),ArithmeticFunction.moebius_apply_prime hp]
  simp

lemma mix_step : mix (p*n) mob mob = (1-2/(p:ℝ))*mix n mob mob := by
  unfold mix J
  rw [split_sum hp hn hc,mul_sum]
  refine sum_congr rfl fun d hd => ?_
  simp only [split_sum hp hn hc,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun e he => ?_
  have hd' := (hc.of_dvd_right (Nat.mem_divisors.mp hd).1).symm
  have he' := hc.of_dvd_right (Nat.mem_divisors.mp he).1
  have hnpp : ¬p.Coprime p := hp.coprime_iff_not_dvd.not.mpr (not_not.mpr (dvd_refl _))
  have hzz : ¬ (p*d).Coprime (p*e) := fun h =>
    hnpp ((Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp h).1).1)
  by_cases h : d.Coprime e
  · have hde : (p*d).Coprime e := Nat.coprime_mul_iff_left.mpr ⟨he',h⟩
    have hed : d.Coprime (p*e) := Nat.coprime_mul_iff_right.mpr ⟨hd',h⟩
    rw [if_pos h, if_pos hed,if_pos hde,if_neg hzz,mob_mul hp hn hc hd,mob_mul hp hn hc he]
    simp only [Nat.cast_mul,div_eq_mul_inv,mul_inv]
    ring
  · have hde : ¬(p*d).Coprime e := fun hh => h (Nat.coprime_mul_iff_left.mp hh).2
    have hed : ¬d.Coprime (p*e) := fun hh => h (Nat.coprime_mul_iff_right.mp hh).2
    rw [if_neg h,if_neg hde,if_neg hed,if_neg hzz]
    ring

omit hp hn hc

lemma mob_mix (M : ℕ) (hM : 0 < M) (hs : Squarefree M) : mix M mob mob = V M := by
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    by_cases hm : M = 1
    · subst M; simp [mix,J,mob,V]
    obtain ⟨p,hp,hdiv⟩ := Nat.exists_prime_and_dvd hm
    obtain ⟨n,rfl⟩ := hdiv
    have hn : 0 < n := Nat.pos_of_ne_zero (by intro h; simp [h] at hM)
    obtain ⟨hc,_,hn'⟩ := Nat.squarefree_mul_iff.mp hs
    rw [mix_step hp hn hc, ih n (by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hn) hn hn']
    unfold V
    rw [(primes hp hn hc).1, prod_insert (primes hp hn hc).2]

lemma wp (M : ℕ) (ho : Odd M) : 0 < normP M ∧ 0 ≤ W M ∧ 0 ≤ V M ∧ W M ^ 2 = normP M * V M := by
  have h (p : ℕ) (hp : p ∈ M.primeFactors) : 2 < (p:ℝ) := by
    have hop := (Nat.odd_mul.mp (show Odd (p*(M/p)) by
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)];exact ho)).1
    have hh := (Nat.prime_of_mem_primeFactors hp).one_lt
    obtain ⟨k,hk⟩ := hop
    exact_mod_cast (show 2 < p by omega)
  refine ⟨prod_pos (fun p hp => ?_),prod_nonneg (fun p hp => ?_),prod_nonneg (fun p hp => ?_),?_⟩
  · have := h p hp
    apply sub_pos.mpr
    apply (div_lt_one (by nlinarith : 0 < ((p:ℝ)-1)^2)).mpr
    nlinarith
  · have := h p hp
    exact sub_nonneg.mpr ((div_le_one (by linarith : (0:ℝ) < p-1)).mpr (by linarith))
  · have := h p hp
    exact sub_nonneg.mpr ((div_le_one (by linarith : (0:ℝ) < p)).mpr (by linarith))
  · unfold W normP V
    rw [← prod_pow,← prod_mul_distrib]
    refine prod_congr rfl fun p hp => ?_
    have := h p hp
    have h1 : (p:ℝ)-1 ≠ 0 := by linarith
    have h0 : (p:ℝ) ≠ 0 := by linarith
    field_simp
    ring
end TS
end
noncomputable section
namespace TS
open Finset
open scoped Classical

lemma point {M : ℕ} (hM : 0 < M) (b e : ℕ → ℝ)
    (hh : ∀ d ∈ M.divisors, 0 ≤ row M.divisors b d - H M d ∧
      row M.divisors b d - H M d ≤ row M.divisors e d) (n : ℕ) :
    0 ≤ H M n ∧ H M n ≤ row M.divisors b n ∧
      row M.divisors b n - H M n ≤ row M.divisors e n := by
  have h := hh (Nat.gcd n M) (Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _ ,hM.ne'⟩)
  rw [← mob_row hM, row_gcd b,row_gcd e,row_gcd mob,mob_row hM] at h
  exact ⟨by unfold H; split <;> simp,sub_nonneg.mp h.1,h.2⟩

lemma good_pair {M : ℕ} (hM : 0 < M) (b e : ℕ → ℝ)
    (hh : ∀ d ∈ M.divisors, 0 ≤ row M.divisors b d - H M d ∧
      row M.divisors b d - H M d ≤ row M.divisors e d) :
    good M b ∧ good M e ∧ good M mob ∧ good M (b-mob) := by
  refine ⟨fun n hn => ?_,fun n hn => ?_,fun n hn => ?_,fun n hn => ?_⟩
  · exact (point hM b e hh n).1.trans (point hM b e hh n).2.1
  · exact (hh n hn).1.trans (hh n hn).2
  · rw [mob_row hM];exact (point hM b e hh n).1
  · rw [row_sub,mob_row hM];exact (hh n hn).1

lemma mix_bounds (cc : ConfProp) {M : ℕ} (hM : 0 < M) (ho : Odd M) (hs : Squarefree M)
    (b e : ℕ → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hh : ∀ d ∈ M.divisors, 0 ≤ row M.divisors b d - H M d ∧
      row M.divisors b d - H M d ≤ row M.divisors e d)
    (hlo : W M ≤ avg M b) (hb : avg M b ≤ (1+δ)*W M) (he : avg M e ≤ δ*W M) :
    V M ≤ mix M b b ∧ mix M b b ≤ V M + 2*δ*(1+δ)*V M ∧
    mix M b e ≤ δ*(1+δ)*V M ∧ mix M e b ≤ δ*(1+δ)*V M := by
  obtain ⟨hn,hw,hv,hp⟩ := wp M ho
  obtain ⟨gb,ge,gm,gd⟩ := good_pair hM b e hh
  have hi (a c : ℕ → ℝ) (ha : good M a) (hc : good M c) :
      0 ≤ mix M a c ∧ normP M * mix M a c ≤ avg M a * avg M c := by
    have hz := cc M hM ho hs a c ha hc
    exact ⟨hz.1,sub_nonneg.mp hz.2.1⟩
  have hu : avg M b * avg M e ≤ normP M * (δ*(1+δ)*V M) := by
    apply (mul_le_mul_of_nonneg_left he (hw.trans hlo)).trans
    refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans ?_
    rw [show (1+δ)*W M*(δ*W M) = δ*(1+δ)*W M^2 by ring,hp]
    exact le_of_eq (by ring)
  refine ⟨?_,?_,le_of_mul_le_mul_left ((hi b e gb ge).2.trans hu) hn,?_⟩
  · have hx := (hi _ _ gd gb).1
    have hy := (hi _ _ gm gd).1
    rw [(mix_sub M b mob b).1] at hx
    rw [(mix_sub M b mob mob).2,mob_mix M hM hs] at hy
    linarith
  · apply le_of_mul_le_mul_left _ hn
    refine (hi b b gb gb).2.trans ((mul_le_mul hb hb (hw.trans hlo) (by positivity)).trans ?_)
    rw [← sq,mul_pow,hp]
    nlinarith only [mul_nonneg (sq_nonneg δ) (mul_nonneg hn.le hv)]
  · rw [mul_comm (avg M b)] at hu
    exact le_of_mul_le_mul_left ((hi e b ge gb).2.trans hu) hn
end TS
end
namespace TS
open Finset
theorem count (N l r d q : ℕ) (hN : 0 < N) (hl : l ≤ r) (hr : r ≤ N) (hd : 0 < d) (hq : 0 < q) (hdN : d.Coprime N) (hqN : q.Coprime N) :
    |(∑ n ∈ (Finset.Ico l r).filter (fun n => n.Coprime N), if d ∣ n ∧ q ∣ N-n then (1:ℝ) else 0) -
    (if d.Coprime q then (((r-l:ℕ):ℝ)*N.totient/N) / ((d:ℝ)*q) else 0)| ≤ (N.divisors.card:ℝ) := by
  rcases hl.eq_or_lt with e|hlt
  · subst l
    simp
  by_cases c : d.Coprime q
  · let x := Nat.chineseRemainder c 0 N
    have hx : x.val < d*q := Nat.chineseRemainder_lt_mul c 0 N hd.ne' hq.ne'
    have eq : ((Ico l r).filter (fun n => n.Coprime N)).filter (fun n => d ∣ n ∧ q ∣ N-n) =
        (Icc l (r-1)).filter (fun n => n % (d*q) = x.val ∧ n.Coprime N) := by
      ext n
      simp only [mem_filter,mem_Icc,mem_Ico]
      have he : n % (d*q) = x.val ↔ Nat.ModEq (d*q) n x.val := by
        unfold Nat.ModEq;rw [Nat.mod_eq_of_lt hx]
      rw [he,← Nat.modEq_and_modEq_iff_modEq_mul c]
      have a : Nat.ModEq d n x.val ↔ d ∣ n := by
        rw [← Nat.modEq_zero_iff_dvd]
        exact ⟨fun h => h.trans x.prop.1,fun h => h.trans x.prop.1.symm⟩
      rw [a]
      by_cases h : n < r
      · have b : Nat.ModEq q n x.val ↔ q ∣ N-n := by
          rw [← Nat.modEq_iff_dvd' (h.le.trans hr)]
          exact ⟨fun z => z.trans x.prop.2,fun z => z.trans x.prop.2.symm⟩
        rw [b]
        have : n ≤ r-1 := by omega
        tauto
      · have : ¬n ≤ r-1 := by omega
        tauto
    rw [if_pos c,← sum_filter,eq,sum_const,nsmul_eq_mul,mul_one]
    have h := Conjectures.Goldbach.FareyCoprimeProgressionCount N (d*q) x.val l (r-1)
      hN (Nat.mul_pos hd hq) (hdN.mul_left hqN) hx (by omega)
    rw [show r-1-l+1 = r-l by omega,Nat.cast_mul,mul_comm ((d:ℝ)*q),← div_div] at h
    exact h
  · rw [if_neg c,sum_eq_zero]
    · simp
    intro n hn
    apply if_neg
    rintro ⟨a,b⟩
    have h := (mem_Ico.mp (mem_filter.mp hn).1).2.le.trans hr
    have h1 := (Nat.gcd_dvd_left d q).trans a
    have h2 := (Nat.gcd_dvd_right d q).trans b
    have h3 := dvd_add h1 h2
    rw [Nat.add_sub_of_le h] at h3
    have g := Nat.dvd_gcd (Nat.gcd_dvd_left d q) h3
    rw [hdN.gcd_eq_one] at g
    exact c (Nat.eq_one_of_dvd_one g)
end TS
noncomputable section
namespace TS
open Finset
open scoped Classical

def box (N M l r d q : ℕ) (b e : ℕ → ℝ) :=
  ∑ n ∈ I N l r, if d ∣ n ∧ q ∣ N-n then
    row M.divisors b n * row M.divisors e (N-n) else 0

def K0 (N l r d q : ℕ) :=
   ∑ n ∈ I N l r, if d ∣ n ∧ q ∣ N-n then (1:ℝ) else 0
def scale (N l r d q : ℕ) := if d.Coprime q then L N l r / ((d:ℝ)*q) else 0

lemma box_eq (N M l r d q : ℕ) (hdM : d.Coprime M) (hqM : q.Coprime M) (b e : ℕ → ℝ) :
    box N M l r d q b e =
    ∑ i ∈ M.divisors, ∑ j ∈ M.divisors, b i * e j * K0 N l r (d*i) (q*j) := by
  unfold box K0
  simp only [mul_sum]
  conv_rhs =>
    enter [2,i]
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  unfold row
  rw [sum_mul]
  simp only [mul_sum]
  by_cases h : d ∣ n ∧ q ∣ N-n
  · rw [if_pos h]
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    have hu := hdM.of_dvd_right (Nat.dvd_of_mem_divisors hi)
    have hv := hqM.of_dvd_right (Nat.dvd_of_mem_divisors hj)
    have ha : d*i ∣ n ↔ i ∣ n :=
      ⟨fun t => (dvd_mul_left i d).trans t,fun t => hu.mul_dvd_of_dvd_of_dvd h.1 t⟩
    have hb : q*j ∣ N-n ↔ j ∣ N-n :=
      ⟨fun t => (dvd_mul_left j q).trans t,fun t => hv.mul_dvd_of_dvd_of_dvd h.2 t⟩
    simp only [ha,hb]
    split_ifs <;> simp <;> tauto
  · rw [if_neg h]
    symm
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    have hn : ¬(d*i ∣ n ∧ q*j ∣ N-n) := fun t =>
      h ⟨(dvd_mul_right d i).trans t.1,(dvd_mul_right q j).trans t.2⟩
    rw [if_neg hn,mul_zero]

set_option maxHeartbeats 1000000 in
lemma box_bound (N M l r d q : ℕ) (hN : 0 < N) (hl : l ≤ r) (hr : r ≤ N)
    (hMN : M.Coprime N) (hd : 0 < d) (hq : 0 < q) (hd' : d.Coprime (M*N)) (hq' : q.Coprime (M*N))
    (b e : ℕ → ℝ) : |box N M l r d q b e - scale N l r d q * mix M b e| ≤
      (N.divisors.card:ℝ) * (size M b * size M e) := by
  obtain ⟨hdM,hdN⟩ := Nat.coprime_mul_iff_right.mp hd'
  obtain ⟨hqM,hqN⟩ := Nat.coprime_mul_iff_right.mp hq'
  rw [box_eq N M l r d q hdM hqM]
  unfold mix J size
  rw [sum_mul]
  simp only [mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i hi => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  have hdi := Nat.dvd_of_mem_divisors hi
  have hdj := Nat.dvd_of_mem_divisors hj
  have hit := count N l r (d*i) (q*j) hN hl hr (Nat.mul_pos hd (Nat.pos_of_mem_divisors hi))
    (Nat.mul_pos hq (Nat.pos_of_mem_divisors hj))
    (hdN.mul_left (hMN.of_dvd_left hdi)) (hqN.mul_left (hMN.of_dvd_left hdj))
  have hc : (d*i).Coprime (q*j) ↔ d.Coprime q ∧ i.Coprime j := by
    rw [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right]
    exact ⟨fun h => ⟨h.1.1,h.2.2⟩,fun h => ⟨⟨h.1,hdM.of_dvd_right hdj⟩,
      (hqM.of_dvd_right hdi).symm,h.2⟩⟩
  have he : scale N l r d q * (if i.Coprime j then b i*e j/((i:ℝ)*j) else 0) =
      b i * e j * scale N l r (d*i) (q*j) := by
    unfold scale
    simp only [hc,Nat.cast_mul,div_eq_mul_inv,mul_inv]
    split_ifs <;> first | ring1 | tauto
  rw [he,← mul_sub,abs_mul,abs_mul,mul_comm (N.divisors.card:ℝ)]
  exact mul_le_mul_of_nonneg_left hit (by positivity)

end TS
end
namespace TS
noncomputable section
open Finset
def K (N M l r d q : ℕ) := ∑ n ∈ I N l r, if d ∣ n ∧ q ∣ N-n then H M n * H M (N-n) else 0

theorem outer (N M l r : ℕ) (b e : ℕ → ℝ) (δ : ℝ) (U Z : Finset ℕ) (a c : ℕ → ℝ)
    (hδ : 0 ≤ δ) (fixed : ∀ d ∈ U, ∀ q ∈ Z,
    |K N M l r d q - (if d.Coprime q then L N l r * V M / ((d:ℝ)*q) else 0)| ≤
      (if d.Coprime q then 2*δ*(1+δ)*L N l r*V M / ((d:ℝ)*q) else 0) +
      (N.divisors.card:ℝ)*(size M b ^2+2*size M b*size M e)) :
    |(∑ n ∈ I N l r, H M n * H M (N-n) * row U a n * row Z c (N-n)) - L N l r * V M * J U Z a c| ≤
      2*δ*(1+δ)*L N l r*V M*J U Z (fun d => |a d|) (fun q => |c q|) +
      (N.divisors.card:ℝ)*(size M b ^2+2*size M b*size M e) * (∑ d ∈ U, |a d|) * ∑ q ∈ Z, |c q| := by
  have eq : (∑ n ∈ I N l r, H M n * H M (N-n) * row U a n * row Z c (N-n)) =
      ∑ d ∈ U, ∑ q ∈ Z, a d * c q * K N M l r d q := by
    unfold row K
    simp only [mul_sum,sum_mul]
    simp_rw [show ∀ (f : ℕ → ℕ → ℝ), (∑ q ∈ Z, ∑ d ∈ U, f q d) = ∑ d ∈ U, ∑ q ∈ Z, f q d from fun _ => sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun d _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun q _ => sum_congr rfl fun n _ => ?_
    by_cases h : d ∣ n <;> by_cases g : q ∣ N-n <;> simp [h,g] <;> ring
  rw [eq]
  unfold J
  simp only [mul_sum,sum_mul,← sum_sub_distrib]
  rw [show (∑ q ∈ Z, ∑ d ∈ U, (N.divisors.card:ℝ)*(size M b ^2+2*size M b*size M e) * |a d| * |c q|) = _ from sum_comm]
  simp only [← sum_add_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  refine sum_le_sum fun d hd => ?_
  apply le_trans (abs_sum_le_sum_abs _ _)
  refine sum_le_sum fun q hq => ?_
  have h := mul_le_mul_of_nonneg_left (fixed d hd q hq) (abs_nonneg (a d * c q))
  rw [← abs_mul] at h
  apply le_trans _ (le_trans h _)
  · apply le_of_eq
    congr 1
    split <;> ring
  · rw [abs_mul]
    apply le_of_eq
    split <;> ring
end
end TS
namespace TS
open Finset

lemma transfer (k bb be eb z v mbb mbe meb δ t B E : ℝ)
    (hz : 0 ≤ z) (ht : 0 ≤ t) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hK : k ≤ bb) (hL : bb-be-eb ≤ k)
    (hbb : |bb-z*mbb| ≤ t*(B*B)) (hbe : |be-z*mbe| ≤ t*(B*E)) (heb : |eb-z*meb| ≤ t*(E*B))
    (hV : v ≤ mbb) (hM : mbb ≤ v + 2*δ*(1+δ)*v)
    (hBE : mbe ≤ δ*(1+δ)*v) (hEB : meb ≤ δ*(1+δ)*v) :
    |k-z*v| ≤ 2*δ*(1+δ)*z*v + t*(B^2+2*B*E) := by
  rw [abs_le]
  constructor
  · linarith only [hL,(abs_le.mp hbb).1,(abs_le.mp hbe).2,(abs_le.mp heb).2,
      mul_le_mul_of_nonneg_left hV hz,mul_le_mul_of_nonneg_left hBE hz,mul_le_mul_of_nonneg_left hEB hz]
  · linarith only [hK,(abs_le.mp hbb).2,mul_le_mul_of_nonneg_left hM hz,mul_nonneg ht (mul_nonneg hB hE)]

lemma fixed (cc : ConfProp) (N M l r d q : ℕ) (hN : 0<N) (hM : 0<M) (ho : Odd M) (hs : Squarefree M)
    (hMN : M.Coprime N) (hl : l ≤ r) (hr : r ≤ N) (hd : 0<d) (hq : 0<q)
    (hd' : d.Coprime (M*N)) (hq' : q.Coprime (M*N))
    (b e : ℕ → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hh : ∀ d ∈ M.divisors, 0 ≤ row M.divisors b d - H M d ∧
      row M.divisors b d - H M d ≤ row M.divisors e d)
    (hlo : W M ≤ avg M b) (hb : avg M b ≤ (1+δ)*W M) (he : avg M e ≤ δ*W M) :
    |K N M l r d q - (if d.Coprime q then L N l r * V M / ((d:ℝ)*q) else 0)| ≤
      (if d.Coprime q then 2*δ*(1+δ)*L N l r*V M / ((d:ℝ)*q) else 0) +
      (N.divisors.card:ℝ)*(size M b ^2+2*size M b*size M e) := by
  have upper : K N M l r d q ≤ box N M l r d q b b := by
    unfold K box
    refine sum_le_sum fun n _ => ?_
    have hi := point hM b e hh n
    have hj := point hM b e hh (N-n)
    split
    · exact mul_le_mul hi.2.1 hj.2.1 hj.1 (hi.1.trans hi.2.1)
    · exact le_rfl
  have lower : box N M l r d q b b - box N M l r d q b e - box N M l r d q e b ≤ K N M l r d q := by
    unfold box K
    rw [← sum_sub_distrib,← sum_sub_distrib]
    refine sum_le_sum fun n _ => ?_
    have hi := point hM b e hh n
    have hj := point hM b e hh (N-n)
    split
    · nlinarith only [mul_le_mul_of_nonneg_left hj.2.2 (hi.1.trans hi.2.1),
        mul_le_mul_of_nonneg_right hi.2.2 (hj.1.trans hj.2.1),
        mul_nonneg (sub_nonneg.mpr hi.2.1) (sub_nonneg.mpr hj.2.1)]
    · simp
  obtain ⟨hV,hM',hBE,hEB⟩ := mix_bounds cc hM ho hs b e δ hδ hh hlo hb he
  have h := box_bound N M l r d q hN hl hr hMN hd hq hd' hq'
  have hz : 0 ≤ scale N l r d q := by unfold scale L; split <;> positivity
  have sz (f : ℕ → ℝ) : 0 ≤ size M f := sum_nonneg fun _ _ => abs_nonneg _
  rw [show (if d.Coprime q then L N l r * V M / ((d:ℝ)*q) else 0) = scale N l r d q * V M by
        unfold scale; split <;> ring,
      show (if d.Coprime q then 2*δ*(1+δ)*L N l r*V M / ((d:ℝ)*q) else 0) =
        2*δ*(1+δ)*scale N l r d q*V M by unfold scale; split <;> ring]
  exact transfer _ _ _ _ _ _ _ _ _ δ _ _ _ hz (by positivity) (sz b) (sz e) upper lower
    (h b b) (h b e) (h e b) hV hM' hBE hEB
end TS

theorem Conjectures.Goldbach.RoughTwoSidedSiftedDivisorTransfer : (by
  classical
  exact
    ∀ N M l r : ℕ, 0 < N → 0 < M → Odd M → Squarefree M → M.Coprime N →
    l ≤ r → r ≤ N →
    let I := (Finset.Ico l r).filter fun n => n.Coprime N
    let P := M.primeFactors
    let D := M.divisors
    let W := ∏ p ∈ P, (1 - 1/((p:ℝ)-1))
    let V := ∏ p ∈ P, (1 - 2/(p:ℝ))
    let A := fun (a : ℕ → ℝ) (m : ℕ) => ∑ d ∈ D, if d ∣ m then a d else 0
    let μ := fun a : ℕ → ℝ => ∑ d ∈ D, a d / (d.totient:ℝ)
    let H := fun n : ℕ => if n.Coprime M then (1:ℝ) else 0
    ∀ (b e : ℕ → ℝ) (δ : ℝ), 0 ≤ δ →
    (∀ m ∈ D, 0 ≤ A b m - H m ∧ A b m - H m ≤ A e m) →
    W ≤ μ b → μ b ≤ (1+δ)*W → μ e ≤ δ*W →
    let B := ∑ d ∈ D, |b d|
    let E := ∑ d ∈ D, |e d|
    let L := ((r-l:ℕ):ℝ) * N.totient / N
    ∀ (U Z : Finset ℕ) (a c : ℕ → ℝ),
    (∀ d ∈ U, 0 < d ∧ d.Coprime (M*N)) →
    (∀ q ∈ Z, 0 < q ∧ q.Coprime (M*N)) →
    let row := fun (S : Finset ℕ) (f : ℕ → ℝ) (n : ℕ) =>
      ∑ d ∈ S, if d ∣ n then f d else 0
    let J := fun (f g : ℕ → ℝ) => ∑ d ∈ U, ∑ q ∈ Z,
      if d.Coprime q then f d * g q / ((d:ℝ) * q) else 0
    let T := ∑ n ∈ I, H n * H (N-n) * row U a n * row Z c (N-n)
    |T - L * V * J a c| ≤
      2*δ*(1+δ)*L*V*J (fun d => |a d|) (fun q => |c q|) +
      (N.divisors.card:ℝ) * (B^2+2*B*E) * (∑ d ∈ U, |a d|) * ∑ q ∈ Z, |c q|) := by
  intro N M l r hN hM ho hs hMN hl hr I P D W V A μ H b e δ hδ hh hlo hb he B E L U Z a c hu hz row J T
  refine TS.outer N M l r b e δ U Z a c hδ ?_
  intro d hd q hq
  exact TS.fixed Conjectures.Goldbach.RoughSignedDivisorConflictLoss N M l r d q hN hM ho hs hMN hl hr
    (hu d hd).1 (hz q hq).1 (hu d hd).2 (hz q hq).2 b e δ hδ hh hlo hb he
