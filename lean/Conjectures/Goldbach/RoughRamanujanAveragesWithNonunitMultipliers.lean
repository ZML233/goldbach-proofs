import Mathlib
import Conjectures.Goldbach.AlpogeWangRamanujanSumDivisorPhaseIdentity
import Conjectures.Goldbach.AlpogeWangZeroModeRamanujanPartition

/- Use the approved divisor expansion and zero-mode partition to compute
the complete unit average. The change of variables between units and
reduced representatives follows the unit_sum argument of that partition.
An individual divisor contributes at most q to the absolute moment
because any solution modulo it makes the multiplier invertible there. -/
namespace RAverage
open Finset
noncomputable section
def U (q : ℕ) := (range q).filter (fun z => z.Coprime q)
def C (q : ℕ) (n : ℤ) := ∑ b ∈ U q,
    Complex.exp (2*(Real.pi:ℂ)*Complex.I*(b:ℂ)*(n:ℂ)/(q:ℂ))
def R (q m x : ℕ) := ∑ z ∈ U q, C q ((m:ℤ) * z - x)

lemma divC {q : ℕ} (hq : 0 < q) (n : ℤ) :
    C q n = ∑ a ∈ (q.gcd n.natAbs).divisors, (a:ℂ)*(ArithmeticFunction.moebius (q/a):ℂ) := by
  refine Eq.trans ?_ (Conjectures.Goldbach.AlpogeWangRamanujanSumDivisorPhaseIdentity q n hq).symm
  refine sum_congr rfl fun a _ => ?_
  congr 1
  push_cast
  ring

lemma units (q : ℕ) [NeZero q] (f : ℕ → ℂ) :
    ∑ z ∈ U q, f z = ∑ z : (ZMod q)ˣ, f (z:ZMod q).val := by
  symm
  refine sum_bij (fun z _ => (z:ZMod q).val) (fun z _ =>
    mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _),ZMod.val_coe_unit_coprime z⟩) ?_ ?_ (fun _ _ => rfl)
  · intro a _ b _ e
    exact Units.ext (ZMod.val_injective _ e)
  intro b h
  obtain ⟨l,t⟩ := mem_filter.mp h
  exact ⟨ZMod.unitOfCoprime b t,mem_univ _,ZMod.val_natCast_of_lt (mem_range.mp l)⟩

def D (q : ℕ) [NeZero q] (x : ZMod q) :=
  ∑ b : (ZMod q)ˣ, ZMod.stdAddChar ((b:ZMod q)*x)

lemma dc (q : ℕ) [NeZero q] (n : ℤ) : C q n = D q (n:ZMod q) := by
  unfold C D
  rw [units q]
  refine sum_congr rfl fun b _ => ?_
  calc
    _ = ZMod.stdAddChar (((((b:ZMod q).val:ℤ)*n : ℤ) : ZMod q)) := by
      rw [ZMod.stdAddChar_coe];push_cast;congr 1;ring
    _ = _ := by simp

lemma rprod (q m x : ℕ) [NeZero q] : R q m x = C q m * C q x := by
  have ex : C q x = C q (-(x:ℤ)) := by simp [divC (NeZero.pos q)]
  rw [ex,dc,dc,R,units]
  simp only [dc,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_neg,ZMod.natCast_zmod_val,D]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp (Equiv.mulLeft a) (fun b : (ZMod q)ˣ => ZMod.stdAddChar ((b:ZMod q)*(m:ZMod q))),
      sum_mul]
  refine sum_congr rfl fun b _ => ?_
  rw [← AddChar.map_add_eq_mul]
  simp
  congr 1
  ring

end
end RAverage

namespace RAverage
open Finset

lemma uniform {G H : Type} [Group G] [Group H] [Fintype G] [Fintype H] (f : G →* H)
    (s : Function.Surjective f) (w : H → ℂ) :
    (∑ z : H, w z) / (Fintype.card H:ℂ) = (∑ z : G, w (f z)) / (Fintype.card G:ℂ) := by
  apply (div_eq_div_iff (by exact_mod_cast Fintype.card_ne_zero)
            (by exact_mod_cast Fintype.card_ne_zero)).mpr
  calc
    _ = ∑ i : G, ∑ j : H, w (f i*j) := by
      have a (i : G) : (∑ j : H, w (f i*j)) = ∑ z, w z := Equiv.sum_comp (Equiv.mulLeft (f i)) w
      simp [a,mul_comm]
    _ = _ := by
      rw [sum_comm]
      have a (j : H) : (∑ i : G, w (f i*j)) = ∑ i, w (f i) := by
        obtain ⟨g,rfl⟩ := s j
        simp only [←map_mul]
        exact Equiv.sum_comp (Equiv.mulRight g) (fun i => w (f i))
      simp [a,mul_comm]

lemma liftR {d q : ℕ} (m x : ℕ) [NeZero d] [NeZero q] (e : q ∣ d) :
    R q m x / (q.totient:ℂ) =
    (∑ z ∈ U d, C q ((m:ℤ)*z-x))/(d.totient:ℂ) := by
  rw [R,units,units]
  let w := fun z : (ZMod q)ˣ => D q ((m:ZMod q) * z - x)
  have h := uniform _ (ZMod.unitsMap_surjective e) w
  rw [ZMod.card_units_eq_totient,ZMod.card_units_eq_totient] at h
  simpa only [dc,Int.cast_sub,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val,
    w,ZMod.unitsMap_val,ZMod.cast_eq_val] using h

lemma collapse {d : ℕ} (n : ℤ) [NeZero d] :
    (∑ q ∈ d.divisors, C q n) = if (d:ℤ) ∣ n then (d:ℂ) else 0 := by
  refine Eq.trans ?_ (Conjectures.Goldbach.AlpogeWangZeroModeRamanujanPartition d (NeZero.pos d) n)
  refine sum_congr rfl fun q h => ?_
  have hq := (Nat.pos_of_mem_divisors h).ne'
  letI : NeZero q := ⟨hq⟩
  simp only [dc,D,dif_neg hq]

lemma total {d : ℕ} (m x : ℕ) [NeZero d] (cx : x.Coprime d) :
    (∑ q ∈ d.divisors, R q m x / (q.totient:ℂ)) =
    if m.Coprime d then (d:ℂ)/(d.totient:ℂ) else 0 := by
  have e (q) (h : q ∈ d.divisors) :
      R q m x / (q.totient:ℂ) = (∑ z ∈ U d, C q ((m:ℤ)*z-x))/(d.totient:ℂ) := by
    letI : NeZero q := ⟨(Nat.pos_of_mem_divisors h).ne'⟩
    exact liftR m x (Nat.dvd_of_mem_divisors h)
  rw [sum_congr rfl e,← sum_div,sum_comm]
  simp only [collapse,← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul,Int.cast_natCast,sub_eq_zero]
  rw [units]
  simp only [ZMod.natCast_zmod_val]
  let y := ZMod.unitOfCoprime x cx
  split
  next h =>
    let u := ZMod.unitOfCoprime m h
    have cond (z : (ZMod d)ˣ) : (m:ZMod d)*z = x ↔ z = u⁻¹*y := by
      rw [eq_inv_mul_iff_mul_eq]
      constructor
      · exact fun e => Units.ext e
      · exact fun e => congrArg (fun w : (ZMod d)ˣ => (w:ZMod d)) e
    simp [cond]
  next h =>
    have no (z : (ZMod d)ˣ) : (m:ZMod d)*z ≠ x := by
      intro e
      apply h
      apply (ZMod.isUnit_iff_coprime _ _).mp
      have l : IsUnit ((m:ZMod d)*z) := e.symm ▸ y.isUnit
      exact isUnit_of_mul_isUnit_left l
    simp [no]

end RAverage

namespace RAverage
open Finset

lemma div_norm {q : ℕ} (hq : 0 < q) (n : ℤ) :
    ‖C q n‖ ≤ ∑ a ∈ (q.gcd n.natAbs).divisors, (a:ℝ) := by
  rw [divC hq]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_mul,Complex.norm_natCast,Complex.norm_intCast]
  apply mul_le_of_le_one_right (by positivity)
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one

lemma fibre {q a x : ℕ} (m : ℕ) (cx : x.Coprime q)
    (ha : a ∈ q.divisors) :
    ((U q).filter fun z : ℕ => (a:ℤ) ∣ (m:ℤ)*z-x).card * a ≤ q := by
  have h := Nat.pos_of_mem_divisors ha
  have dvd := Nat.dvd_of_mem_divisors ha
  let S := (U q).filter fun z : ℕ => (a:ℤ) ∣ (m:ℤ)*z-x
  have cof (z) (e : z ∈ S) : x ≡ m*z [MOD a] :=
    Nat.modEq_iff_dvd.mpr (by rw [Nat.cast_mul];exact (mem_filter.mp e).2)
  have le : S.card ≤ (range (q/a)).card := by
    apply card_le_card_of_injOn (fun z => z/a)
    · intro z hz
      have g := mem_range.mp (mem_filter.mp (mem_filter.mp hz).1).1
      exact mem_range.mpr ((Nat.div_lt_iff_lt_mul h).mpr (by rwa [Nat.div_mul_cancel dvd]))
    intro y hy z hz e
    have c : (m*y).Coprime a := (cof y hy).gcd_eq.symm.trans (cx.of_dvd_right dvd).gcd_eq_one
    have ma := (Nat.coprime_mul_iff_left.mp c).1
    have mo := Nat.ModEq.cancel_left_of_coprime ma.symm.gcd_eq_one ((cof y hy).symm.trans (cof z hz))
    have y₁ := Nat.mod_add_div y a
    have z₁ := Nat.mod_add_div z a
    change y/a = z/a at e
    change y % a = z % a at mo
    rw [e,mo,z₁] at y₁
    exact y₁.symm
  rw [card_range] at le
  exact (Nat.mul_le_mul_right _ le).trans_eq (Nat.div_mul_cancel dvd)

lemma avg {q x : ℕ} (m : ℕ) (hq : 0 < q) (cx : x.Coprime q) :
    (∑ z ∈ U q, ‖C q ((m:ℤ)*z-x)‖) ≤ (q:ℝ)*q.divisors.card := by
  have sets (n : ℤ) : (q.gcd n.natAbs).divisors = q.divisors.filter fun a : ℕ => (a:ℤ) ∣ n := by
    ext a
    simp [Nat.mem_divisors,(Nat.gcd_pos_of_pos_left _ hq).ne',hq.ne',Nat.dvd_gcd_iff,Int.natCast_dvd]
  refine (sum_le_sum fun (z : ℕ) _ => div_norm hq ((m:ℤ)*z-x)).trans ?_
  simp only [sets,sum_filter]
  rw [sum_comm,mul_comm]
  refine (sum_le_card_nsmul _ _ (q:ℝ) ?_).trans_eq (by rw [nsmul_eq_mul])
  intro a ha
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact_mod_cast fibre m cx ha

lemma normC {q : ℕ} (hq : 0 < q) (n : ℕ) :
    ‖C q n‖ ≤ (q.divisors.card:ℝ)*(q.gcd n:ℝ) := by
  apply (div_norm hq _).trans
  rw [Int.natAbs_natCast]
  refine (sum_le_card_nsmul _ _ (q.gcd n:ℝ) (fun i hi => ?_)).trans ?_
  · exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hq) (Nat.dvd_of_mem_divisors hi)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd hq.ne' (Nat.gcd_dvd_left q n))) (by positivity)

lemma tot {q : ℕ} (hq : 0 < q) : q ≤ q.divisors.card * q.totient := by
  calc
    q = _ := (Nat.sum_totient q).symm
    _ ≤ _ := sum_le_card_nsmul _ _ q.totient fun i hi =>
      Nat.le_of_dvd (Nat.totient_pos.mpr hq) (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hi))
    _ = _ := by rw [smul_eq_mul]

end RAverage

namespace RAverage
open Finset
lemma tail {d x T : ℕ} (m : ℕ) (hd : 0 < d) (hx : x.Coprime d) (ht : 0 < T) :
    ‖(∑ q ∈ d.divisors.filter (fun q => q ≤ T), R q m x / (q.totient:ℂ)) -
      ∑ q ∈ d.divisors, R q m x / (q.totient:ℂ)‖ ≤
      (d.divisors.card:ℝ)^3 * (d.gcd m:ℝ) / T := by
  let N := (d.divisors.card : ℝ)
  let G := (d.gcd m : ℝ)
  let F := fun q : ℕ => R q m x / (q.totient:ℂ)
  have np : 0 ≤ N := by unfold N;positivity
  have gp : 0 ≤ G := by unfold G;positivity
  have h (q : ℕ) (hq : q ∈ d.divisors) (l : T < q) : ‖F q‖ ≤ N^2*G / T := by
    have qd := Nat.dvd_of_mem_divisors hq
    have pq := Nat.pos_of_mem_divisors hq
    letI : NeZero q := ⟨pq.ne'⟩
    have qq : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr pq
    have nc : (q.divisors.card:ℝ) ≤ N := by
      unfold N; exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd hd.ne' qd)
    have gg : (q.gcd m:ℝ) ≤ G := by
      unfold G; exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_left m hd) (Nat.gcd_dvd_gcd_of_dvd_left m qd)
    have c : ‖C q x‖ ≤ 1 := by
      refine (div_norm pq _).trans ?_
      rw [Int.natAbs_natCast,(hx.of_dvd_right qd).symm.gcd_eq_one]
      simp
    have mm : ‖C q m‖ ≤ N*G := (normC pq m).trans (mul_le_mul nc gg (by positivity) np)
    have b : (T:ℝ) ≤ N*q.totient := calc
      _ ≤ (q:ℝ) := by exact_mod_cast l.le
      _ ≤ (q.divisors.card:ℝ)*q.totient := by exact_mod_cast tot pq
      _ ≤ _ := mul_le_mul_of_nonneg_right nc qq.le
    unfold F
    rw [rprod,norm_div,norm_mul,Complex.norm_natCast,
      div_le_div_iff₀ qq (by positivity)]
    calc
      _ ≤ (N*G*1)*(N*q.totient) := mul_le_mul (mul_le_mul mm c (norm_nonneg _)
        (by positivity)) b (by positivity) (by positivity)
      _ = _ := by ring
  rw [← sum_filter_add_sum_filter_not d.divisors (fun q => q ≤ T) F,sub_add_cancel_left,norm_neg]
  apply (norm_sum_le _ _).trans
  refine (sum_le_card_nsmul _ _ (N^2*G/T) (fun q hq =>
    h _ (mem_filter.mp hq).1 (not_le.mp (mem_filter.mp hq).2))).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (show (((d.divisors.filter (fun q => ¬ q ≤ T)).card):ℝ) ≤ N by
    unfold N; exact_mod_cast card_filter_le ..) (by positivity)).trans_eq ?_
  change N*(N^2*G/T) = N^3*G/T
  ring
end RAverage

open RAverage


theorem Conjectures.Goldbach.RoughRamanujanAveragesWithNonunitMultipliers : (by
  classical
  exact
    ∀ (d m x T : ℕ), 0 < d → x.Coprime d → 0 < T →
    let U := fun q : ℕ => (Finset.range q).filter (fun z => z.Coprime q)
    let c := fun (q : ℕ) (n : ℤ) =>
      ∑ b ∈ U q, Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        (b:ℂ) * (n:ℂ) / (q:ℂ))
    let R := fun q : ℕ => ∑ z ∈ U q, c q ((m:ℤ) * z - x)
    let V := if m.Coprime d then (d:ℂ)/(d.totient:ℂ) else 0
    (∀ q ∈ d.divisors, R q = c q (m:ℤ) * c q (x:ℤ) ∧
      (∑ z ∈ U q, ‖c q ((m:ℤ)*z - x)‖) ≤ (q:ℝ) * q.divisors.card) ∧
    (∑ q ∈ d.divisors, R q / (q.totient:ℂ)) = V ∧
    ‖(∑ q ∈ d.divisors.filter (fun q => q ≤ T), R q / (q.totient:ℂ)) - V‖ ≤
      (d.divisors.card:ℝ)^3 * (d.gcd m:ℝ) / T) := by
  intro d m x T hd hx ht _ _ _ _
  letI : NeZero d := ⟨hd.ne'⟩
  refine ⟨?_,total m x hx,?_⟩
  · intro q h
    have hq := Nat.pos_of_mem_divisors h
    letI : NeZero q := ⟨hq.ne'⟩
    exact ⟨rprod q m x,avg m hq (hx.of_dvd_right (Nat.dvd_of_mem_divisors h))⟩
  have e := tail m hd hx ht
  rw [total m x hx] at e
  exact e
