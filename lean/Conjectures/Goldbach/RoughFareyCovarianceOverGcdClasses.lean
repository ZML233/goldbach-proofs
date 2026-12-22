import Mathlib
import Conjectures.Goldbach.AlpogeWangRamanujanSumDivisorPhaseIdentity

noncomputable section
namespace FC
def e (t : ℝ) := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
def U (r : ℕ) := (Finset.range r).filter (fun a => a.Coprime r)
def phase (r a n : ℕ) := e ((a : ℝ) * n / r)
def mu (r n : ℕ) :=
  let h := r / Nat.gcd n r
  ((ArithmeticFunction.moebius h : ℝ) : ℂ) / (h.totient : ℂ)
def V (q r : ℕ) (S : Finset ℕ) (b c : ℕ → ℂ) : ℂ :=
  if h : 0 < r then
    letI : NeZero r := ⟨h.ne'⟩
    let d := q / r
    let W := fun (w : ℕ → ℂ) (χ : DirichletCharacter ℂ r) =>
      ∑ n ∈ S.filter (fun n => d ∣ n), w n * χ ((n / d : ℕ) : ZMod r)
    (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).erase 1,
      W b χ * star (W c χ)) / (r.totient : ℂ)
  else (0 : ℂ)
end FC
end

namespace FC
open Finset

private lemma meanTransfer (r : ℕ) [NeZero r] (f : ℕ → ℂ) :
    (∑ a ∈ U r, f a) = ∑ u : (ZMod r)ˣ, f (u : ZMod r).val := by
  symm
  refine sum_bij (fun u _ => (u : ZMod r).val) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro u _
    exact mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), ZMod.val_coe_unit_coprime _⟩
  · intro a _ b _ h
    exact Units.ext (ZMod.val_injective r h)
  · intro a ha
    obtain ⟨ha,hcop⟩ := mem_filter.mp ha
    exact ⟨ZMod.unitOfCoprime a hcop, mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp ha)⟩

private lemma meanAverage {G H : Type} [Group G] [Group H] [Fintype G] [Fintype H]
    (φ : G →* H) (hs : Function.Surjective φ) (f : H → ℂ) :
    (Fintype.card H : ℂ) * (∑ g : G, f (φ g)) =
    (Fintype.card G : ℂ) * (∑ u : H, f u) := by
  calc
    _ = ∑ u : H, ∑ g : G, f (φ g) := by simp
    _ = ∑ u : H, ∑ g : G, f (u * φ g) := by
      apply sum_congr rfl
      intro u _
      obtain ⟨a,rfl⟩ := hs u
      simp_rw [← map_mul]
      exact (Equiv.sum_comp (Equiv.mulLeft a) (fun g => f (φ g))).symm
    _ = ∑ g : G, ∑ u : H, f (u * φ g) := sum_comm
    _ = ∑ _g : G, ∑ u : H, f u := by
      apply sum_congr rfl
      intro g _
      exact Equiv.sum_comp (Equiv.mulRight (φ g)) f
    _ = _ := by simp

private lemma meanPhase (r : ℕ) [NeZero r] (a n : ℕ) :
    phase r a n = ZMod.stdAddChar ((a : ZMod r) * (n : ZMod r)) := by
  rw [← Nat.cast_mul, ← Int.cast_natCast, ZMod.stdAddChar_coe]
  unfold phase e
  push_cast
  congr 1
  ring


private lemma meanPrimitive (r n : ℕ) (hr : 0 < r) (hn : n.Coprime r) :
    (∑ a ∈ U r, phase r a n) = (ArithmeticFunction.moebius r : ℂ) := by
  have h := Conjectures.Goldbach.AlpogeWangRamanujanSumDivisorPhaseIdentity r (n : ℤ) hr
  simpa [U, phase, e, hn.symm.gcd_eq_one] using h.symm

private lemma meanReduce (r n g h k : ℕ) (hg : 0 < g) (hgr : h * g = r) (hgn : k * g = n)
    [NeZero r] [NeZero h] (hd : h ∣ r) (a : (ZMod r)ˣ) :
    phase r (a : ZMod r).val n =
    phase h (ZMod.unitsMap hd a : ZMod h).val k := by
  have heq : phase r (a : ZMod r).val n = phase h (a : ZMod r).val k := by
    unfold phase
    congr 1
    have h₁ : (h : ℝ) * g = r := by exact_mod_cast hgr
    have h₂ : (k : ℝ) * g = n := by exact_mod_cast hgn
    rw [← h₁, ← h₂, ← mul_assoc, mul_div_mul_right _ _ (by exact_mod_cast hg.ne' : (g : ℝ) ≠ 0)]
  rw [heq, meanPhase, meanPhase, ZMod.natCast_zmod_val, ZMod.unitsMap_val,
    ZMod.cast_eq_val]


theorem mean (r n : ℕ) (hr : 0 < r) :
    (∑ a ∈ U r, phase r a n) = (r.totient : ℂ) * mu r n := by
  let g := n.gcd r
  let h := r / g
  let k := n / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hr
  have hgr : h * g = r := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  have hgn : k * g = n := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have hp : 0 < h := Nat.pos_of_ne_zero (fun hh => hr.ne' (hgr.symm.trans (by rw [hh, zero_mul])))
  have hk : k.Coprime h := Nat.coprime_div_gcd_div_gcd hg
  have hd : h ∣ r := ⟨g, hgr.symm⟩
  letI : NeZero r := ⟨hr.ne'⟩
  letI : NeZero h := ⟨hp.ne'⟩
  have ha := meanAverage (ZMod.unitsMap hd) (ZMod.unitsMap_surjective hd)
    (fun u => phase h (u : ZMod h).val k)
  rw [ZMod.card_units_eq_totient, ZMod.card_units_eq_totient,
      ← meanTransfer h (fun a => phase h a k), meanPrimitive h k hp hk] at ha
  rw [meanTransfer r (fun a => phase r a n)]
  change _ = (r.totient : ℂ) * (((ArithmeticFunction.moebius h : ℝ) : ℂ) / (h.totient : ℂ))
  rw [Complex.ofReal_intCast, ← mul_div_assoc]
  apply (eq_div_iff (by exact_mod_cast (Nat.totient_pos.mpr hp).ne' : (h.totient : ℂ) ≠ 0)).mpr
  rw [mul_comm]
  simp_rw [meanReduce r n g h k hg hgr hgn hd]
  exact ha

end FC

namespace FC
open Finset

private lemma phase_full (q n m : ℕ) (hq : 0 < q) :
    (∑ r ∈ q.divisors, ∑ a ∈ U r, phase r a n * star (phase r a m)) =
      ∑ b ∈ range q, phase q b n * star (phase q b m) := by
  have hm : ∀ b ∈ range q, q.gcd b ∈ q.divisors :=
    fun b _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,hq.ne'⟩
  rw [← Finset.sum_fiberwise_of_maps_to hm, ← Nat.sum_div_divisors q
    (fun r => ∑ a ∈ U r, phase r a n * star (phase r a m))]
  refine sum_congr rfl fun d hd => ?_
  have hdp := Nat.pos_of_mem_divisors hd
  obtain ⟨u,hu⟩ := Nat.dvd_of_mem_divisors hd
  rw [hu, Nat.mul_div_cancel_left u hdp]
  refine Finset.sum_bij (fun a _ => d*a) ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨ha1,ha2⟩ := Finset.mem_filter.mp ha
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp ha1) hdp),?_⟩
    rw [Nat.gcd_mul_left,Nat.coprime_comm.mp ha2 |>.gcd_eq_one,mul_one]
  · intro a _ b _ hh
    exact Nat.eq_of_mul_eq_mul_left hdp hh
  · intro b hb
    obtain ⟨hb1,hb2⟩ := mem_filter.mp hb
    have hh : d ∣ b := hb2 ▸ Nat.gcd_dvd_right _ _
    obtain ⟨a,rfl⟩ := hh
    rw [Nat.gcd_mul_left,Nat.mul_eq_left hdp.ne'] at hb2
    exact ⟨a,mem_filter.mpr ⟨mem_range.mpr ((mul_lt_mul_iff_right₀ hdp).mp (mem_range.mp hb1)),
      Nat.coprime_comm.mp hb2⟩,rfl⟩
  · intro a _
    have he (k : ℕ) : phase (d*u) (d*a) k = phase u a k := by
      unfold phase
      congr 1
      push_cast
      rw [mul_assoc, mul_div_mul_left _ _ (by exact_mod_cast hdp.ne' : (d:ℝ) ≠ 0)]
    rw [he,he]

theorem ortho (q n m : ℕ) (hq : 0 < q) :
    (∑ r ∈ q.divisors, ∑ a ∈ U r, phase r a n * star (phase r a m)) =
      if n % q = m % q then (q : ℂ) else 0 := by
  let ζ := Complex.exp (2 * Real.pi * Complex.I / q)
  have hz : IsPrimitiveRoot ζ q := Complex.isPrimitiveRoot_exp q hq.ne'
  have hp (a k : ℕ) : phase q a k = (ζ^k)^a := by
    unfold phase e ζ
    rw [← Complex.exp_nat_mul,← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hs (a k : ℕ) : star (phase q a k) = (phase q a k)⁻¹ := by
    unfold phase e
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
        Complex.conj_I, mul_neg, Complex.exp_neg]
  rw [phase_full q n m hq]
  simp_rw [hs, hp, ← div_eq_mul_inv, ← div_pow]
  let z := ζ^n/ζ^m
  have he : z = 1 ↔ n % q = m % q := by
    unfold z
    rw [div_eq_one_iff_eq (pow_ne_zero m (hz.ne_zero hq.ne'))]
    have hx (j : ℕ) : ζ ^ (j % q) = ζ^j := by
      rw [hz.eq_orderOf, pow_mod_orderOf]
    rw [← hx n, ← hx m]
    exact ⟨hz.pow_inj (Nat.mod_lt _ hq) (Nat.mod_lt _ hq),congrArg (ζ ^ ·)⟩
  change (∑ a ∈ range q, z ^ a) = _
  split
  next h => simp [he.mpr h]
  next h =>
    have hpow : z ^ q = 1 := by
      unfold z
      rw [div_pow, ← pow_mul, ← pow_mul, mul_comm n, mul_comm m, pow_mul, pow_mul, hz.pow_eq_one]
      simp
    exact (mul_eq_zero.mp ((geom_sum_mul z q).trans (sub_eq_zero.mpr hpow))).resolve_right
      (sub_ne_zero.mpr (mt he.mp h))

end FC

namespace FC
open Finset

theorem count (q n m : ℕ) (hq : 0 < q) :
    (∑ b ∈ U (q / Nat.gcd m q), (if n % q = (Nat.gcd m q * b) % q then (q:ℂ) else 0)) =
      if Nat.gcd n q = Nat.gcd m q then (q:ℂ) else 0 := by
  let d := Nat.gcd m q
  let r := q / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_right m hq
  have he : d*r = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right m q)
  have hnr : n % q < d*r := by rw [he];exact Nat.mod_lt n hq
  have hgn : Nat.gcd (n % q) q = Nat.gcd n q :=
    (Nat.gcd_rec q n).symm.trans (Nat.gcd_comm q n)
  have hlt (b : ℕ) (hb : b ∈ U r) : d*b < q :=
    (Nat.mul_lt_mul_of_pos_left (mem_range.mp (mem_filter.mp hb).1) hd).trans_eq he
  change (∑ b ∈ U r, if n % q = d*b % q then (q:ℂ) else 0) = if Nat.gcd n q = d then _ else _
  split
  next h =>
    have hdiv : d ∣ n % q := by rw [← h,← hgn];exact Nat.gcd_dvd_left _ _
    obtain ⟨b,hb⟩ := hdiv
    have hmem : b ∈ U r := by
      have hg := hgn.trans h
      rw [hb,← he,Nat.gcd_mul_left,Nat.mul_eq_left hd.ne'] at hg
      rw [hb] at hnr
      exact mem_filter.mpr ⟨mem_range.mpr ((mul_lt_mul_iff_right₀ hd).mp hnr),hg⟩
    rw [sum_eq_single_of_mem b hmem, Nat.mod_eq_of_lt (hlt b hmem), hb, ite_eq_left rfl]
    intro c hc hcb
    rw [Nat.mod_eq_of_lt (hlt c hc),hb,ite_eq_right (fun h' => hcb (Nat.eq_of_mul_eq_mul_left hd h'.symm))]
  next h =>
    refine sum_eq_zero fun b hb => ite_eq_right ?_
    intro heq
    rw [Nat.mod_eq_of_lt (hlt b hb)] at heq
    apply h
    rw [← hgn,heq,← he,Nat.gcd_mul_left,(mem_filter.mp hb).2.gcd_eq_one,mul_one]

end FC

namespace FC
open Finset
lemma orbitAvg (q r a m : ℕ) (hq : 0 < q) (h : r ∣ q) (ha : a.Coprime r) :
    let d := Nat.gcd m q
    let s := q / d
    (∑ b ∈ U s, phase r a (d*b)) = (s.totient:ℂ) * mu r m := by
  intro d s
  let z := q / r
  have hd : 0 < d := Nat.gcd_pos_of_pos_right m hq
  have hds : d*s = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right m q)
  have hzr : z*r = q := Nat.div_mul_cancel h
  have hz : 0 < z := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd h) hq
  have hs : 0 < s := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right m q)) hq
  have hr := Nat.pos_of_dvd_of_pos h hq
  have hgd : d * Nat.gcd (a*z) s = z * Nat.gcd m r := by
    rw [← Nat.gcd_mul_left, hds, show d*(a*z) = z*(a*d) by ring]
    have hgd' : Nat.gcd d r = Nat.gcd m r := by
      unfold d
      rw [Nat.gcd_assoc, Nat.gcd_eq_right h]
    rw [← hzr, Nat.gcd_mul_left, ha.gcd_mul_left_cancel, hgd']
  have he : s / Nat.gcd (a*z) s = r / Nat.gcd m r := by
    rw [← Nat.mul_div_mul_left s _ hd, hgd, hds, ← hzr, Nat.mul_div_mul_left _ _ hz]
  have ph (b : ℕ) : phase r a (d*b) = phase s b (a*z) := by
    unfold phase
    congr 1
    push_cast
    have eq : (d:ℝ)*s = (z:ℝ)*r := by exact_mod_cast hds.trans hzr.symm
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    linear_combination (a:ℝ) * b * eq
  simp_rw [ph]
  rw [mean s (a*z) hs]
  simp only [mu, he]

lemma center (r n m : ℕ) (hr : 0 < r) :
    (∑ a ∈ U r, (phase r a n - mu r n) * star (phase r a m - mu r m)) =
    (∑ a ∈ U r, phase r a n * star (phase r a m)) -
    (∑ a ∈ U r, phase r a n * star (mu r m)) := by
  have card : (U r).card = r.totient := by
    rw [Nat.totient_eq_card_coprime]
    simp only [U, show ∀ a, r.Coprime a ↔ Nat.Coprime a r from fun a => Nat.coprime_comm]
  have h : (∑ a ∈ U r, star (phase r a m - mu r m)) = 0 := by
    rw [← star_sum, sum_sub_distrib, mean r m hr, sum_const,card,nsmul_eq_mul,sub_self,star_zero]
  simp only [sub_mul, sum_sub_distrib, ← mul_sum, h, mul_zero, sub_zero]
  simp only [star_sub,mul_sub,sum_sub_distrib]

lemma kernel (q n m : ℕ) (hq : 0 < q) :
    (∑ r ∈ q.divisors, ∑ a ∈ U r, (phase r a n - mu r n) * star (phase r a m - mu r m)) =
    (q:ℂ) * ((if n % q = m % q then (1:ℂ) else 0) -
      (if Nat.gcd n q = Nat.gcd m q then (1:ℂ) / ((q / Nat.gcd m q).totient : ℂ) else 0)) := by
  let d := Nat.gcd m q
  let s := q/d
  have hs : 0 < s := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right m q)) hq
  have ht : (s.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hs).ne'
  have sc : ((∑ r ∈ q.divisors, ∑ a ∈ U r, phase r a n * star (mu r m)) * (s.totient:ℂ)) =
      (if Nat.gcd n q = Nat.gcd m q then (q:ℂ) else 0) := by
    rw [← FC.count q n m hq]
    change _ = ∑ b ∈ U s, _
    simp_rw [← ortho q n _ hq]
    rw [sum_comm]
    rw [sum_mul]
    refine sum_congr rfl fun r hr => ?_
    rw [sum_comm,sum_mul]
    refine sum_congr rfl fun a ha => ?_
    rw [← mul_sum, ← star_sum, orbitAvg q r a m hq (Nat.mem_divisors.mp hr).1 (mem_filter.mp ha).2]
    rw [star_mul,star_natCast,mul_assoc]
  rw [sum_congr (show q.divisors = q.divisors from rfl) (fun r hr => center r n m (Nat.pos_of_mem_divisors hr)),
    sum_sub_distrib, ortho q n m hq, (eq_div_iff ht).mpr sc]
  unfold s d
  split_ifs <;> ring
end FC

namespace FC
open Finset

private lemma swapExpand (q : ℕ) (S : Finset ℕ) (f : ℕ → ℕ → ℕ → ℂ) :
    (∑ r ∈ q.divisors, ∑ a ∈ U r, ∑ n ∈ S, f r a n) =
    ∑ n ∈ S, ∑ r ∈ q.divisors, ∑ a ∈ U r, f r a n := by
  rw [sum_comm (s := S)]
  apply sum_congr rfl
  intro r _
  exact sum_comm

theorem expand (q : ℕ) (S : Finset ℕ) (b c : ℕ → ℂ) :
    let e := fun t : ℝ => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
    let U := fun r : ℕ => (Finset.range r).filter (fun a => a.Coprime r)
    let F := fun (r a : ℕ) (w : ℕ → ℂ) =>
      ∑ n ∈ S, w n * e ((a : ℝ) * n / r)
    let C := fun (r : ℕ) (w : ℕ → ℂ) => ∑ n ∈ S,
      let h := r / Nat.gcd n r
      w n * ((ArithmeticFunction.moebius h : ℝ) : ℂ) / (h.totient : ℂ)
    let E := fun r : ℕ => ∑ a ∈ U r, (F r a b - C r b) * star (F r a c - C r c)
    (∑ r ∈ q.divisors, E r) = ∑ n ∈ S, ∑ m ∈ S, b n * star (c m) *
      (∑ r ∈ q.divisors, ∑ a ∈ U r, (phase r a n - mu r n) * star (phase r a m - mu r m)) := by
  intro e U F C E
  have hdiff (r a : ℕ) (w : ℕ → ℂ) :
      F r a w - C r w = ∑ n ∈ S, w n * (phase r a n - mu r n) := by
    unfold F C
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro n _
    rw [mul_sub, show w n * mu r n = _ from (mul_div_assoc _ _ _).symm]
    rfl
  let f (r a n m : ℕ) := b n * star (c m) *
    ((phase r a n - mu r n) * star (phase r a m - mu r m))
  calc
    _ = ∑ r ∈ q.divisors, ∑ a ∈ FC.U r, ∑ n ∈ S, ∑ m ∈ S, f r a n m := by
      apply sum_congr rfl
      intro r _
      unfold E
      apply sum_congr rfl
      intro a _
      rw [hdiff, hdiff, star_sum, sum_mul]
      apply sum_congr rfl
      intro n _
      rw [mul_sum]
      apply sum_congr rfl
      intro m _
      unfold f
      rw [star_mul]
      ring
    _ = _ := by
      rw [swapExpand]
      apply sum_congr rfl
      intro n _
      rw [swapExpand]
      apply sum_congr rfl
      intro m _
      simp only [f, mul_sum]
      rfl

end FC

namespace FC
open Finset
open scoped Classical

private lemma vweight (r : ℕ) [NeZero r] (x y : ℕ) :
    (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ r)).erase 1,
      χ (x : ZMod r) * star (χ (y : ZMod r))) / (r.totient:ℂ) =
      if Nat.Coprime x r ∧ Nat.Coprime y r then
        ((if x % r = y % r then (1:ℂ) else 0) - 1/(r.totient:ℂ)) else 0 := by
  by_cases hx : Nat.Coprime x r
  swap
  · have hu : ¬ IsUnit (x : ZMod r) := mt (ZMod.isUnit_iff_coprime x r).mp hx
    simp [MulChar.map_nonunit _ hu,hx]
  by_cases hy : Nat.Coprime y r
  swap
  · have hu : ¬ IsUnit (y : ZMod r) := mt (ZMod.isUnit_iff_coprime y r).mp hy
    simp [MulChar.map_nonunit _ hu,hy]
  have hux := (ZMod.isUnit_iff_coprime x r).mpr hx
  have huy := (ZMod.isUnit_iff_coprime y r).mpr hy
  have hs (χ : DirichletCharacter ℂ r) :
      χ (x : ZMod r) * star (χ (y : ZMod r)) = χ (y : ZMod r)⁻¹ * χ (x : ZMod r) := by
    have hinv : Ring.inverse (y : ZMod r) = (y : ZMod r)⁻¹ :=
      (Ring.inverse_unit huy.unit).trans (ZMod.inv_coe_unit huy.unit).symm
    rw [MulChar.star_apply',MulChar.inv_apply, hinv]
    exact mul_comm _ _
  rw [sum_erase_eq_sub (mem_univ _), MulChar.one_apply hux, MulChar.one_apply huy, star_one,one_mul]
  simp_rw [hs]
  rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ huy, ite_eq_left (And.intro hx hy)]
  simp only [ZMod.natCast_eq_natCast_iff', show y % r = x % r ↔ x % r = y % r from eq_comm]
  have hr : (r.totient:ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne r))).ne'
  split <;> field_simp <;> ring

theorem vexpand (q r : ℕ) (hr : 0 < r) (S : Finset ℕ) (b c : ℕ → ℂ) :
    V q r S b c = ∑ n ∈ S, ∑ m ∈ S, b n * star (c m) *
      (if (q/r) ∣ n ∧ (q/r) ∣ m ∧ Nat.Coprime (n/(q/r)) r ∧ Nat.Coprime (m/(q/r)) r then
        ((if (n/(q/r)) % r = (m/(q/r)) % r then (1:ℂ) else 0) - 1/(r.totient:ℂ)) else 0) := by
  let _ : NeZero r := ⟨hr.ne'⟩
  rw [V, dite_eq_left hr]
  dsimp only
  simp_rw [star_sum,star_mul,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm,Finset.sum_div,Finset.sum_filter]
  refine sum_congr rfl ?_
  intro n _
  split
  next hn =>
    rw [sum_comm,Finset.sum_div,Finset.sum_filter]
    refine sum_congr rfl ?_
    intro m _
    split
    next hm =>
      simp only [hn,hm,true_and]
      rw [← vweight]
      simp only [div_eq_mul_inv, ← mul_assoc]
      rw [Finset.mul_sum]
      congr 1
      refine sum_congr rfl ?_
      intros; ring
    next hm => simp [hm]
  next hn => simp [hn]


private lemma vquot {q r : ℕ} (hq : 0 < q) (hr : r ∣ q) : q / (q/r) = r := by
  have hp := Nat.div_pos (Nat.le_of_dvd hq hr) (Nat.pos_of_dvd_of_pos hr hq)
  exact (congrArg (fun t => t / (q/r)) (Nat.div_mul_cancel hr).symm).trans
    (Nat.mul_div_cancel_left r hp)

private lemma vcrit {q r : ℕ} (hq : 0 < q) (hr : r ∣ q) (n : ℕ) :
    ((q/r) ∣ n ∧ Nat.Coprime (n/(q/r)) r) ↔ Nat.gcd n q = q/r := by
  let d := q/r
  have hd : 0 < d := Nat.div_pos (Nat.le_of_dvd hq hr) (Nat.pos_of_dvd_of_pos hr hq)
  have ht (h : d ∣ n) : Nat.gcd n q = d * Nat.gcd (n/d) r := by
    rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' h, Nat.div_mul_cancel hr]
  constructor
  · rintro ⟨h,hc⟩
    rw [ht h, hc, Nat.mul_one]
  · intro he
    have h : d ∣ n := by unfold d; rw [← he]; exact Nat.gcd_dvd_left n q
    refine ⟨h, ?_⟩
    change Nat.gcd (n/d) r = 1
    exact Nat.eq_of_mul_eq_mul_left hd ((ht h).symm.trans (he.trans (Nat.mul_one d).symm))

private lemma vres {q r n m : ℕ} (hq : 0 < q) (hr : r ∣ q)
    (hn : (q/r) ∣ n) (hm : (q/r) ∣ m) :
    (n/(q/r)) % r = (m/(q/r)) % r ↔ n % q = m % q := by
  have hd := Nat.div_pos (Nat.le_of_dvd hq hr) (Nat.pos_of_dvd_of_pos hr hq)
  have hinj (a b : ℕ) : a = b ↔ (q/r)*a = (q/r)*b :=
    ⟨congrArg ((q/r) * ·), Nat.eq_of_mul_eq_mul_left hd⟩
  rw [hinj ((n/(q/r)) % r),← Nat.mul_mod_mul_left,← Nat.mul_mod_mul_left,
    Nat.mul_div_cancel' hn,Nat.mul_div_cancel' hm,Nat.div_mul_cancel hr]

private lemma vgroup (q : ℕ) (hq : 0 < q) (n m : ℕ) :
    (∑ r ∈ q.divisors, if (q/r) ∣ n ∧ (q/r) ∣ m ∧ Nat.Coprime (n/(q/r)) r ∧ Nat.Coprime (m/(q/r)) r then
        ((if (n/(q/r)) % r = (m/(q/r)) % r then (1:ℂ) else 0) - 1/(r.totient:ℂ)) else 0) =
      (if n % q = m % q then (1:ℂ) else 0) -
        (if Nat.gcd n q = Nat.gcd m q then (1:ℂ) / ((q / Nat.gcd m q).totient : ℂ) else 0) := by
  have hm := Nat.gcd_dvd_right m q
  have hr := Nat.div_dvd_of_dvd hm
  have hmem := Nat.mem_divisors.mpr ⟨hr,hq.ne'⟩
  rw [sum_eq_single_of_mem (q / Nat.gcd m q) hmem]
  · obtain ⟨hdm,hcm⟩ := (vcrit hq hr m).mpr (vquot hq hm).symm
    by_cases he : Nat.gcd n q = Nat.gcd m q
    · obtain ⟨hdn,hcn⟩ := (vcrit hq hr n).mpr (he.trans (vquot hq hm).symm)
      rw [ite_eq_left ⟨hdn,hdm,hcn,hcm⟩,ite_eq_left he]
      simp only [vres hq hr hdn hdm]
    · have hh : n % q ≠ m % q := by
        intro h
        apply he
        rw [Nat.gcd_comm n, Nat.gcd_comm m, Nat.gcd_rec q n, Nat.gcd_rec q m, h]
      rw [ite_eq_right hh,ite_eq_right he,sub_zero]
      apply ite_eq_right
      rintro ⟨hdn,_,hcn,_⟩
      exact he (((vcrit hq hr n).mp ⟨hdn,hcn⟩).trans (vquot hq hm))
  · intro r hr' hne
    apply ite_eq_right
    rintro ⟨_,hmd,_,hmc⟩
    have hd := (Nat.mem_divisors.mp hr').1
    apply hne
    rw [(vcrit hq hd m).mp ⟨hmd,hmc⟩,vquot hq hd]

theorem vsum (q : ℕ) (hq : 0 < q) (S : Finset ℕ) (b c : ℕ → ℂ) :
    (∑ r ∈ q.divisors, V q r S b c) =
      ∑ n ∈ S, ∑ m ∈ S, b n * star (c m) *
        ((if n % q = m % q then (1:ℂ) else 0) -
        (if Nat.gcd n q = Nat.gcd m q then (1:ℂ) / ((q / Nat.gcd m q).totient : ℂ) else 0)) := by
  rw [sum_congr rfl (fun r hr => vexpand q r (Nat.pos_of_mem_divisors hr) S b c), sum_comm]
  refine sum_congr rfl ?_
  intro n _
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro m _
  rw [← mul_sum, vgroup q hq]

end FC

theorem Conjectures.Goldbach.RoughFareyCovarianceOverGcdClasses : (by
  classical
  exact
    ∀ (q : ℕ) (S : Finset ℕ) (b c : ℕ → ℂ), 0 < q →
    let e := fun t : ℝ => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
    let U := fun r : ℕ => (Finset.range r).filter (fun a => a.Coprime r)
    let F := fun (r a : ℕ) (w : ℕ → ℂ) =>
      ∑ n ∈ S, w n * e ((a : ℝ) * n / r)
    let C := fun (r : ℕ) (w : ℕ → ℂ) => ∑ n ∈ S,
      let h := r / Nat.gcd n r
      w n * ((ArithmeticFunction.moebius h : ℝ) : ℂ) / (h.totient : ℂ)
    let E := fun r : ℕ => ∑ a ∈ U r, (F r a b - C r b) * star (F r a c - C r c)
    let V := fun r : ℕ =>
      if h : 0 < r then
        letI : NeZero r := ⟨h.ne'⟩
        let d := q / r
        let W := fun (w : ℕ → ℂ) (χ : DirichletCharacter ℂ r) =>
          ∑ n ∈ S.filter (fun n => d ∣ n), w n * χ ((n / d : ℕ) : ZMod r)
        (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).erase 1,
          W b χ * star (W c χ)) / (r.totient : ℂ)
      else (0 : ℂ)
    (∑ r ∈ q.divisors, E r) = (q : ℂ) * ∑ r ∈ q.divisors, V r) := by
  classical
  intro q S b c hq e U F C E V
  have he : (∑ r ∈ q.divisors, E r) =
      ∑ n ∈ S, ∑ m ∈ S, b n * star (c m) *
        (∑ r ∈ q.divisors, ∑ a ∈ FC.U r, (FC.phase r a n - FC.mu r n) *
          star (FC.phase r a m - FC.mu r m)) := FC.expand q S b c
  rw [he]
  change _ = (q:ℂ) * ∑ r ∈ q.divisors, FC.V q r S b c
  rw [FC.vsum q hq S b c, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [FC.kernel q n m hq, mul_left_comm]
