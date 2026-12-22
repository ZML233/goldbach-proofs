import Mathlib

/- Compute the sharp window energy by cyclic orthogonality. -/

section
noncomputable section
namespace RSE
open Finset
def e (m n z : ℕ) := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n:ℂ) * (z:ℂ) / (m:ℂ))
def w (m L n : ℕ) := ∑ j ∈ range L, e m n j
def S (m L n z : ℕ) :=
      ∑ j ∈ Finset.range L,
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n:ℂ) *
          ((z:ℂ) + (j:ℂ)) / (m:ℂ))
def val (m L : ℕ) (d : ℕ) : ℝ :=
  let b := m / d
  let r := L % b
  (d.totient : ℝ) * (r:ℝ) * ((b:ℝ) - (r:ℝ))
end RSE
end

section
namespace RSE
open Finset
lemma reduce (m L d : ℕ) (hd : d ∈ m.divisors) :
    (∑ n ∈ (Ico 1 m).filter (fun n => d ∣ n), ‖w m L n‖^2) =
    ∑ k ∈ Ico 1 (m/d), ‖w (m/d) L k‖^2 := by
  have hp := Nat.pos_of_mem_divisors hd
  have h := Nat.dvd_of_mem_divisors hd
  have hdm : d * (m/d) = m := Nat.mul_div_cancel' h
  have hs : (Ico 1 m).filter (fun n => d ∣ n) =
      (Ico 1 (m/d)).image (fun k => d*k) := by
    ext n
    simp only [mem_filter,mem_Ico,mem_image]
    constructor
    · rintro ⟨⟨ha,hb⟩,⟨k,rfl⟩⟩
      refine ⟨k,⟨Nat.pos_of_mul_pos_left ha,?_⟩,rfl⟩
      exact (Nat.mul_lt_mul_left hp).mp (hb.trans_eq hdm.symm)
    · rintro ⟨k,⟨ha,hb⟩,rfl⟩
      exact ⟨⟨Nat.mul_pos hp ha,((Nat.mul_lt_mul_left hp).mpr hb).trans_eq hdm⟩,dvd_mul_right _ _⟩
  rw [hs,sum_image (fun i _ j _ h => Nat.eq_of_mul_eq_mul_left hp h)]
  refine sum_congr rfl fun k _ => ?_
  suffices w m L (d*k) = w (m/d) L k by rw [this]
  refine sum_congr rfl fun j _ => ?_
  unfold e
  rw [Nat.cast_mul,Nat.cast_div h (by exact_mod_cast hp.ne' : (d:ℂ) ≠ 0)]
  congr 1
  field_simp

lemma weighted (m L : ℕ) (hm : 0 < m)
    (hw : ∀ b : ℕ, 0 < b → (∑ n ∈ Ico 1 b, ‖w b L n‖^2) =
        ((L % b : ℕ):ℝ) * ((b:ℝ)-((L % b : ℕ):ℝ))) :
    (∑ n ∈ Ico 1 m, ‖w m L n‖^2 * (n.gcd m:ℝ)) = ∑ d ∈ m.divisors, val m L d := by
  have he (n : ℕ) : (n.gcd m:ℝ) = ∑ d ∈ m.divisors, if d ∣ n then (d.totient:ℝ) else 0 := by
    rw [←sum_filter,show m.divisors.filter (fun d => d ∣ n) = (n.gcd m).divisors by
      ext d; simp [Nat.mem_divisors,Nat.dvd_gcd_iff,hm.ne',
        (Nat.gcd_pos_of_pos_right n hm).ne',and_comm]]
    exact_mod_cast (Nat.sum_totient _).symm
  simp_rw [he,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun d hd => ?_
  have hp := Nat.pos_of_mem_divisors hd
  have hb := Nat.div_pos (Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hd)) hp
  simp only [mul_ite,mul_zero,← sum_filter,← sum_mul,reduce m L d hd,hw _ hb]
  unfold val
  ring
end RSE
end

section
namespace RSE
open Finset
private lemma fibre (t : ℕ) [Fact t.Prime] (m : ℕ) (hm : 0 < m) (u y : (ZMod t)ˣ) :
    (univ.filter fun x : (ZMod t)ˣ => u * x^m = y).card ≤ m.gcd (t-1) := by
  classical
  let S := univ.filter fun x : (ZMod t)ˣ => u * x^m = y
  rcases S.eq_empty_or_nonempty with h | ⟨z,hz⟩
  · rw [show (univ.filter fun x : (ZMod t)ˣ => u * x^m = y) = ∅ from h,card_empty]
    exact Nat.zero_le _
  refine le_trans ?_ (IsCyclic.card_pow_eq_one_le (α := (ZMod t)ˣ) (Nat.gcd_pos_of_pos_left (t-1) hm))
  apply card_le_card_of_injOn (fun x => x / z)
  · intro x hx
    have he : x ^ m = z ^ m := mul_left_cancel ((mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm)
    refine mem_filter.mpr ⟨mem_univ _,orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_gcd ?_ ?_)⟩
    · rw [orderOf_dvd_iff_pow_eq_one,div_pow,he,div_self']
    · simpa only [ZMod.card_units_eq_totient,Nat.totient_prime (Fact.out : t.Prime)] using
        (orderOf_dvd_card : orderOf (x/z) ∣ Fintype.card (ZMod t)ˣ)
  · exact fun x _ y _ h => by simpa only [div_mul_cancel] using congrArg (fun r => r * z) h

theorem power (t : ℕ) [Fact t.Prime] (n : ℕ) (hn : 0 < n) (K : (ZMod t)ˣ → ℂ)
    (h : ∑ u, ‖K u‖^2 ≤ 1) :
    (∑ x : (ZMod t)ˣ, ‖K (x^n)‖^2) ≤ (n.gcd (t-1):ℝ) := by
  classical
  have hmap : ∀ x ∈ (univ : Finset (ZMod t)ˣ), x^n ∈ univ := fun _ _ => mem_univ _
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (n.gcd (t-1)) (α:=ℝ))).trans_eq
    (one_mul _))
  rw [← sum_fiberwise_of_maps_to hmap,sum_mul]
  refine sum_le_sum fun y _ => ?_
  have hf := fibre t n hn 1 y
  simp only [one_mul] at hf
  refine le_trans (sum_le_card_nsmul _ _ (‖K y‖^2) (fun x hx => ?_)) ?_
  · rw [(mem_filter.mp hx).2]
  · rw [nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hf) (sq_nonneg _)

theorem sharp (t : ℕ) [Fact t.Prime] (n : ℕ) (_hn : 0 < n) :
    (∑ x : (ZMod t)ˣ, ‖if x^n = 1 then (1:ℂ) else 0‖^2) = (n.gcd (t-1):ℝ) := by
  have hh := IsCyclic.card_powMonoidHom_ker (ZMod t)ˣ n
  change Nat.card {x : (ZMod t)ˣ // x^n = 1} = _ at hh
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient,Nat.totient_prime (Fact.out : t.Prime),Nat.gcd_comm] at hh
  have ht (x : (ZMod t)ˣ) : ‖if x^n = 1 then (1:ℂ) else 0‖^2 =
      if x^n = 1 then (1:ℝ) else 0 := by split <;> simp
  simp only [ht,← sum_filter,sum_const,nsmul_eq_mul,mul_one,hh]
end RSE
end

section
noncomputable section
namespace RSE
open Finset
open scoped ComplexConjugate
namespace Aux

def e (x : ℝ) : ℂ := Complex.exp ((x:ℂ) * (2 * Real.pi * Complex.I))

lemma e_mul (x : ℝ) (k : ℕ) : e (x*k) = e x ^ k := by
  rw [e,e,← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

private lemma orth {N : ℕ} (hN : 0 < N) (H : ℤ) (hl : -(N:ℤ) < H) (hu : H < N) :
    (∑ k ∈ range N, e ((H:ℝ) / (N:ℝ) * k)) = if H = 0 then (N:ℂ) else 0 := by
  by_cases hh : H = 0
  · simp [hh,e]
  rw [ite_eq_right hh]
  let a := (H:ℝ) / N
  have hne : e a ≠ 1 := by
    rw [ne_eq,e,Complex.exp_eq_one_iff]
    rintro ⟨z,hz⟩
    have ha : a = (z:ℝ) := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_intCast]
      exact mul_right_cancel₀ Complex.two_pi_I_ne_zero hz
    have hl' : (-1:ℝ) < a := (lt_div_iff₀ (by positivity : (0:ℝ) < N)).mpr
      (by rw [neg_one_mul]; exact_mod_cast hl)
    have hu' : a < 1 := (div_lt_iff₀ (by positivity : (0:ℝ) < N)).mpr
      (by rw [one_mul]; exact_mod_cast hu)
    rw [ha] at hl' hu'
    have hz1 : -1 < z := by exact_mod_cast hl'
    have hz2 : z < 1 := by exact_mod_cast hu'
    have hz0 : z = 0 := by omega
    simp [hz0,a,hN.ne'] at ha
    exact hh ha
  have hpow : e a ^ N = 1 := by
    rw [← e_mul, show a * N = H by unfold a; field_simp, e, Complex.ofReal_intCast]
    exact Complex.exp_int_mul_two_pi_mul_I _
  simp_rw [e_mul]
  exact (mul_eq_zero.mp ((geom_sum_mul (e a) N).trans (sub_eq_zero.mpr hpow))).resolve_right
    (sub_ne_zero.mpr hne)


lemma e_diag (m i j : ℕ) (hm : 0 < m) (hi : i < m) (hj : j < m) :
    (∑ z ∈ range m, RSE.e m i z * conj (RSE.e m j z)) =
      if i = j then (m:ℂ) else 0 := by
  have ho := orth hm ((i:ℤ)-j) (by omega) (by omega)
  simp only [sub_eq_zero, Nat.cast_inj] at ho
  rw [← ho]
  refine sum_congr rfl fun z _ => ?_
  rw [RSE.e,RSE.e,← Complex.exp_conj,← Complex.exp_add,e]
  congr 1
  simp only [map_div₀,map_mul,Complex.conj_ofReal,Complex.conj_I,map_natCast,map_ofNat]
  push_cast
  ring
end Aux

theorem parse (m : ℕ) (hm : 0 < m) (c : ℕ → ℂ) :
    (∑ z ∈ range m, ‖∑ n ∈ range m, e m n z * c n‖^2) =
      (m:ℝ) * ∑ n ∈ range m, ‖c n‖^2 := by
  have ex (z : ℕ) : ((‖∑ n ∈ range m, e m n z * c n‖^2:ℝ):ℂ) =
      ∑ i ∈ range m, ∑ j ∈ range m,
        c i * conj (c j) * (e m i z * conj (e m j z)) := by
    rw [Complex.sq_norm,← Complex.mul_conj,map_sum,sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [map_mul]
    ring
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sum,mul_sum]
  simp_rw [ex]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  calc
    _ = ∑ j ∈ range m, if i = j then c i * conj (c j) * (m:ℂ) else 0 := by
      refine sum_congr rfl fun j hj => ?_
      rw [← mul_sum,Aux.e_diag m i j hm (mem_range.mp hi) (mem_range.mp hj),mul_ite,mul_zero]
    _ = _ := by
      rw [sum_ite_eq,ite_eq_left hi,Complex.mul_conj,Complex.normSq_eq_norm_sq,mul_comm]

private lemma remove_zero {A : Type} [AddCommMonoid A] (m : ℕ) (hm : 0 < m)
    (f : ℕ → A) (hf : f 0 = 0) :
    (∑ n ∈ range m, f n) = ∑ n ∈ Ico 1 m, f n := by
  rw [← sum_range_add_sum_Ico f (show 1 ≤ m from hm),sum_range_one,hf,zero_add]

lemma S_factor (m L n z : ℕ) : S m L n z = e m n z * w m L n := by
  unfold S w
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [e,e,← Complex.exp_add]
  congr 1
  ring

theorem parseI (m L : ℕ) (hm : 0 < m) (c : ℕ → ℂ) :
    (∑ z ∈ range m, ‖∑ n ∈ Ico 1 m, S m L n z * c n‖^2) =
      (m:ℝ) * ∑ n ∈ Ico 1 m, ‖w m L n‖^2 * ‖c n‖^2 := by
  let f (n : ℕ) : ℂ := if n=0 then 0 else w m L n * c n
  have ha (z : ℕ) : (∑ n ∈ Ico 1 m, S m L n z * c n) =
      ∑ n ∈ range m, e m n z * f n := by
    rw [remove_zero m hm _ (by simp [f])]
    refine sum_congr rfl fun n hn => ?_
    simp [f, Nat.ne_of_gt (mem_Ico.mp hn).1,S_factor,mul_assoc]
  simp_rw [ha]
  rw [parse m hm f,remove_zero m hm _ (by simp [f])]
  refine congrArg ((m:ℝ) * ·) (sum_congr rfl fun n hn => ?_)
  simp [f,Nat.ne_of_gt (mem_Ico.mp hn).1,mul_pow]

end RSE
end

section
namespace RSE
open Finset

private lemma window_mod (m L n : ℕ) (hm : 0 < m) (hn : n ∈ Ico 1 m) :
    w m L n = w m (L % m) n := by
  let _ : NeZero m := ⟨hm.ne'⟩
  have he (j : ℕ) : e m n j = ZMod.stdAddChar ((n:ZMod m) * (j:ZMod m)) := by
    rw [← Nat.cast_mul,ZMod.stdAddChar_apply,ZMod.toCircle_natCast,e,Nat.cast_mul,← mul_assoc]
  have hne : e m n 1 ≠ 1 := by
    rw [he,Nat.cast_one,mul_one,ne_eq,← (ZMod.stdAddChar (N:=m)).map_zero_eq_one,
      ZMod.injective_stdAddChar.eq_iff,ZMod.natCast_eq_zero_iff]
    exact fun h => (mem_Ico.mp hn).2.not_ge (Nat.le_of_dvd (mem_Ico.mp hn).1 h)
  have hpow (j : ℕ) : e m n j = (e m n 1)^j := by
    rw [e,e,← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
  unfold w
  have hsum (k : ℕ) : (∑ j ∈ range k, e m n j) = ∑ j ∈ range k, (e m n 1)^j :=
    sum_congr rfl fun j _ => hpow j
  rw [hsum,hsum,geom_sum_mul,geom_sum_mul]
  rw [← hpow,← hpow,he,he,ZMod.natCast_mod]

theorem window (m L : ℕ) (hm : 0 < m)
    (hp : ∀ c : ℕ → ℂ, (∑ z ∈ range m, ‖∑ n ∈ range m, e m n z * c n‖^2) =
      (m:ℝ) * ∑ n ∈ range m, ‖c n‖^2) :
    (∑ n ∈ Ico 1 m, ‖w m L n‖^2) = ((L % m : ℕ):ℝ) * ((m:ℝ)-((L % m : ℕ):ℝ)) := by
  let r := L % m
  have hr : r < m := Nat.mod_lt _ hm
  let c (i : ℕ) : ℂ := if i < r then 1 else 0
  have hf : (range m).filter (· < r) = range r := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  have hc (z : ℕ) : (∑ n ∈ range m, e m n z * c n) = w m r z := by
    simp only [c,mul_ite,mul_one,mul_zero,← sum_filter,hf,w]
    refine sum_congr rfl fun n _ => ?_
    unfold e
    congr 1
    ring
  have hm' : (∑ i ∈ range m, ‖c i‖^2) = (r:ℝ) := by
    have h (i : ℕ) : ‖c i‖^2 = if i < r then (1:ℝ) else 0 := by
      unfold c
      split <;> simp
    simp only [h,← sum_filter,hf]
    simp
  have h := hp c
  simp_rw [hc,hm'] at h
  rw [← sum_range_add_sum_Ico _ hm, sum_range_one] at h
  have hz : w m r 0 = (r:ℂ) := by simp [w,e]
  rw [hz,Complex.norm_natCast] at h
  refine Eq.trans (sum_congr rfl fun n hn => congrArg (fun x : ℂ => ‖x‖^2)
    (window_mod m L n hm hn)) ?_
  change _ = (r:ℝ) * (m-r)
  linear_combination h

end RSE
end

section
open Finset RSE

theorem Conjectures.Goldbach.RoughSharpWindowEnergyAlongMultiplicativePowers : (by
  classical
  exact
    ∀ (t : ℕ) [Fact t.Prime] (L : ℕ), L ≤ t-1 →
    let m := t-1
    let S := fun n z : ℕ =>
      ∑ j ∈ Finset.range L,
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n:ℂ) *
          ((z:ℂ) + (j:ℂ)) / (m:ℂ))
    let E := fun K : ℕ → (ZMod t)ˣ → ℂ =>
      ∑ x : (ZMod t)ˣ, ∑ z ∈ Finset.range m,
        ‖∑ n ∈ Finset.Ico 1 m, S n z * K n (x ^ n)‖^2
    IsGreatest {y : ℝ | ∃ K : ℕ → (ZMod t)ˣ → ℂ,
        (∀ n ∈ Finset.Ico 1 m, (∑ u, ‖K n u‖^2) ≤ 1) ∧ y = E K}
      ((m:ℝ) * ∑ d ∈ m.divisors,
        let b := m / d
        let r := L % b
        (d.totient : ℝ) * (r:ℝ) * ((b:ℝ) - (r:ℝ)))) := by

  classical
  intro t inst L _hL m S E
  have ht : t.Prime := Fact.out
  have hm : 0 < m := Nat.sub_pos_of_lt ht.one_lt
  have hE (K : ℕ → (ZMod t)ˣ → ℂ) :
      E K = (m:ℝ) * ∑ n ∈ Ico 1 m, ‖w m L n‖^2 * ∑ x : (ZMod t)ˣ, ‖K n (x^n)‖^2 := by
    unfold E
    change (∑ x : (ZMod t)ˣ, ∑ z ∈ range m,
      ‖∑ n ∈ Ico 1 m, RSE.S m L n z * K n (x^n)‖^2) = _
    simp_rw [fun x : (ZMod t)ˣ => RSE.parseI m L hm (fun n => K n (x^n))]
    rw [← mul_sum,sum_comm]
    simp_rw [←mul_sum]
  have hd := RSE.weighted m L hm (fun b hb => RSE.window b L hb (RSE.parse b hb))
  change IsGreatest _ ((m:ℝ) * ∑ d ∈ m.divisors, RSE.val m L d)
  rw [← hd]
  constructor
  · let K := fun (_ : ℕ) (u : (ZMod t)ˣ) => if u = 1 then (1:ℂ) else 0
    refine ⟨K,fun _ _ => ?_,?_⟩
    · simp [K,apply_ite,ite_pow]
    rw [hE]
    refine congrArg ((m:ℝ) * ·) (sum_congr rfl fun n hn => ?_)
    exact congrArg (‖w m L n‖^2 * ·) (RSE.sharp t n (mem_Ico.mp hn).1).symm
  · rintro y ⟨K,hK,rfl⟩
    rw [hE]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun n hn => ?_) (by positivity)
    exact mul_le_mul_of_nonneg_left (RSE.power t n (mem_Ico.mp hn).1 (K n) (hK n hn)) (sq_nonneg _)
end
