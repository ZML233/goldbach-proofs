import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Abel
import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.Hpz69sProject : (by
  classical
  exact
    ∀ (n : ℕ) (z T : ZMod (n+2) → ℝ) (H : Finset ℕ) (w : ℕ → ℝ),
      (∑ t, z t) = 0 →
      (∀ t, T t - T (t-1) = ∑ a, z a * z (t-a)) →
      (∀ h ∈ H, 0 < h ∧ 2*h ≤ n+2) →
      let U := ∑ t, (z t)^2
      let m := (∑ t, T t) / ((n : ℝ)+2)
      let V := ∑ t, (T t-m)^2
      let S := ∑ h ∈ H, w h
      let G := ∑ h ∈ H, ∑ j ∈ H, w h * w j * (min h j : ℕ)
      let E := fun h : ℕ => ∑ t : ZMod (n+2), (∑ j ∈ Finset.range h, z (t-j))^2
      ((∑ h ∈ H, w h * E h) - S*U)^2 ≤ (2*V-U^2)*(G-S^2)) := by
  classical
  have primitive :
    ∀ (n : ℕ) (z T : ZMod (n+2) → ℝ),
      (∑ t, z t) = 0 →
      (∀ t, T t - T (t-1) = ∑ a, z a * z (t-a)) →
      let m := (∑ t, T t) / ((n : ℝ)+2)
      ∃ C : ZMod (n+2) → ℝ, (∑ t, C t) = 0 ∧
        (∀ t, C t - C (t-1) = ∑ a, z a * z (a+t)) ∧
        (∑ t, (C t)^2) = ∑ t, (T t-m)^2 := by
    intro n z T hz ht m
    let N := (n:ℝ)+2
    have pos : 0 < N := by unfold N; linarith [Nat.cast_nonneg (α := ℝ) n]
    let v := fun t : ZMod (n+2) => -(t.val : ℝ)/N
    have step (t : ZMod (n+2)) : v t - v (t-1) = (if t = 0 then 1 else 0) - 1/N := by
      unfold v
      rw [← sub_div]
      split
      next h =>
        rw [h,zero_sub,ZMod.val_neg_one,ZMod.val_zero,Nat.cast_zero,Nat.cast_succ]
        conv => rhs;lhs;rw [← div_self pos.ne']
        rw [← sub_div]
        unfold N
        ring
      next h =>
        have a : (1:ZMod (n+2)).val = 1 := ZMod.val_one'' (by omega)
        have b : (1:ZMod (n+2)).val ≤ t.val := by
          rw [a]
          have u := mt (ZMod.val_eq_zero t).mp h
          omega
        rw [ZMod.val_sub b,Nat.cast_sub b,a,Nat.cast_one]
        ring
    let u := fun t => ∑ a, z a * v (t-a)
    have du (t) : u t - u (t-1) = z t := by
      unfold u
      rw [← Finset.sum_sub_distrib]
      have form (a) : z a * v (t-a) - z a * v (t-1-a) =
          (if a=t then z a else 0) - z a * (1/N) := by
        rw [← mul_sub,sub_right_comm t 1 a,step,mul_sub]
        simp [sub_eq_zero,eq_comm]
      simp_rw [form]
      rw [Finset.sum_sub_distrib,← Finset.sum_mul,hz]
      simp
    let C := fun t => ∑ a, z a * u (a+t)
    let D := fun t => ∑ a, z a * u (t-a)
    have cs : (∑ t, C t) = 0 := by
      unfold C
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum,show ∀ a, (∑ t, u (a+t)) = ∑ t, u t from
        fun a => Equiv.sum_comp (Equiv.addLeft a) u]
      rw [← Finset.sum_mul,hz,zero_mul]
    have ds : (∑ t, D t) = 0 := by
      unfold D
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum,show ∀ a, (∑ t, u (t-a)) = ∑ t, u t from
        fun a => Equiv.sum_comp (Equiv.subRight a) u]
      rw [← Finset.sum_mul,hz,zero_mul]
    have dd (t) : T t - D t = T (t-1) - D (t-1) := by
      have e : D t - D (t-1) = ∑ a, z a * z (t-a) := by
        unfold D
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro a _
        rw [← mul_sub,sub_right_comm t 1 a,du]
      linarith [ht t]
    have const (t : ZMod (n+2)) : T t - D t = T 0 - D 0 := by
      rw [← ZMod.natCast_zmod_val t]
      generalize t.val = k
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.cast_succ,dd,add_sub_cancel_right,ih]
    have mean : m = T 0 - D 0 := by
      have e := Finset.sum_congr (s₁ := Finset.univ) rfl (fun t _ => const t)
      rw [Finset.sum_sub_distrib,ds,sub_zero,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,
        Nat.cast_add,Nat.cast_ofNat] at e
      exact (div_eq_iff pos.ne').mpr (e.trans (mul_comm _ _))
    refine ⟨C,cs,?_,?_⟩
    · intro t
      unfold C
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro a _
      rw [← mul_sub,← add_sub_assoc,du]
    · have form (g : ZMod (n+2) → ZMod (n+2) → ℝ) :
          (∑ t, (∑ a, g t a)^2) = ∑ a, ∑ b, ∑ t, g t a * g t b := by
        simp only [sq,Finset.sum_mul]
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      have e (t) : T t-m = D t := by linarith [const t]
      simp_rw [e]
      unfold C D
      rw [form,form]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [← Equiv.sum_comp (Equiv.addLeft (a+b)) (fun t => z a * u (t-a) * (z b * u (t-b)))]
      apply Finset.sum_congr rfl
      intro t _
      change _ = z a * u (a+b+t-a) * (z b * u (a+b+t-b))
      rw [show a+b+t-a = b+t by abel,show a+b+t-b = a+t by abel]
      ring
  have stencil :
    ∀ (n : ℕ) (z C : ZMod (n+2) → ℝ) (H : Finset ℕ) (w : ℕ → ℝ),
      (∀ t, C t - C (t-1) = ∑ a, z a * z (a+t)) →
      (∀ h ∈ H, 0 < h ∧ 2*h ≤ n+2) →
      let K := fun t : ZMod (n+2) => ∑ h ∈ H,
        ((if t.val < h then w h else 0) - (if n+2 ≤ t.val+h then w h else 0))
      let E := fun h : ℕ => ∑ t : ZMod (n+2), (∑ j ∈ Finset.range h, z (t-j))^2
      (∑ h ∈ H, w h * E h) = (∑ t, C t * K t) ∧
        (∑ t, (K t)^2) = 2 * ∑ h ∈ H, ∑ j ∈ H, w h * w j * (min h j : ℕ) := by
    intro n z C H w corr valid K E
    let B := fun (h : ℕ) (t : ZMod (n+2)) =>
      (if t.val < h then w h else 0) - (if n+2 ≤ t.val+h then w h else 0)
    have val (i h : ℕ) (hi : i < h) (hh : h ≤ n+2) :
        ((i:ZMod (n+2))-h).val = n+2-h+i := by
      have u : ((n+2-h+i:ℕ):ZMod (n+2)) = i-h := by
        rw [Nat.cast_add,Nat.cast_sub hh,ZMod.natCast_self]
        abel
      rw [← u,ZMod.val_natCast_of_lt (by omega)]
    have pair (h) (hh : h ∈ H) (f : ZMod (n+2) → ℝ) :
        (∑ t, f t * B h t) = w h * ∑ i ∈ Finset.range h, (f i - f (i-h)) := by
      have l := (valid h hh).2
      unfold B
      simp only [mul_sub,mul_ite,mul_zero,Finset.sum_sub_distrib,← Finset.sum_filter,
        Finset.mul_sum]
      congr 1
      · symm
        refine Finset.sum_bij (fun i _ => (i:ZMod (n+2))) ?_ ?_ ?_ ?_
        · intro i hi
          have a := Finset.mem_range.mp hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [ZMod.val_natCast_of_lt (by omega)];exact a⟩
        · intro i hi j hj e
          have a := Finset.mem_range.mp hi
          have b := Finset.mem_range.mp hj
          have u := congrArg ZMod.val e
          rwa [ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at u
        · intro t ht
          exact ⟨t.val,Finset.mem_range.mpr (Finset.mem_filter.mp ht).2,ZMod.natCast_zmod_val t⟩
        · intro i _
          exact mul_comm _ _
      · symm
        refine Finset.sum_bij (fun i _ => (i:ZMod (n+2))-h) ?_ ?_ ?_ ?_
        · intro i hi
          have a := Finset.mem_range.mp hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [val i h a (by omega)];omega⟩
        · intro i hi j hj e
          have u := congrArg ZMod.val e
          rw [val i h (Finset.mem_range.mp hi) (by omega),val j h (Finset.mem_range.mp hj) (by omega)] at u
          omega
        · intro t ht
          have a := (Finset.mem_filter.mp ht).2
          have b := t.val_lt
          refine ⟨t.val+h-(n+2),Finset.mem_range.mpr (by omega),?_⟩
          rw [Nat.cast_sub a,Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_self]
          abel
        · intro i _
          exact mul_comm _ _
    have en (h) : E h = ∑ i ∈ Finset.range h, (C i - C (i-h)) := by
      unfold E
      simp only [sq,Finset.sum_mul]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      have term (j : ℕ) : (∑ t : ZMod (n+2), z (t-i) * z (t-j)) =
          C (i-j) - C (i-((j+1:ℕ):ZMod (n+2))) := by
        rw [Nat.cast_succ,← sub_sub,corr]
        rw [← Equiv.sum_comp (Equiv.addRight (i:ZMod (n+2))) (fun t => z (t-i)*z (t-j))]
        simp [add_sub_assoc]
      simp_rw [term]
      simpa using Finset.sum_range_sub' (fun j : ℕ => C (i-j)) h
    have inner (h j) (hh : h ∈ H) (hj : j ∈ H) (u : h ≤ j) :
        (∑ t, B j t * B h t) = 2*(w h*w j*(h:ℝ)) := by
      rw [pair h hh]
      have l := (valid j hj).2
      have e (i) (hi : i ∈ Finset.range h) : B j i - B j (i-h) = 2*w j := by
        have a := Finset.mem_range.mp hi
        unfold B
        rw [val i h a (by omega),ZMod.val_natCast_of_lt (by omega)]
        split_ifs <;> first | omega | ring
      rw [Finset.sum_congr rfl e,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      ring
    constructor
    · change _ = ∑ t, C t * (∑ h ∈ H, B h t)
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ)]
      exact Finset.sum_congr rfl fun h hh => by rw [pair h hh,en]
    · change (∑ t, (∑ h ∈ H, B h t)^2) = _
      simp only [sq,Finset.sum_mul]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro h hh
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      rcases le_total h j with u|u
      · rw [min_eq_left u,← inner h j hh hj u]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      · rw [min_eq_right u,inner j h hj hh u,mul_comm (w j)]
  intro n z T H w hz ht valid U m V S G E
  obtain ⟨C,_,corr,norm⟩ := primitive n z T hz ht
  let K := fun t : ZMod (n+2) => ∑ h ∈ H,
    ((if t.val < h then w h else 0) - (if n+2 ≤ t.val+h then w h else 0))
  have st : (∑ h ∈ H, w h * E h) = (∑ t, C t*K t) ∧ (∑ t, (K t)^2) = 2*G :=
    stencil n z C H w corr valid
  let e := fun t : ZMod (n+2) => (if t=0 then (1:ℝ) else 0) - (if t= -1 then 1 else 0)
  have delta (f : ZMod (n+2) → ℝ) : (∑ t, f t*e t) = f 0 - f (-1) := by
    simp [e,mul_sub,Finset.sum_sub_distrib]
  have ce : C 0 - C (-1) = U := by simpa [U,sq] using corr 0
  have ke : K 0 - K (-1) = 2*S := by
    unfold K S
    rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h hh
    have l := valid h hh
    rw [ZMod.val_zero,ZMod.val_neg_one]
    split_ifs <;> first | omega | ring
  have ee : e 0 - e (-1) = 2 := by
    have one : (1:ZMod (n+2)) ≠ 0 := by
      rw [ne_eq,← ZMod.val_eq_zero,ZMod.val_one'' (by omega)]
      decide
    norm_num [e,one]
  let R := fun (f : ZMod (n+2) → ℝ) a t => f t - a*e t
  have form (f g : ZMod (n+2) → ℝ) (a b : ℝ) :
      (∑ t, R f a t * R g b t) = (∑ t, f t*g t) - b*(f 0-f (-1)) - a*(g 0-g (-1)) + a*b*2 := by
    have id (t) : R f a t * R g b t =
        f t*g t - b*(f t*e t) - a*(g t*e t) + a*b*(e t*e t) := by unfold R;ring
    simp_rw [id,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,delta,ee]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (R C (U/2)) (R K S)
  have cn : (∑ t, C t*C t) = V := by simpa only [sq,V,m] using norm
  have kn : (∑ t, K t*K t) = 2*G := by simpa only [sq] using st.2
  simp only [sq,form,cn,kn,ce,ke] at cs
  rw [st.1]
  linarith
