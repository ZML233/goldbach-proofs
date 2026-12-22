import Mathlib
private theorem pairLoss {I : Type} [Fintype I] (w : I → ℝ) (z : I → ℂ)
    (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, ‖z i‖ = 1) (a b : I) :
    w a*w b*‖z a-z b‖^2 ≤ (∑ i, w i)^2 - ‖∑ i, (w i : ℂ)*z i‖^2 := by
  classical
  let f := fun i => (w i : ℂ)*z i
  have bound (s : Finset I) : ‖∑ i ∈ s, f i‖ ≤ ∑ i ∈ s, w i := by
    apply (norm_sum_le _ _).trans
    exact Finset.sum_le_sum fun i _ => by simp [f,norm_mul,hz,abs_of_nonneg (hw i)]
  have mono := bound Finset.univ
  by_cases e : a=b
  · subst b
    simp only [sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero]
    exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) mono 2)
  let s := (Finset.univ.erase a).erase b
  have eq {M : Type} [AddCommMonoid M] (g : I → M) :
      (∑ i, g i) = (g a+g b) + ∑ i ∈ s, g i := by
    unfold s
    rw [add_assoc,Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm e,Finset.mem_univ _⟩),
      Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  have eq2 : ‖f a+f b‖^2 + w a*w b*‖z a-z b‖^2 = (w a + w b)^2 := by
    have u := congrArg (fun x : ℝ => x^2) (hz a)
    have v := congrArg (fun x : ℝ => x^2) (hz b)
    simp only [f,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im] at u v ⊢
    linear_combination (w a)^2 * u + (w b)^2 * v + (w a*w b)*u + (w a*w b)*v
  have ab : ‖f a+f b‖ ≤ w a+w b := (norm_add_le _ _).trans (by simp [f,norm_mul,hz,abs_of_nonneg (hw a),abs_of_nonneg (hw b)])
  have step := (norm_add_le (f a+f b) (∑ i ∈ s,f i)).trans (add_le_add le_rfl (bound s))
  change _ ≤ (∑ i, w i)^2 - ‖∑ i, f i‖^2
  rw [eq w,eq f]
  nlinarith only [eq2,pow_le_pow_left₀ (norm_nonneg _) step 2,
    mul_le_mul_of_nonneg_right ab ((norm_nonneg _).trans (bound s))]
set_option maxHeartbeats 1000000 in

theorem Conjectures.Goldbach.FerrNextLogStrip : (by
  classical
  exact ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    let w := fun a : (ZMod N)ˣ => if (a : ZMod N).val.Prime then Real.log ((a : ZMod N).val : ℝ) else 0
    let F := fun χ : DirichletCharacter ℂ N => ∑ a : (ZMod N)ˣ, (w a : ℂ) * χ (a : ZMod N)
    let T := fun η : DirichletCharacter ℂ N => ∑ χ : DirichletCharacter ℂ N, χ (-1) * star (F χ) * F (χ * η)
    let d := (N.totient : ℝ)
    let E := (Finset.univ : Finset (DirichletCharacter ℂ N)).filter (fun η => η ≠ 1 ∧ η (-1) = 1)
    let h := fun a : (ZMod N)ˣ => w a * w (-a)
    ∀ (Y : ℕ), 2 ≤ Y → 2 * Y ≤ N →
    2 * (Y:ℝ) * Real.log (Y:ℝ) * Real.log (N:ℝ) * d < (T 1).re →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = N ∧ Y ≤ p ∧ Y ≤ q) := by
  classical
  intro N inst hn he w F T d E h
  let f := fun a : (ZMod N)ˣ => (w a : ℂ)
  have ort (a b : (ZMod N)ˣ) : (∑ χ : DirichletCharacter ℂ N, star (χ (a:ZMod N)) * χ (b:ZMod N)) = if a = b then (N.totient : ℂ) else 0 := by
    simpa only [MulChar.star_apply', MulChar.inv_apply, Ring.inverse_unit, ZMod.inv_coe_unit, Units.val_inj] using DirichletCharacter.sum_char_inv_mul_char_eq ℂ a.isUnit (b:ZMod N)
  have trace (η : DirichletCharacter ℂ N) : T η = (N.totient : ℂ) * ∑ a : (ZMod N)ˣ, f a * f (-a) * η (a : ZMod N) := by
    change (∑ χ : DirichletCharacter ℂ N, χ (-1)*star (F χ)*(∑ b : (ZMod N)ˣ, f b * (χ*η) (b:ZMod N))) = _
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    change (∑ χ : DirichletCharacter ℂ N, χ (-1)*star (∑ a : (ZMod N)ˣ, f a * χ (a:ZMod N)) * (f b * (χ*η) (b:ZMod N))) = _
    simp only [star_sum, star_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    trans ∑ a : (ZMod N)ˣ, (f b*f a*η (b:ZMod N)) * (∑ χ : DirichletCharacter ℂ N, star (χ (a:ZMod N)) * χ ((↑(-b)):ZMod N))
    · apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro χ _
      have hf : star (f a) = f a := by simp [f]
      have neg : χ ((↑(-b)):ZMod N)=χ (-1)*χ (b:ZMod N) := by rw [←map_mul]; simp
      rw [hf, MulChar.mul_apply, neg]
      ring
    · simp only [ort]; simp <;> ring
  have hw (a : (ZMod N)ˣ) : 0 ≤ w a := by
    unfold w
    split
    · rename_i q
      exact Real.log_nonneg (by exact_mod_cast q.one_le)
    · exact le_rfl
  have hd : 0 < d := by unfold d;exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < N)
  let W := fun a => d * h a
  have hW (a : (ZMod N)ˣ) : 0 ≤ W a := mul_nonneg hd.le (mul_nonneg (hw a) (hw (-a)))
  have tr (η : DirichletCharacter ℂ N) :
      T η = ∑ a : (ZMod N)ˣ, (W a : ℂ) * η (a:ZMod N) := by
    rw [trace, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    simp [W,h,d,f,mul_assoc]
  have one : (T 1).re = ∑ a : (ZMod N)ˣ, W a := by
    rw [tr]
    simp [Complex.re_sum]
  intro Y hy hyN gt
  by_contra fail
  let p := fun a : (ZMod N)ˣ => (a:ZMod N).val
  let R := (Finset.univ : Finset (ZMod N)ˣ).filter (fun a => p a < Y)
  let C := d * (Real.log Y * Real.log N)
  have logY := Real.log_nonneg (show (1:ℝ) ≤ Y by exact_mod_cast (show 1 ≤ Y by omega))
  have logN := Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast (show 1 ≤ N by omega))
  have cp : 0 ≤ C := mul_nonneg hd.le (mul_nonneg logY logN)
  have card : R.card ≤ Y := by
    rw [← Finset.card_range Y]
    apply Finset.card_le_card_of_injOn p
    · exact fun _ hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
    · exact fun _ _ _ _ eq => Units.ext (ZMod.val_injective N eq)
  have val (a : (ZMod N)ˣ) : p a < N := ZMod.val_lt _
  have near (a : (ZMod N)ˣ) (u : p a < Y) : W a ≤ C := by
    have bd (i : (ZMod N)ˣ) (k : ℕ) (hk : p i < k) (lk : 0 ≤ Real.log k) : w i ≤ Real.log k := by
      unfold w
      split
      · rename_i q
        exact Real.log_le_log (by exact_mod_cast q.pos) (by exact_mod_cast hk.le)
      · exact lk
    exact mul_le_mul_of_nonneg_left (mul_le_mul (bd a Y u logY) (bd (-a) N (val _) logN) (hw _) logY) hd.le
  have far (a : (ZMod N)ˣ) (u : Y ≤ p a) (v : Y ≤ p (-a)) : W a = 0 := by
    by_cases hp : (p a).Prime
    · by_cases hq : (p (-a)).Prime
      · haveI : NeZero (a:ZMod N) := ⟨ZMod.val_pos.mp hp.pos⟩
        have eq : p (-a) = N - p a := by simp only [p,Units.val_neg,ZMod.val_neg_of_ne_zero]
        have sum : p a + p (-a) = N := by have := val a;omega
        have ne : p a ≠ p (-a) := by
          intro e
          have nd := hp.coprime_iff_not_dvd.mp (ZMod.val_coe_unit_coprime a)
          exact nd ⟨2,by omega⟩
        exact (fail ⟨p a,p (-a),hp,hq,ne,sum,u,v⟩).elim
      · simp only [W,h,w,ite_eq_right (show ¬(↑(-a) : ZMod N).val.Prime from hq),mul_zero]
    · simp [W,h,w,show ¬(a:ZMod N).val.Prime from hp]
  let g := fun a => if p a < Y then C else 0
  have bound (a : (ZMod N)ˣ) : W a ≤ g a + g (-a) := by
    have gp (i) : 0 ≤ g i := by unfold g;split <;> simp [cp]
    by_cases u : p a < Y
    · exact (near a u).trans (by simpa [g,u] using gp (-a))
    by_cases v : p (-a) < Y
    · have t : W a = W (-a) := by simp [W,h,mul_comm]
      rw [t]
      exact (near (-a) v).trans (by simp [g,u,v])
    rw [far a (not_lt.mp u) (not_lt.mp v)]
    exact add_nonneg (gp _) (gp _)
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => bound i)
  rw [Finset.sum_add_distrib,show (∑ a, g (-a)) = ∑ a, g a from
    Fintype.sum_equiv (Equiv.neg _) _ g (fun _ => rfl)] at total
  have gs : (∑ a, g a) ≤ Y * C := by
    unfold g
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) cp
  rw [one] at gt
  unfold C at gs
  linarith only [total,gt,gs]
