import Conjectures.Erdos.Oai14OrderWitness.Methods
import Conjectures.Erdos.Oai14OrderTriple.SpectralPrice2
/-
SPDX-License-Identifier: Apache-2.0

Height and local estimates for the two potentially unmarked terms.

This proof uses the order-triple argument of OpenAI. It retains the
valuation surplus and the dependence of the cubic majorant on the
ratio of the marked term to the largest term. Logarithms are natural
except for the integer height indices, which count quarter bits.
-/

/-

The dihedral estimate on a variable portion of the diagonal.
Based on OrderTriple.Archimedean and OrderTriple.Covers by OpenAI.
-/

noncomputable section
namespace OrderTriple.Witness
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Real

/-- An upper bound for the positive root at all ratios up to b³. -/
structure ArchPrice (b z K : ℝ) : Prop where
  pos : 0 < z
  mono : b ≤ z
  cubic : 3*b^2*z + 4 - 2*b^3 < z^3
  price : log z / 2 ≤ K

variable {a b z K y Z : ℝ}

lemma ArchPrice.root (P : ArchPrice b z K) (ha : 0 ≤ a) (hab : a ≤ b^3)
    (hy : y^3 = a^2) (hZ : Z^3 = 3*y*Z + 4 - 2*a) :
    Z < z := by
  let u : ℝ := a ^ (1 / 3 : ℝ)
  have hu : 0 ≤ u := by unfold u; positivity
  have hu' : u^3 = a := by
    rw [show u = a ^ (((3:ℕ):ℝ)⁻¹) by simp [u]]
    exact rpow_inv_natCast_pow ha (by decide)
  have hub : u ≤ b := cube_mono.le_iff_le.mp (by rwa [hu'])
  have hy' : y = u^2 := cube_mono.injective (by
    rw [hy, ← hu']
    ring)
  rw [hy', ← hu'] at hZ
  have h₁ := mul_nonneg (sub_nonneg.mpr P.mono)
    (sub_nonneg.mpr (pow_le_pow_left₀ hu hub 2))
  have h₂ := mul_nonneg (sq_nonneg (b-u)) (show 0 ≤ b+2*u by linarith)
  by_contra! hc
  have hzu : 0 ≤ z-u := sub_nonneg.mpr (hub.trans P.mono)
  have hzz : 0 ≤ Z-z := sub_nonneg.mpr hc
  have h₃ := mul_nonneg hzz (show 0 ≤ Z^2 + Z*z + z^2 - 3*u^2 by
    have hz := P.pos
    linarith only [sq_nonneg (Z-z), mul_nonneg hz.le hzz,
      mul_nonneg hzu (show 0 ≤ z+u by positivity)])
  linarith only [P.cubic,h₁,h₂,h₃,hZ]

lemma ArchPrice.scaled {M : ℝ} (P : ArchPrice b z K) (hM : 0 < M)
    (ha : 0 ≤ a) (hab : a ≤ b^3*M) (hy : y^3 = a^2) (hp : 0 < Z)
    (hZ : Z^3 = 3*y*Z + 2*(2*M-a)) :
    log Z / 2 ≤ log M / 6 + K := by
  let r := M^(1/3:ℝ)
  have hr : 0 < r := by unfold r; positivity
  have he : r^3 = M := by
    rw [show r = M ^ (((3:ℕ):ℝ)⁻¹) by simp [r]]
    exact rpow_inv_natCast_pow hM.le (by decide)
  have hs : Z/r < z := by
    apply P.root (a := a/r^3) (y := y/r^2)
    · positivity
    · rwa [he, div_le_iff₀ hM]
    · rw [div_pow, div_pow, hy]
      ring
    · rw [← he] at hZ
      field_simp
      linear_combination hZ
  have hh := log_lt_log (div_pos hp hr) hs
  rw [log_div hp.ne' hr.ne'] at hh
  have hlog : log M = 3*log r := by rw [← he, log_pow, Nat.cast_ofNat]
  linarith only [hh,hlog,P.price]

variable {t u v : ℕ} {X Y : ℤ}

lemma same_sign (h : Signed t u v X Y) (ht : t ≤ max u v) : 0 < X*Y := by
  have h₁ := h.left
  have h₂ := h.right
  have h₃ := h.diff
  have h₄ := h.sum.b_pos
  have h₅ := h.sum.c_pos
  rcases lt_or_gt_of_ne h.left_ne with hx|hx
  · exact mul_pos_of_neg_of_neg hx (by omega)
  · exact mul_pos hx (by omega)

lemma atInfinity {x y : ℂ} (h : Signed t u v X Y)
    (P : ArchPrice b z K) (ht : (t : ℝ) ≤ b^3 * (max t (max u v) : ℕ))
    (hx : x^2 = X) (hy : y^2 = Y) :
    termInfinity (x+y) (x-y) ≤ logHt t u v / 6 + K := by
  have ha := h.sum.a_pos
  have hm : 0 < (max t (max u v) : ℕ) := by omega
  have hs := h.sum.eqn
  have he : v+u+t = 2*max t (max u v) := by omega
  have he' : (v:ℝ)+u+t = 2*(max t (max u v) : ℕ) := by exact_mod_cast he
  have eq := Y_cube x y
  rw [h.norm_diff hx hy,h.norm_left hx,h.norm_right hy,
      show (v:ℝ)+u = 2*(max t (max u v) : ℕ) - t by linarith only [he']] at eq
  have hp : 0 < ‖x‖^2 + ‖y‖^2 := by
    rw [h.norm_left hx,h.norm_right hy]
    exact add_pos (by exact_mod_cast h.sum.c_pos) (by exact_mod_cast h.sum.b_pos)
  exact P.scaled (by exact_mod_cast hm) (by positivity) ht
    (cube_two_thirds (by positivity)) (Y_pos hp) eq

theorem arch_dihedral (P : ArchPrice b z K) (h : PrimitiveSum t u v)
    (ht : t ≤ max u v) (hp : (t : ℝ) ≤ b^3 * (max t (max u v) : ℕ))
    {g : Nat.Primes → ℝ} (hf : g.HasFiniteSupport)
    (hl : ∀ {X Y : ℤ}, Signed t u v X Y →
      ∀ (p : Nat.Primes) {w x y : PadicAlgCl p.val},
        Shape.hex.Root w → x^2 = X → y^2 = Y → Local .D w (x+y) (x-y) (g p)) :
    primeSum g ≤ logHt t u v / 6 + K + log 3 / 4 + phiD := by
  have hg : Comparison .D := Completion.Suffices.comparison (Realization.suffices_bound .D)
  obtain ⟨X,Y,hs⟩ := signed h
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (X:Qbar) (show 0 < 2 by decide)
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (Y:Qbar) (show 0 < 2 by decide)
  obtain ⟨w,hw⟩ := Shape.hex.exists_root Qbar
  have hn := hs.branch_ne (by decide) hx hy
  refine hg w (fun _ : Unit => x+y) (fun _ => x-y) _ _ hw (fun _ => hn) ?_ hf ?_ ?_
  · intro _ u hu
    exact Quadratic.d hw (same_sign hs ht) hs.ne hx hy ((eq_div_iff hn.2).mp hu)
  · intro σ
    simp only [map_add,map_sub,Fintype.sum_unique,Fintype.card_unit,Nat.cast_one,one_mul]
    exact atInfinity hs P hp (x := σ x) (y := σ y)
      (by rw [← map_pow,hx,map_intCast]) (by rw [← map_pow,hy,map_intCast])
  · intro p σ
    refine ⟨fun _ => g p,fun _ => ?_,by simp⟩
    rw [map_add,map_sub]
    exact hl hs p (hw.map σ)
      (by rw [← map_pow,hx,map_intCast]) (by rw [← map_pow,hy,map_intCast])

end OrderTriple.Witness
end

/-

A height cutoff when only one term may have a prime of order 3 above 3.
The mass argument follows Conjectures.Erdos.Oai14OrderPair.
-/
noncomputable section
namespace OrderTriple.Witness
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

theorem log_mass_bound {n : ℕ} (hn : 0 < n) : mass n ≤ log n := by
  have hd : (base n)^3 ∣ n := by
    apply (Nat.factorization_le_iff_dvd (pow_ne_zero 3 (base_pos n).ne') hn.ne').mp
    rw [Nat.factorization_pow]
    intro p
    rw [Finsupp.smul_apply, base_factorization]
    split
    · rename_i h
      rw [(Finset.mem_filter.mp h).2.2]
      norm_num
    · simp
  have hle : ((base n : ℝ)^3) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_dvd hn hd
  have hpos : 0 < (base n : ℝ) := by exact_mod_cast base_pos n
  have hl := log_le_log (pow_pos hpos 3) hle
  rw [log_pow, Nat.cast_ofNat] at hl
  exact hl

variable {t u v : ℕ} {b z K : ℝ}

structure Pair (t u v : ℕ) : Prop extends PrimitiveSum t u v where
  ft : Full 3 t
  fu : Full 3 u
  fv : Full 3 v
  mu : mass u = 0
  mv : mass v = 0

lemma Pair.swap (h : Pair t u v) : Pair t v u :=
  ⟨h.toPrimitiveSum.acb,h.ft,h.fv,h.fu,h.mv,h.mu⟩

lemma Pair.x (h : Pair t u v) :
    0.10009 * log t < logHt t u v / 12 +
      (if u+v=t then 0.6785 else 0.6757) - saving t := by
  have g : XEstimate := x_estimate
    (Completion.Suffices.comparison (Realization.suffices_bound .X)) x_local
  have hd := g h.toPrimitiveSum h.ft h.fu h.fv
  rw [xBound,h.mu,h.mv] at hd
  linarith only [hd,log_mass_bound h.a_pos]

lemma Pair.d (h : Pair t u v) (P : ArchPrice b z K) (ht : t ≤ max u v)
    (hp : (t : ℝ) ≤ b^3 * (max t (max u v) : ℕ)) :
    0.12199*log u + 0.05112*log v + dEven t u * log 2 - 7/78*log 3 ≤
      logHt t u v / 6 + K + log 3 / 4 + phiD := by
  have hd := arch_dihedral P h.toPrimitiveSum ht hp (sum_d t u v).fin
    (fun hs => d_local hs h.ft h.fu h.fv)
  rw [(sum_d t u v).eq,h.mu,h.mv] at hd
  simpa only [rateD,mul_zero,sub_zero,Bool.false_eq_true,↓reduceIte] using hd

lemma arch455 : ArchPrice 0.769138 1.854884 0.309 := by
  refine ⟨by norm_num,by norm_num,by norm_num,?_⟩
  have h := (enclose 1854884 1000000 617822150 617822170 (by decide) (by decide +kernel)).2
  norm_num at h
  linarith only [h]

lemma log455 : -0.787458 ≤ log 0.455 := by
  have h := (enclose 455 1000 (-787457870) (-787457850) (by decide) (by decide +kernel)).1
  norm_num at h
  linarith only [h]

lemma log545 : -0.606970 ≤ log 0.545 := by
  have h := (enclose 545 1000 (-606969495) (-606969474) (by decide) (by decide +kernel)).1
  norm_num at h
  linarith only [h]

lemma mul_log_bound {m n : ℕ} {a L : ℝ} (hm : 0 < m)
    (ha : 0 < a) (hL : L ≤ log a) (h : a*m ≤ n) :
    L + log m ≤ log n := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have he := log_le_log (mul_pos ha hp) h
  rw [log_mul ha.ne' hp.ne'] at he
  exact le_trans (add_le_add_left hL _) he

lemma power_cutoff {n k : ℕ} (hn : 0 < n) (hl : log n < k * log 2) :
    n < 2^k := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have he : (n:ℝ) < 2^k := by
    rw [←log_lt_log_iff hp (by positivity),log_pow]
    exact hl
  exact_mod_cast he

lemma Pair.sum_bound (h : Pair t u v) (e : u+v=t) : t < 2^59 := by
  have hx := h.x
  rw [logHt,show max t (max u v) = t by omega,ite_eq_left e] at hx
  apply power_cutoff h.a_pos
  push_cast
  linarith only [hx,saving_nonneg t,log_two_gt_d9]

lemma Pair.diffD (h : Pair t u v) (e : t+u=v)
    (ht : (t:ℝ) ≤ 0.455 * v) :
    0.17311 * (log u + log v) < log v / 3 + 2 * (0.309 - 0.072) := by
  have hp : (t:ℝ) ≤ (0.769138:ℝ)^3 * (v:ℝ) := by
    linarith only [ht, Nat.cast_nonneg (α := ℝ) v]
  have d := h.d arch455 (by omega) (by rwa [show max t (max u v)=v by omega])
  have f := h.swap.d arch455 (by omega) (by rwa [show max t (max v u)=v by omega])
  rw [logHt,show max t (max u v)=v by omega] at d
  rw [logHt,show max t (max v u)=v by omega] at f
  simp only [dEven,twoSave,Bool.false_eq_true,↓reduceIte] at d f
  by_cases ht : 2 ∣ t
  · simp only [ht,↓reduceIte] at d f
    linarith only [d,f,phiD_lt,log_two_gt_d9,log_three_lt_d9]
  have hu : (2 ∣ u) ↔ ¬2 ∣ v := by omega
  simp only [hu,ht,↓reduceIte] at d f
  split_ifs at * <;> linarith only [d,f,phiD_lt,log_two_gt_d9,log_three_lt_d9]

lemma Pair.diff_bound (h : Pair t u v) (e : t+u=v) : v < 2^65 := by
  apply power_cutoff h.c_pos
  push_cast
  rcases le_total (t:ℝ) (0.455 * v) with ht|ht
  · have d := h.diffD e ht
    have ec : (t:ℝ) + u = v := by exact_mod_cast e
    have hu := mul_log_bound (n := u) h.c_pos (by norm_num) log545 (by linarith only [ec,ht])
    linarith only [d,hu,log_two_gt_d9]
  · have hx := h.x
    have hs := h.b_pos
    rw [logHt,show max t (max u v) = v by omega, ite_eq_right (show u+v ≠ t by omega)] at hx
    have hl := mul_log_bound h.c_pos (by norm_num) log455 ht
    linarith only [hx,hl,saving_nonneg t,log_two_gt_d9]

lemma Pair.bound (h : Pair t u v) :
    max t (max u v) < 2^65 := by
  rcases h.eqn with e|e|e
  · rw [show max t (max u v)=t by omega]
    exact (h.sum_bound e.symm).trans (by decide)
  · rw [show max t (max u v)=u by omega]
    exact h.swap.diff_bound e.symm
  · rw [show max t (max u v)=v by omega]
    exact h.diff_bound e.symm

end OrderTriple.Witness
end

/-

Sharper bounds in the absence of dyadic primes of order three.
Adapted from OpenAI's SmallPrimes, FourthRoots and Covers.
-/

noncomputable section
namespace OrderTriple.Witness
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Shape OAI.NumberTheory.Beal.Cyclic.DegreeTwelve

section
variable {p : ℕ} [Fact p.Prime] {i w x y z r : PadicAlgCl p} {m : ℕ}

lemma d_even_four (hm : 4 ≤ m) :
    Offer (fee true) (1+(m:ℝ)/2) (1+(m:ℝ)/2-2) .D 2 (m*rateD true + 0.3065) := by
  have hx : 0 ≤ ((m:ℝ)-4)/2 := by
    have : (4:ℝ) ≤ m := by exact_mod_cast hm
    linarith
  rw [show 1+(m:ℝ)/2-2=1+((m:ℝ)-4)/2 by ring,
    show 1+(m:ℝ)/2=3+((m:ℝ)-4)/2 by ring]
  have hh := atTwo_inc (fee true) (7/8) 3 1 (u := 0.50) (by norm_num) (by norm_num) hx
  refine .two (by positivity) (by linarith) (le_trans ?_ hh)
  have hf : rateD true = 0.12199 := rfl
  have ht := two_D4_short
  rw [hf] at ht ⊢
  linarith only [ht,hx,mul_le_mul_of_nonneg_left rowD1short.le hx]

lemma d_near_two (hp : p = 2) (hw : hex.Root w) (hm : 4 ≤ m)
    (hr : JExact (r^2) m ((m:ℝ)-1))
    (hz : z^3 - ε true = ε true * (2*r/(1-r))) :
    Net .D w z (m*rateD true + 0.3065) := by
  have h₀ : (4:ℝ) ≤ m := by exact_mod_cast hm
  have hpos : 0 < (m:ℝ)/2 := by linarith
  have ht := hr.of_pow (show VExact p ((2:ℕ):PadicAlgCl p) 1 by
    simpa [hp] using (VExact.two (p:=p)))
  rw [Nat.cast_ofNat,show (m:ℝ)/2-1-1 = m/2-2 by ring] at ht
  have hv : VExact p (2:PadicAlgCl p) 1 := by simpa [hp] using (VExact.two (p:=p))
  apply net_active_two (by omega) hw (cube_diff (by norm_num) hpos ht hv hz) (by linarith)
  rw [hp]
  exact d_even_four hm

lemma local_d_two (hp : p = 2) (hw : hex.Root w) (hm : 4 ≤ m)
    (hx : JExact (x^2) 0 0) (hy : JExact (y^2) m ((m:ℝ)-1)) :
    Local .D w (ε true*(x+y)) (x-y) (m*rateD true + 0.3065) := by
  have hv : VExact p x 0 := by simpa using hx.val.of_pow (by decide)
  have ht := hy.val.of_pow (by decide)
  have he : 0 < (m:ℝ)/((2:ℕ):ℝ) := by
    have : 0 < m := by omega
    positivity
  have ha : VExact p (ε true*(x+y)) 0 := by
    simpa using (exact_eps p true).val.mul (hv.add_of_lt ht.bound he)
  have hb := hv.sub_of_lt ht.bound he
  have h : JExact ((y/x)^2) m ((m:ℝ)-1) := by
    rw [div_pow]
    simpa only [sub_zero] using hy.div_loss (hx.mono (show (0:ℝ)-1 ≤ 0 by norm_num))
  apply local_zeros ha hb
  intro z hz
  apply d_near_two hp hw hm h
  rw [hz,show 1-y/x=(x-y)/x by field_simp [hv.ne]]
  field_simp [hv.ne,hb.ne]
  ring

lemma net_x_two (hp : p = 2) (hw : hex.Root w) (hi : i^2 = -1) (hm : 4 ≤ m)
    (hr : JExact (r^4) m ((m:ℝ)-1))
    (hz : z^3 = i*(1+r)/(1-r)) : Net .X w z (-1/6) := by
  have h₄ : (4:ℝ) ≤ m := by exact_mod_cast hm
  have ht := hr.of_pow four_val
  rw [Nat.cast_ofNat,ite_eq_left hp] at ht
  have hpos : 0 < (m:ℝ)/4 := by linarith
  have he : JExact i 0 (0-1) := (root_square (by rw [hi]; exact JExact.one.neg)
    (x:=i)).mono (by linarith)
  have hv : VExact p (2:PadicAlgCl p) 1 := by simpa [hp] using (VExact.two (p:=p))
  have hh := unit_quotient hpos (by norm_num) ht hv he (by norm_num) (by linarith) hz
  apply net_off (d := -1) hw hh (fun h => by omega)
  · norm_num [vd,wild,n,hp]
  · norm_num [vd,wild,n,hp]
  intro s
  rw [hp,show (-1:ℝ)/6 = 1/6-1/3 by norm_num]
  exact Offer.off_X2 s

lemma local_x_two (hp : p = 2) (hw : hex.Root w) (hi : i^2 = -1) (hm : 4 ≤ m)
    (hx : JExact (x^4) 0 0) (hy : JExact (y^4) m ((m:ℝ)-1)) :
    Local .X w (i*(x+y)) (x-y) (-1/6) := by
  have hv : VExact p x 0 := by simpa using hx.val.of_pow (by decide)
  have ht := hy.val.of_pow (by decide)
  have he : 0 < (m:ℝ)/((4:ℕ):ℝ) := by
    have : 0 < m := by omega
    positivity
  have ha : VExact p (i*(x+y)) 0 := by
    simpa using (i_val hi).mul (hv.add_of_lt ht.bound he)
  have hb := hv.sub_of_lt ht.bound he
  have h : JExact ((y/x)^4) m ((m:ℝ)-1) := by
    rw [div_pow]
    simpa only [sub_zero] using hy.div_loss (hx.mono (show (0:ℝ)-1 ≤ 0 by norm_num))
  apply local_zeros ha hb
  intro z hz
  apply net_x_two hp hw hi hm h
  rw [hz]
  field_simp [hv.ne]

end

variable {p : Nat.Primes} {t u v : ℕ} {X Y : ℤ}

structure Strong (t u v : ℕ) : Prop extends Pair t u v where
  su : 2 ∣ u → 4 ≤ u.factorization 2
  sv : 2 ∣ v → 4 ≤ v.factorization 2

lemma Strong.swap (h : Strong t u v) : Strong t v u := ⟨h.toPair.swap,h.sv,h.su⟩

def newD (t u v : ℕ) (p : Nat.Primes) :=
  dTarget t u v p + (if p.val = 2 then (if 2 ∣ u then 0.0682 else 0) else 0)

def newX (t u v : ℕ) (p : Nat.Primes) :=
  xTarget t u v p + (if p.val = 2 then (if 2 ∣ t then 0 else 1/8) else 0)

lemma Strong.localD (a : Strong t u v) (h : Signed t u v X Y)
    (p : Nat.Primes) {w x y : PadicAlgCl p.val}
    (hw : hex.Root w) (hx : x^2 = X) (hy : y^2 = Y) :
    Local .D w (x+y) (x-y) (newD t u v p) := by
  have ho := d_local h a.ft a.fu a.fv p hw hx hy
  by_cases hp : p.val = 2
  · by_cases hu : 2 ∣ u
    · have hv := cop_not a.bc (hp.symm ▸ hu : p.val ∣ u)
      have ht := cop_not a.ab.symm hu
      have hm : 4 ≤ u.factorization p.val := by rw [hp]; exact a.su hu
      have hd : newD t u v p = u.factorization p.val*rateD true + 0.3065 := by
        rw [newD,dTarget,dTerm_zero _ hv]
        norm_num [dTerm,hp,cost,dEven,twoSave,hu,ht]
        ring
      rw [hd]
      simpa [ε] using local_d_two hp hw hm (x:=x) (y:=y)
        (hx.symm ▸ h.at_left hv) (hy.symm ▸ h.jet_right)
    simpa [newD,hp,hu] using ho
  simpa [newD,hp] using ho

lemma Strong.localX (a : Strong t u v) (h : Signed t u v X Y)
    (p : Nat.Primes) {w i x y : PadicAlgCl p.val}
    (hw : hex.Root w) (hi : i^2 = -1) (hx : x^4 = X) (hy : y^4 = Y) :
    paidOrbit w i x y (newX t u v p) := by
  have ho : paidOrbit w i x y (xTarget t u v p) := x_local h a.ft a.fu a.fv p hw hi hx hy
  by_cases hp : p.val = 2
  · by_cases ht : 2 ∣ t
    · simpa [newX,hp,ht] using ho
    have he : newX t u v p = -1/6 := by
      rw [newX,xTarget]
      norm_num [hp,ht,xEven,cost,vanishes ht]
    rw [he]
    apply paid_uniform hi
    intro r hr
    rw [hy] at hr
    by_cases hu : 2 ∣ u
    · have hv := cop_not a.bc (hp.symm ▸ hu : p.val ∣ u)
      have hm : 4 ≤ u.factorization p.val := by rw [hp]; exact a.su hu
      exact local_x_two hp hw hi hm (hx.symm ▸ h.at_left hv) (hr.symm ▸ h.jet_right)
    have hv := h.even ht hu
    have hm : 4 ≤ v.factorization p.val := by rw [hp]; exact a.sv hv
    have hnu : ¬p.val ∣ u := by rwa [hp]
    apply local_swap
    simpa [add_comm r x] using local_x_two hp hw (by rw [neg_sq,hi] : (-i)^2 = -1)
      hm (x:=r) (y:=x) (hr.symm ▸ h.at_right hnu) (hx.symm ▸ h.jet_left)
  simpa [newX,hp] using ho

end OrderTriple.Witness
end

/-

Dyadic improvements and the 57-bit cutoff.
Adapted from OrderTriple.Covers and Section 7 of the OpenAI paper.
-/

noncomputable section
namespace OrderTriple.Witness
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.DegreeTwelve

variable {t u v : ℕ}

lemma sum_newD (t u v : ℕ) : HasPrimeSum (newD t u v)
    (rateD true*log u - lossD true*mass u + (rateD false*log v - lossD false*mass v)
      + dEven t u * log 2 - 7/78*log 3 + (if 2 ∣ u then 0.0682 else 0)*log 2) := by
  apply ((sum_d t u v).add (HasPrimeSum.two.const_mul _)).congr
  intro p
  simp [newD,mul_ite]

lemma sum_newX (t u v : ℕ) : HasPrimeSum (newX t u v)
    (0.10729*log t - 0.00720*mass t - (mass u + mass v)/24 -
      xEven t*log 2 - 5/36*log 3 + (if 2 ∣ t then 0 else 1/8)*log 2) := by
  apply ((sum_x t u v).add (HasPrimeSum.two.const_mul _)).congr
  intro p
  simp [newX,mul_ite]

lemma half_price : ArchPrice 0.793701 1.869405 0.313 := by
  refine ⟨by norm_num,by norm_num,by norm_num,?_⟩
  have h := (enclose 1869405 1000000 625620187 625620209 (by decide) (by decide +kernel)).2
  norm_num at h
  linarith only [h]

lemma Strong.masterX (h : Strong t u v) (huv : u ≤ v) :
    primeSum (newX t u v) ≤ logHt t u v / 12 +
      (if u+v=t then 0.368 else 0.3652) + log 3 / 4 + phiX := by
  have hg : Comparison .X := Completion.Suffices.comparison (Realization.suffices_bound .X)
  obtain ⟨X,Y,hs⟩ := signed h.toPrimitiveSum
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (X:Qbar) (show 0 < 4 by decide)
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (Y:Qbar) (show 0 < 4 by decide)
  obtain ⟨i,hi⟩ := Shape.square.exists_root Qbar
  obtain ⟨w,hw⟩ := Shape.hex.exists_root Qbar
  have hy' (j) : rot i y j ^ 4 = Y := (rot_pow i y hi j).trans hy
  have hn (j) := hs.branch_ne (by decide) hx (hy' j)
  have ha (j) : i*(x+rot i y j) ≠ 0 := mul_ne_zero hi.ne_zero (hn j).1
  refine hg w (fun j => i*(x+rot i y j)) (fun j => x-rot i y j) _ _ hw
    (fun j => ⟨ha j,(hn j).2⟩) ?_ (sum_newX t u v).fin ?_ ?_
  · intro j z hz
    have hnz : z^3 ≠ 0 := hz.symm ▸ div_ne_zero (ha j) (hn j).2
    exact Quadratic.fourth_mark hw hs.ne hx (hy' j) (square_root hi)
      ((eq_div_iff (hn j).2).mp hz) hnz
  · intro σ
    simp only [map_mul,map_add,map_sub,rot_map,Fintype.card_fin,Nat.cast_ofNat]
    rw [branch_sum _ _ (square_root (hi.map σ))]
    exact mul_le_mul_of_nonneg_left (hs.archX huv (square_root (hi.map σ))
      (by rw [← map_pow,hx,map_intCast]) (by rw [← map_pow,hy,map_intCast])) (by norm_num)
  · intro p σ
    simp only [map_mul,map_add,map_sub,rot_map,Fintype.card_fin,Nat.cast_ofNat]
    exact h.localX hs p (hw.map σ) (square_root (hi.map σ))
      (by rw [← map_pow,hx,map_intCast]) (by rw [← map_pow,hy,map_intCast])

lemma Strong.x (h : Strong t u v) (huv : u ≤ v) :
    0.10009 * log t < logHt t u v / 12 + (if u+v=t then 0.592 else 0.5892) := by
  have hm := h.masterX huv
  rw [(sum_newX t u v).eq,h.mu,h.mv,xEven] at hm
  split_ifs at hm ⊢ <;> linarith only [hm,log_mass_bound h.a_pos,phiX_lt,log_two_lt_d9,log_three_lt_d9]

lemma Strong.d (h : Strong t u v) (e : t+u=v) (ht : 2*t ≤ v) :
    0.12199*log v + 0.05112*log u < log v / 6 + 0.313 - 0.0948 := by
  have m : max t (max v u) = v := by omega
  have e' : (2:ℝ)*t ≤ v := by exact_mod_cast ht
  have hp : (t:ℝ) ≤ (0.793701:ℝ)^3 * (max t (max v u) : ℕ) := by
    rw [m]
    linarith only [e',Nat.cast_nonneg (α:=ℝ) v]
  have d := arch_dihedral half_price h.swap.toPrimitiveSum (by omega)
    hp (sum_newD t v u).fin h.swap.localD
  rw [(sum_newD t v u).eq,h.mu,h.mv,logHt,m] at d
  simp only [rateD,dEven,twoSave,Bool.false_eq_true,↓reduceIte,mul_zero,sub_zero] at d
  split_ifs at d <;> linarith only [d,phiD_lt,log_two_gt_d9,log_three_lt_d9]

lemma Strong.sum_ordered (h : Strong t u v) (e : u+v=t) (huv : u ≤ v) : t < 2^51 := by
  have hx := h.x huv
  rw [logHt,show max t (max u v)=t by omega,ite_eq_left e] at hx
  apply power_cutoff h.a_pos
  push_cast
  linarith only [hx,log_two_gt_d9]

lemma Strong.sum_bound (h : Strong t u v) (e : u+v=t) : t < 2^51 := by
  rcases le_total u v with g|g
  · exact h.sum_ordered e g
  · exact h.swap.sum_ordered (by omega) g

lemma halfLog {n m : ℕ} (hm : 0 < m) (h : m ≤ 2*n) : -log 2 + log m ≤ log n := by
  have he : (m:ℝ) ≤ 2*n := by exact_mod_cast h
  apply mul_log_bound (a:=2⁻¹) hm (by norm_num) (log_inv 2).ge
  linarith only [he]

lemma Strong.diff_bound (h : Strong t u v) (e : t+u=v) : v < 2^57 := by
  apply power_cutoff h.c_pos
  push_cast
  rcases le_total (2*t) v with ht|ht
  · have d := h.d e ht
    have hu := halfLog (n:=u) h.c_pos (by omega)
    linarith only [d,hu,log_two_gt_d9]
  · have hx := h.x (by omega)
    have hs := h.b_pos
    rw [logHt,show max t (max u v) = v by omega, ite_eq_right (show u+v ≠ t by omega)] at hx
    have hl := halfLog h.c_pos ht
    linarith only [hx,hl,log_two_gt_d9]

theorem Strong.bound (h : Strong t u v) : max t (max u v) < 2^57 := by
  rcases h.eqn with e|e|e
  · rw [show max t (max u v)=t by omega]
    exact (h.sum_bound e.symm).trans (by decide)
  · rw [show max t (max u v)=u by omega]
    exact h.swap.diff_bound e.symm
  · rw [show max t (max u v)=v by omega]
    exact h.diff_bound e.symm

end OrderTriple.Witness
end

/-

Decomposition of full numbers, with the exceptional primes kept separate.
-/

noncomputable section
namespace OrderTriple.Witness
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

variable {p n m : ℕ}

def part (n : ℕ) (f : ℕ → ℕ → ℕ) :=
  ∏ p ∈ n.primeFactors, p ^ f p (n.factorization p)

lemma part_pos (n : ℕ) (f : ℕ → ℕ → ℕ) : 0 < part n f :=
  Finset.prod_pos fun _ h => pow_pos (Nat.prime_of_mem_primeFactors h).pos _

lemma part_val (n p : ℕ) (f : ℕ → ℕ → ℕ) (hf : f p 0 = 0) :
    (part n f).factorization p = f p (n.factorization p) := by
  unfold part
  rw [Nat.factorization_prod_apply (fun _ h =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors h).ne_zero)]
  calc
    _ = ∑ q ∈ n.primeFactors, if q = p then f p (n.factorization p) else 0 := by
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [(Nat.prime_of_mem_primeFactors hq).factorization_pow,Finsupp.single_apply]
      split <;> simp_all
    _ = _ := by
      by_cases h : p ∈ n.primeFactors
      · simp [h]
      have hz : n.factorization p = 0 := by
        simpa only [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] using h
      simp [hz,hf]

lemma by_val {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ p, p.Prime → a.factorization p = b.factorization p) : a = b := by
  have he : a.factorization = b.factorization := by
    ext p
    by_cases hp : p.Prime
    · exact h _ hp
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  rw [← Nat.prod_factorization_pow_eq_self ha.ne',
    ← Nat.prod_factorization_pow_eq_self hb.ne',he]

def surplus (n : ℕ) := part n (fun _ e => e-4)

lemma sur_pos (n : ℕ) : 0 < surplus n := part_pos _ _

lemma sur_val (n p : ℕ) : (surplus n).factorization p = n.factorization p - 4 :=
  part_val _ _ _ rfl

/-- The orders at primes two and three. -/
def small (a b : ℕ) := 2^a * 3^b

lemma small_pos (a b : ℕ) : 0 < small a b := by unfold small; positivity

lemma small_val (a b p : ℕ) : (small a b).factorization p =
    (if 2=p then a else 0) + (if 3=p then b else 0) := by
  rw [small,Nat.factorization_mul (by positivity) (by positivity),
    Nat.prime_two.factorization_pow,Nat.prime_three.factorization_pow,Finsupp.add_apply]
  simp [Finsupp.single_apply]

def core (n : ℕ) (f : ℕ → ℕ) := part n (fun p e => if 5 ≤ p then f e else 0)

lemma core_pos (n : ℕ) (f : ℕ → ℕ) : 0 < core n f := part_pos _ _

lemma core_val (n p : ℕ) (f : ℕ → ℕ) (hf : f 0 = 0) :
    (core n f).factorization p = if 5 ≤ p then f (n.factorization p) else 0 :=
  part_val _ _ _ (by simp [hf])

lemma core_coprime (n : ℕ) (f : ℕ → ℕ) (hf : f 0 = 0) :
    (core n f).Coprime 6 := by
  have hv (p : ℕ) (hp : p.Prime) (hl : p < 5) : ¬p ∣ core n f := by
    intro hd
    have hs := hp.factorization_pos_of_dvd (core_pos n f).ne' hd
    rw [core_val _ _ _ hf,ite_eq_right (not_le.mpr hl)] at hs
    exact lt_irrefl _ hs
  rw [show 6 = 2*3 by decide,Nat.coprime_mul_iff_right]
  exact ⟨(Nat.prime_two.coprime_iff_not_dvd.mpr (hv _ Nat.prime_two (by decide))).symm,
    (Nat.prime_three.coprime_iff_not_dvd.mpr (hv _ Nat.prime_three (by decide))).symm⟩

def body (k m : ℕ) := (m-k) / k
def tailAt (k i m : ℕ) := if k ≤ m ∧ m % k = i then 1 else 0

def whole (k m : ℕ) := if m % k = 0 then m/k else body k m

lemma full3_piece (e : ℕ) (h : e = 0 ∨ 3 ≤ e) :
    3*whole 3 e + 4*tailAt 3 1 e + 5*tailAt 3 2 e = e := by
  unfold whole tailAt body
  split_ifs <;> omega

lemma full4_piece (e : ℕ) (h : e = 0 ∨ 4 ≤ e) :
    4*whole 4 e + 5*tailAt 4 1 e + 6*tailAt 4 2 e + 7*tailAt 4 3 e = e := by
  unfold whole tailAt body
  split_ifs <;> omega

lemma full4_price (e : ℕ) :
    tailAt 4 1 e + 2*tailAt 4 2 e + 3*tailAt 4 3 e ≤ e-4 := by
  unfold tailAt
  split_ifs <;> omega

lemma full3_price (e : ℕ) :
    4*tailAt 3 1 e + 5*tailAt 3 2 e + 3*(if e=3 then 1 else 0) ≤ e := by
  unfold tailAt
  split_ifs <;> omega

lemma orders {k n p : ℕ} (f : Full k n) (hp : p.Prime) :
    n.factorization p = 0 ∨ k ≤ n.factorization p := by
  by_cases h : p ∣ n
  · exact Or.inr (f _ hp h)
  exact Or.inl (Nat.factorization_eq_zero_of_not_dvd h)

lemma unmarked (f : Full 3 n) (hm : mass n = 0) (hp : p.Prime) (hl : 5 ≤ p) :
    n.factorization p = 0 ∨ 4 ≤ n.factorization p := by
  have ne : n.factorization p ≠ 3 := by
    intro h
    have hmem : p ∈ n.primeFactors := by
      rw [← Nat.support_factorization,Finsupp.mem_support_iff,h]
      decide
    have hsel : p ∈ selected n := Finset.mem_filter.mpr ⟨hmem,hl,h⟩
    have hle : p ≤ base n := Nat.le_of_dvd (base_pos n)
      (Finset.dvd_prod_of_mem (fun q => q) hsel)
    have hpos := log_pos (show (1:ℝ) < base n by exact_mod_cast (show 1 < base n by omega))
    rw [mass] at hm
    linarith
  rcases orders f hp with h|h <;> omega

end OrderTriple.Witness
end

/-

Canonical base lists and their valuation costs.
-/

noncomputable section
namespace OrderTriple.Witness
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

variable {n p : ℕ}

lemma base_val (n p : ℕ) :
    (base n).factorization p = if 5 ≤ p ∧ n.factorization p = 3 then 1 else 0 := by
  rw [base_factorization]
  by_cases h : 5 ≤ p ∧ n.factorization p = 3
  · have he : p ∈ n.primeFactors := by
      rw [← Nat.support_factorization,Finsupp.mem_support_iff,h.2]
      decide
    simp [selected,he,h]
  simp [selected,h]

lemma val_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (p : ℕ) :
    (m*n).factorization p = m.factorization p + n.factorization p := by
  rw [Nat.factorization_mul hm.ne' hn.ne',Finsupp.add_apply]

lemma val_pow {m k : ℕ} (p : ℕ) :
    (m^k).factorization p = k*m.factorization p := by
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]

structure Form3 (n a b x y z : ℕ) : Prop where
  va : n.factorization 2 = a
  vb : n.factorization 3 = b
  ca : a = 0 ∨ 3 ≤ a
  cb : b = 0 ∨ 3 ≤ b
  coy : core n (tailAt 3 1) = y
  coz : core n (tailAt 3 2) = z
  xpos : 0 < x
  xcop : x.Coprime 6
  ypos : 0 < y
  ycop : y.Coprime 6
  zpos : 0 < z
  zcop : z.Coprime 6
  sq : Squarefree (y*z)
  prod : n = small a b * x^3 * y^4 * z^5
  price : small a b * y^4 * z^5 * (base n)^3 ∣ n

theorem form3 (hn : 0 < n) (f : Full 3 n) :
    ∃ x y z, Form3 n (n.factorization 2) (n.factorization 3) x y z := by
  let x := core n (whole 3)
  have hx : 0 < x := core_pos _ _
  have vx (r : ℕ) : x.factorization r = if 5 ≤ r then whole 3 (n.factorization r) else 0 :=
    core_val n r (whole 3) (by decide)
  let y := core n (tailAt 3 1)
  have hy : 0 < y := core_pos _ _
  have vy (r : ℕ) : y.factorization r = if 5 ≤ r then tailAt 3 1 (n.factorization r) else 0 :=
    core_val n r (tailAt 3 1) (by decide)
  let z := core n (tailAt 3 2)
  have hz : 0 < z := core_pos _ _
  have vz (r : ℕ) : z.factorization r = if 5 ≤ r then tailAt 3 2 (n.factorization r) else 0 :=
    core_val n r (tailAt 3 2) (by decide)
  refine ⟨x,y,z,rfl,rfl,orders f Nat.prime_two,orders f Nat.prime_three,
    rfl,rfl,
    hx,core_coprime _ _ (by decide),
    hy,core_coprime _ _ (by decide),
    hz,core_coprime _ _ (by decide),?_,?_,?_⟩
  · apply (Nat.squarefree_iff_factorization_le_one (by positivity)).mpr
    intro p
    simp (disch := positivity) only [val_mul,vy,vz]
    by_cases hl : 5 ≤ p
    · simp only [hl,↓reduceIte]
      unfold tailAt
      split_ifs <;> omega
    · simp [hl]
  · symm
    apply by_val (mul_pos (by have := small_pos (n.factorization 2) (n.factorization 3); positivity)
      (by positivity)) hn
    intro p hp
    have hs := small_pos (n.factorization 2) (n.factorization 3)
    simp (disch := positivity) only [val_mul,val_pow,small_val,vx,vy,vz]
    have : Fact p.Prime := ⟨hp⟩
    rcases prime_cases p with h|h|h
    · simp [h]
    · simp [h]
    · simp only [h,↓reduceIte,ite_eq_right (show 2 ≠ p by omega),
        ite_eq_right (show 3 ≠ p by omega),zero_add]
      exact full3_piece _ (orders f hp)
  · have hs := small_pos (n.factorization 2) (n.factorization 3)
    have hv := base_pos n
    apply (Nat.factorization_le_iff_dvd (by positivity) hn.ne').mp
    intro p
    simp (disch := positivity) only [val_mul,val_pow,small_val,base_val,vy,vz]
    by_cases h : 5 ≤ p
    · simp only [h,↓reduceIte,true_and,ite_eq_right (show 2 ≠ p by omega),
        ite_eq_right (show 3 ≠ p by omega),zero_add]
      exact full3_price _
    · simp only [h,↓reduceIte,false_and,mul_zero,add_zero]
      by_cases hp : p = 2
      · simp [hp]
      by_cases hp' : p = 3
      · simp [hp']
      simp [Ne.symm hp,Ne.symm hp']

structure Form4 (n a b x y z w : ℕ) : Prop where
  va : n.factorization 2 = a
  vb : n.factorization 3 = b
  ca : a = 0 ∨ 3 ≤ a
  cb : b = 0 ∨ 3 ≤ b
  coy : core n (tailAt 4 1) = y
  coz : core n (tailAt 4 2) = z
  cow : core n (tailAt 4 3) = w
  xpos : 0 < x
  xcop : x.Coprime 6
  ypos : 0 < y
  ycop : y.Coprime 6
  zpos : 0 < z
  zcop : z.Coprime 6
  wpos : 0 < w
  wcop : w.Coprime 6
  sq : Squarefree (y*z*w)
  prod : n = small a b * x^4 * y^5 * z^6 * w^7
  price : small (a-4) (b-4) * y * z^2 * w^3 ∣ surplus n

theorem form4 (hn : 0 < n) (f : Full 3 n) (hm : mass n = 0) :
    ∃ x y z w, Form4 n (n.factorization 2) (n.factorization 3) x y z w := by
  let x := core n (whole 4)
  have hx : 0 < x := core_pos _ _
  have vx (r : ℕ) : x.factorization r = if 5 ≤ r then whole 4 (n.factorization r) else 0 :=
    core_val n r (whole 4) (by decide)
  let y := core n (tailAt 4 1)
  have hy : 0 < y := core_pos _ _
  have vy (r : ℕ) : y.factorization r = if 5 ≤ r then tailAt 4 1 (n.factorization r) else 0 :=
    core_val n r (tailAt 4 1) (by decide)
  let z := core n (tailAt 4 2)
  have hz : 0 < z := core_pos _ _
  have vz (r : ℕ) : z.factorization r = if 5 ≤ r then tailAt 4 2 (n.factorization r) else 0 :=
    core_val n r (tailAt 4 2) (by decide)
  let w := core n (tailAt 4 3)
  have hw : 0 < w := core_pos _ _
  have vw (r : ℕ) : w.factorization r = if 5 ≤ r then tailAt 4 3 (n.factorization r) else 0 :=
    core_val n r (tailAt 4 3) (by decide)
  refine ⟨x,y,z,w,rfl,rfl,orders f Nat.prime_two,orders f Nat.prime_three,
    rfl,rfl,rfl,
    hx,core_coprime _ _ (by decide),
    hy,core_coprime _ _ (by decide),
    hz,core_coprime _ _ (by decide),
    hw,core_coprime _ _ (by decide),?_,?_,?_⟩
  · apply (Nat.squarefree_iff_factorization_le_one (by positivity)).mpr
    intro p
    simp (disch := positivity) only [val_mul,vy,vz,vw]
    by_cases hl : 5 ≤ p
    · simp only [hl,↓reduceIte]
      unfold tailAt
      split_ifs <;> omega
    · simp [hl]
  · symm
    apply by_val (mul_pos (by have := small_pos (n.factorization 2) (n.factorization 3); positivity)
      (by positivity)) hn
    intro p hp
    have hs := small_pos (n.factorization 2) (n.factorization 3)
    simp (disch := positivity) only [val_mul,val_pow,small_val,vx,vy,vz,vw]
    have : Fact p.Prime := ⟨hp⟩
    rcases prime_cases p with h|h|h
    · simp [h]
    · simp [h]
    · simp only [h,↓reduceIte,ite_eq_right (show 2 ≠ p by omega),
        ite_eq_right (show 3 ≠ p by omega),zero_add]
      exact full4_piece _ (unmarked f hm hp h)
  · have hs := small_pos (n.factorization 2-4) (n.factorization 3-4)
    apply (Nat.factorization_le_iff_dvd (by positivity) (sur_pos n).ne').mp
    intro p
    simp (disch := positivity) only [val_mul,val_pow,small_val,sur_val,vy,vz,vw]
    by_cases h : 5 ≤ p
    · simp only [h,↓reduceIte,ite_eq_right (show 2 ≠ p by omega),
        ite_eq_right (show 3 ≠ p by omega),zero_add]
      exact full4_price _
    · simp only [h,↓reduceIte,mul_zero,add_zero]
      by_cases hp : p = 2
      · simp [hp]
      by_cases hp' : p = 3
      · simp [hp']
      simp [Ne.symm hp,Ne.symm hp']

end OrderTriple.Witness
end

/-

Refined local gains when a measured order exceeds four.
Adapted from OpenAI's Integrals, SmallPrimes and FourthRoots.
-/

noncomputable section
namespace OrderTriple.Witness
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Shape

def slope (j : Bool) : ℝ := if j then 0.02475 else 0.00265

def bonus (j : Bool) (m : ℕ) := slope j * ((m-4 : ℕ) : ℝ)

def bump (j : Bool) (m : ℕ) : ℝ := if 4 ≤ m ∧ j = true then 0.0682 else 0

lemma bonus_four (j : Bool) {m : ℕ} (hm : 4 ≤ m) :
    bonus j m = slope j * (m-4) := by
  rw [bonus,Nat.cast_sub hm,Nat.cast_ofNat]

variable {m : ℕ}

lemma gain_at_large (j : Bool) (hm : 3 ≤ m) :
    (m:ℝ) * rateD j - (if m = 3 then 3 else 0) * lossD j + bonus j m <
      gainD (fee j) (wD j m) (m/2) (m/2-1) := by
  rcases hm.eq_or_lt with e|h
  · subst m
    simpa [bonus] using order_gainD j (show 3 ≤ 3 by decide)
  rw [bonus_four j (by omega)]
  have hx : 0 ≤ ((m:ℝ)-4)/2 := by
    have : (4:ℝ) ≤ m := by exact_mod_cast (show 4 ≤ m by omega)
    linarith
  simp only [wD, ite_eq_right h.ne', zero_mul, sub_zero]
  have h₁ : 2 + ((m:ℝ)-4)/2 = (m:ℝ)/2 := by ring
  have h₂ : 1 + ((m:ℝ)-4)/2 = (m:ℝ)/2 - 1 := by ring
  cases j
  · have hb := gainD_inc (s := fee false) (w := 0.58) (c := 2) (d := 1) (u := 0.34)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx
    rw [h₁,h₂] at hb
    apply lt_of_lt_of_le _ hb
    change (m:ℝ) * 0.05112 + 0.00265 * (m-4) < _
    linarith only [rowD4long, mul_le_mul_of_nonneg_left rowD1long.le hx,hx]
  · have hb := gainD_inc (s := fee true) (w := 0.77) (c := 2) (d := 1) (u := 0.50)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx
    rw [h₁,h₂] at hb
    apply lt_of_lt_of_le _ hb
    change (m:ℝ) * 0.12199 + 0.02475 * (m-4) < _
    linarith only [rowD4short, mul_le_mul_of_nonneg_left rowD1short.le hx,hx]

lemma gain_two (j : Bool) (hm : 3 ≤ m) :
    Offer (fee j) (1+(m:ℝ)/2) (1+(m:ℝ)/2-2) .D 2
      (m*rateD j + twoSave j + bonus j m + bump j m) := by
  rcases hm.eq_or_lt with h|h
  · subst m
    simpa [bonus,bump] using Offer.measured_D2 j (show 3 ≤ 3 by decide)
  have h₄ : 4 ≤ m := by omega
  rw [bonus_four j h₄]
  have hx : 0 ≤ ((m:ℝ)-4)/2 := by
    have : (4:ℝ) ≤ m := by exact_mod_cast (show 4 ≤ m by omega)
    linarith
  rw [show 1+(m:ℝ)/2-2=1+((m:ℝ)-4)/2 by ring,
    show 1+(m:ℝ)/2=3+((m:ℝ)-4)/2 by ring]
  cases j
  · have hh := atTwo_inc (fee false) (1/2) 3 1 (u := 0.34) (by norm_num) (by norm_num) hx
    refine .two (by positivity) (by linarith) (le_trans ?_ hh)
    norm_num [slope,bump,twoSave]
    have hf : rateD false = 0.05112 := rfl
    have ht := two_D4_long
    rw [hf] at ht ⊢
    linarith only [ht,hx,mul_le_mul_of_nonneg_left rowD1long.le hx]
  · have hh := atTwo_inc (fee true) (7/8) 3 1 (u := 0.50) (by norm_num) (by norm_num) hx
    refine .two (by positivity) (by linarith) (le_trans ?_ hh)
    norm_num [slope,bump,twoSave,h₄]
    have hf : rateD true = 0.12199 := rfl
    have ht := two_D4_short
    rw [hf] at ht ⊢
    linarith only [ht,hx,mul_le_mul_of_nonneg_left rowD1short.le hx]

lemma gain_three (j : Bool) (hm : 3 ≤ m) :
    Offer (fee j) (contact3 j (m/2)) (der3 j (m/2)) .D 3
      (m*rateD j - 7/78 + bonus j m - extra j) := by
  rcases hm.eq_or_lt with h|h
  · subst m
    simpa [bonus] using Offer.measured_D3 j (show 3 ≤ 3 by decide)
  rw [bonus_four j (by omega)]
  have h₀ : (4:ℝ) ≤ m := by exact_mod_cast (show 4 ≤ m by omega)
  have hx : 0 ≤ ((m:ℝ)-4)/2 := by linarith
  have hc := contact3_nonneg j (show (3:ℝ)/2 ≤ 2 by norm_num)
  rw [der3_eq j (by linarith),
      show contact3 j ((m:ℝ)/2) - 1 = contact3 j 2-1+((m:ℝ)-4)/2 by unfold contact3; ring,
      show contact3 j ((m:ℝ)/2) = contact3 j 2+((m:ℝ)-4)/2 by unfold contact3; ring]
  have ht := three_D4 j
  cases j
  · have hh := atThree_inc (fee false) 0 (contact3 false 2) (contact3 false 2 - 1)
      (u := 0.34) (by norm_num) (by norm_num) hx
    refine .three (by positivity) (by linarith) (le_trans ?_ hh)
    simp only [slope,Bool.false_eq_true,↓reduceIte]
    rw [show rateD false = 0.05112 by rfl] at ht ⊢
    linarith only [ht,hx,mul_le_mul_of_nonneg_left rowD1long.le hx]
  · have hh := atThree_inc (fee true) 0 (contact3 true 2) (contact3 true 2 - 1)
      (u := 0.50) (by norm_num) (by norm_num) hx
    refine .three (by positivity) (by linarith) (le_trans ?_ hh)
    simp only [slope,↓reduceIte]
    rw [show rateD true = 0.12199 by rfl] at ht ⊢
    linarith only [ht,hx,mul_le_mul_of_nonneg_left rowD1short.le hx]

variable {p : ℕ} [Fact p.Prime] {w x y z r : PadicAlgCl p} {j : Bool}

def payment (j : Bool) (p m : ℕ) :=
  paidD j p m + bonus j m + (if p = 2 then bump j m else 0)

lemma weighted_near (hw : hex.Root w) (hm : 3 ≤ m)
    (hr : JExact (r^2) m ((m:ℝ)-1)) (hq : ∃ v : ℚ, r^2 = v)
    (hz : z^3 - ε j = ε j * (2*r/(1-r))) :
    Net .D w z (payment j p m) := by
  unfold payment
  have h₀ : (3:ℝ) ≤ m := by exact_mod_cast hm
  have hpos : 0 < (m:ℝ)/2 := by linarith
  have ht := hr.of_pow (show VExact p ((2:ℕ):PadicAlgCl p)
    (if p = 2 then 1 else 0) by simpa using (VExact.two (p:=p)))
  rw [Nat.cast_ofNat] at ht
  by_cases hp : p = 2
  · rw [ite_eq_left hp,show (m:ℝ)/2-1-1 = m/2-2 by ring] at ht
    have hv : VExact p (2:PadicAlgCl p) 1 := by simpa [hp] using (VExact.two (p:=p))
    apply net_active_two (by omega) hw (cube_diff (by norm_num) hpos ht hv hz) (by linarith)
    simp only [paidD,ite_eq_left hp]
    rw [hp]
    exact gain_two j hm
  rw [ite_eq_right hp,sub_zero] at ht
  have h := cube_diff (by norm_num) hpos ht (two_unit hp) hz
  rw [zero_add] at h
  simp only [paidD,ite_eq_right hp,add_zero]
  by_cases he : p = 3
  · rw [ite_eq_left he]
    by_cases h₁ : j = true ∧ m = 3
    · rcases h₁ with ⟨rfl,rfl⟩
      rw [Nat.cast_ofNat] at ht ⊢
      have heq : z^3-1 = 2*r/(1-r) := by simpa [ε] using hz
      refine (net_three_boundary he hw ht hq heq).mono ?_
      norm_num [rateD,bonus]
    have h₂ : j = true → 2 ≤ (m:ℝ)/2 := by
      intro hj
      have : (4:ℝ) ≤ m := by exact_mod_cast (show 4 ≤ m by grind)
      linarith
    apply (active3 he hw (by linarith) h₂ h (gain_three j hm)).mono
    linarith
  rw [ite_eq_right he]
  exact active_large he hw hpos h (.isoD (weightD_le j hm).1 (gain_at_large j hm).le)

lemma local_weighted_near (hw : hex.Root w) (hm : 3 ≤ m)
    (hx : JExact (x^2) 0 0) (hy : JExact (y^2) m ((m:ℝ)-1))
    (hq : ∃ v : ℚ, (y/x)^2 = v) (j : Bool) :
    Local .D w (ε j*(x+y)) (x-y) (payment j p m) := by
  have hv : VExact p x 0 := by simpa using hx.val.of_pow (by decide)
  have ht := hy.val.of_pow (by decide)
  have he : 0 < (m:ℝ)/((2:ℕ):ℝ) := by
    have : 0 < m := by omega
    positivity
  have ha : VExact p (ε j*(x+y)) 0 := by
    simpa using (exact_eps p j).val.mul (hv.add_of_lt ht.bound he)
  have hb := hv.sub_of_lt ht.bound he
  have h : JExact ((y/x)^2) m ((m:ℝ)-1) := by
    rw [div_pow]
    simpa only [sub_zero] using hy.div_loss (hx.mono (show (0:ℝ)-1 ≤ 0 by norm_num))
  apply local_zeros ha hb
  intro z hz
  apply weighted_near hw hm h hq
  rw [hz,show 1-y/x=(x-y)/x by field_simp [hv.ne]]
  field_simp [hv.ne,hb.ne]
  ring

end OrderTriple.Witness
end

/-

Isolated tests at the small orders used by our coefficient lists.
The integrals are the cuts in OpenAI's Integrals.
-/

noncomputable section
namespace OrderTriple.Witness
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

theorem rowD5short :
    0.654623 < gainD (fee true) (21/20) (5/2) (3/2) := by
  have h0 := (enclose 10 7 356674940 356674947 (by decide) (by decide +kernel)).1
  norm_num at h0
  have h1 := (enclose 50 21 867500564 867500571 (by decide) (by decide +kernel)).1
  norm_num at h1
  rw [gainD_cuts,cut_eval (z := 10/7),cut_eval (z := 50/21)] <;> norm_num
  linarith only [fee_short,log_two_lt_d9,log_two_gt_d9,log_five_lt_d9,log_five_gt_d9,h0,h1]

theorem rowD5long :
    0.266478 < gainD (fee false) (399/500) (5/2) (3/2) := by
  have h0 := (enclose 250 133 631111786 631111793 (by decide) (by decide +kernel)).1
  norm_num at h0
  have h1 := (enclose 1250 399 1141937410 1141937417 (by decide) (by decide +kernel)).1
  norm_num at h1
  rw [gainD_cuts,cut_eval (z := 250/133),cut_eval (z := 1250/399)] <;> norm_num
  linarith only [fee_long,log_two_lt_d9,log_two_gt_d9,log_five_lt_d9,log_five_gt_d9,h0,h1]

theorem rowD6short :
    0.813531 < gainD (fee true) (1329/1000) (3) (2) := by
  have h0 := (enclose 2000 1329 408720397 408720404 (by decide) (by decide +kernel)).1
  norm_num at h0
  have h1 := (enclose 1000 443 814185505 814185512 (by decide) (by decide +kernel)).1
  norm_num at h1
  rw [gainD_cuts,cut_eval (z := 2000/1329),cut_eval (z := 1000/443)] <;> norm_num
  linarith only [fee_short,log_two_lt_d9,log_two_gt_d9,log_five_lt_d9,log_five_gt_d9,h0,h1]

theorem rowD6long :
    0.322563 < gainD (fee false) (101/100) (3) (2) := by
  have h0 := (enclose 200 101 683196846 683196853 (by decide) (by decide +kernel)).1
  norm_num at h0
  have h1 := (enclose 300 101 1088661954 1088661961 (by decide) (by decide +kernel)).1
  norm_num at h1
  rw [gainD_cuts,cut_eval (z := 200/101),cut_eval (z := 300/101)] <;> norm_num
  linarith only [fee_long,log_two_lt_d9,log_two_gt_d9,log_five_lt_d9,log_five_gt_d9,h0,h1]

theorem rowD7short :
    0.968727 < gainD (fee true) (321/200) (7/2) (5/2) := by
  have h0 := (enclose 500 321 443166972 443166979 (by decide) (by decide +kernel)).1
  norm_num at h0
  have h1 := (enclose 700 321 779639208 779639215 (by decide) (by decide +kernel)).1
  norm_num at h1
  rw [gainD_cuts,cut_eval (z := 500/321),cut_eval (z := 700/321)] <;> norm_num
  linarith only [fee_short,log_two_lt_d9,log_two_gt_d9,log_five_lt_d9,log_five_gt_d9,h0,h1]

theorem rowD7long :
    0.376407 < gainD (fee false) (119/100) (7/2) (5/2) := by
  have h1 := (enclose 50 17 1078809658 1078809665 (by decide) (by decide +kernel)).1
  norm_num at h1
  rw [gainD_cuts,cut_eval (z := 2),cut_eval (z := 50/17)] <;> norm_num
  linarith only [fee_long,log_two_lt_d9,log_two_gt_d9,log_five_lt_d9,log_five_gt_d9,h1]

theorem rowX5short :
    1.483959 < gainX (fee true) (2363/1000) (5) (4) := by
  have h0 := (enclose 4000 2363 526362359 526362366 (by decide) (by decide +kernel)).1
  norm_num at h0
  have h1 := (enclose 6000 2363 931827468 931827475 (by decide) (by decide +kernel)).1
  norm_num at h1
  rw [gainX_cuts,cut_eval (z := 4000/2363),cut_eval (z := 6000/2363)] <;> norm_num
  linarith only [fee_short,log_two_lt_d9,log_two_gt_d9,log4,h0,h1]

theorem rowX5long :
    0.727291 < gainX (fee false) (359/200) (5) (4) := by
  have h0 := (enclose 800 359 801289336 801289343 (by decide) (by decide +kernel)).1
  norm_num at h0
  have h1 := (enclose 1200 359 1206754444 1206754451 (by decide) (by decide +kernel)).1
  norm_num at h1
  rw [gainX_cuts,cut_eval (z := 800/359),cut_eval (z := 1200/359)] <;> norm_num
  linarith only [fee_long,log_two_lt_d9,log_two_gt_d9,log4,h0,h1]

end OrderTriple.Witness
end

/-

Additional savings on non-fourth-power coefficients, at three and at two.
-/

noncomputable section
namespace OrderTriple.Witness
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Shape

def g5 (j : Bool) : ℝ := if j then 0.0446 else 0.0108
def g6 (j : Bool) : ℝ := if j then 0.0815 else 0.0158
def g7 (j : Bool) : ℝ := if j then 0.1147 else 0.0185

def largeCost (j : Bool) (m : ℕ) :=
  g5 j * tailAt 4 1 m + g6 j * tailAt 4 2 m + g7 j * tailAt 4 3 m

def extra2 (j : Bool) (m : ℕ) : ℝ :=
  if 4 ≤ m then (if j then 0.0682 else 0.0016) else 0

def extra3 (j : Bool) (m : ℕ) : ℝ :=
  if 3 ≤ m then (if j then (if m=3 then 0.134 else 0.012) else 0.0389) else 0

def premium (j : Bool) (p m : ℕ) :=
  if p = 2 then bonus j m + extra2 j m else
    if p = 3 then bonus j m + extra3 j m else largeCost j m

lemma premium_zero (j : Bool) (p : ℕ) : premium j p 0 = 0 := by
  norm_num [premium,extra2,extra3,bonus,largeCost,tailAt]

variable {m : ℕ}

lemma long_tail_cost (j : Bool) (hm : 8 ≤ m) : largeCost j m ≤ bonus j m := by
  rw [bonus_four j (by omega)]
  rcases lt_or_ge m 11 with h|h
  · interval_cases m <;> cases j <;> norm_num [largeCost,tailAt,slope,g5,g6,g7]
  have ht : (11:ℝ) ≤ m := by exact_mod_cast h
  have h₁ : tailAt 4 1 m + tailAt 4 2 m + tailAt 4 3 m ≤ 1 := by
    unfold tailAt
    split_ifs <;> omega
  have h₂ : (tailAt 4 1 m : ℝ) + tailAt 4 2 m + tailAt 4 3 m ≤ 1 := by exact_mod_cast h₁
  cases j <;> norm_num [largeCost,slope,g5,g6,g7] <;>
    linarith only [h₂,ht,Nat.cast_nonneg (α := ℝ) (tailAt 4 1 m),
      Nat.cast_nonneg (α := ℝ) (tailAt 4 2 m)]

lemma enhanced_large (p : ℕ) (j : Bool) (hm : 3 ≤ m) :
    Offer (fee j) (m/2) (m/2-1) .D p
      (m*rateD j - (if m = 3 then 3 else 0)*lossD j + largeCost j m) := by
  rcases le_or_gt 8 m with h|h
  · exact .isoD (weightD_le j hm).1
      (le_trans (add_le_add_right (long_tail_cost j h) _) (gain_at_large j hm).le)
  rcases le_or_gt m 4 with h'|h'
  · have he : largeCost j m = 0 := by
      interval_cases m <;> norm_num [largeCost,tailAt]
    rw [he,add_zero]
    exact Offer.measured_D p j hm
  interval_cases m <;> cases j
  · refine .isoD (w:=399/500) (by norm_num) ?_
    have hrow := rowD5long
    norm_num [rateD,largeCost,tailAt,g5,g6,g7] at hrow ⊢
    linarith only [hrow]
  · refine .isoD (w:=21/20) (by norm_num) ?_
    have hrow := rowD5short
    norm_num [rateD,largeCost,tailAt,g5,g6,g7] at hrow ⊢
    linarith only [hrow]
  · refine .isoD (w:=101/100) (by norm_num) ?_
    have hrow := rowD6long
    norm_num [rateD,largeCost,tailAt,g5,g6,g7] at hrow ⊢
    linarith only [hrow]
  · refine .isoD (w:=1329/1000) (by norm_num) ?_
    have hrow := rowD6short
    norm_num [rateD,largeCost,tailAt,g5,g6,g7] at hrow ⊢
    linarith only [hrow]
  · refine .isoD (w:=119/100) (by norm_num) ?_
    have hrow := rowD7long
    norm_num [rateD,largeCost,tailAt,g5,g6,g7] at hrow ⊢
    linarith only [hrow]
  · refine .isoD (w:=321/200) (by norm_num) ?_
    have hrow := rowD7short
    norm_num [rateD,largeCost,tailAt,g5,g6,g7] at hrow ⊢
    linarith only [hrow]

lemma start_three (j : Bool) :
    4 * rateD j - 7/78 + extra3 j 4 - extra j ≤
      atThree (fee j) 0 (contact3 j 2) (contact3 j 2-1) := by
  rw [atThree_zero _ _ _ (contact3_nonneg j (by norm_num))]
  cases j <;> norm_num [rateD,extra3,extra,contact3,joint]

lemma start_three_low (j : Bool) :
    3 * rateD j - 7/78 + extra3 j 3 - extra j ≤
      atThree (fee j) 0 (contact3 j (3/2)) (der3 j (3/2)) := by
  rw [atThree_zero _ _ _ (contact3_nonneg j le_rfl)]
  cases j <;> norm_num [der3,rateD,extra3,extra,contact3,joint]

end OrderTriple.Witness
end

/-

Refined local gains when a measured order exceeds four.
Adapted from OpenAI's Integrals, SmallPrimes and FourthRoots.
-/

noncomputable section
namespace OrderTriple.Witness
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Shape

variable {m : ℕ}

lemma fine_two (j : Bool) (hm : 3 ≤ m) :
    Offer (fee j) (1+(m:ℝ)/2) (1+(m:ℝ)/2-2) .D 2
      (m*rateD j + twoSave j + bonus j m + extra2 j m) := by
  rcases hm.eq_or_lt with h|h
  · subst m
    simpa [bonus,extra2] using Offer.measured_D2 j (show 3 ≤ 3 by decide)
  have h₄ : 4 ≤ m := by omega
  rw [bonus_four j h₄]
  have hx : 0 ≤ ((m:ℝ)-4)/2 := by
    have : (4:ℝ) ≤ m := by exact_mod_cast (show 4 ≤ m by omega)
    linarith
  rw [show 1+(m:ℝ)/2-2=1+((m:ℝ)-4)/2 by ring,
    show 1+(m:ℝ)/2=3+((m:ℝ)-4)/2 by ring]
  cases j
  · have hh := atTwo_inc (fee false) (1/2) 3 1 (u := 0.34) (by norm_num) (by norm_num) hx
    refine .two (by positivity) (by linarith) (le_trans ?_ hh)
    norm_num [slope,extra2,twoSave,h₄]
    have hf : rateD false = 0.05112 := rfl
    have ht := two_D4_long
    rw [hf] at ht ⊢
    linarith only [ht,hx,mul_le_mul_of_nonneg_left rowD1long.le hx]
  · have hh := atTwo_inc (fee true) (7/8) 3 1 (u := 0.50) (by norm_num) (by norm_num) hx
    refine .two (by positivity) (by linarith) (le_trans ?_ hh)
    norm_num [slope,extra2,twoSave,h₄]
    have hf : rateD true = 0.12199 := rfl
    have ht := two_D4_short
    rw [hf] at ht ⊢
    linarith only [ht,hx,mul_le_mul_of_nonneg_left rowD1short.le hx]

lemma fine_three (j : Bool) (hm : 3 ≤ m) :
    Offer (fee j) (contact3 j (m/2)) (der3 j (m/2)) .D 3
      (m*rateD j - 7/78 + bonus j m + extra3 j m - extra j) := by
  rcases hm.eq_or_lt with h|h
  · subst m
    rw [Nat.cast_ofNat,show bonus j 3 = 0 by norm_num [bonus],add_zero]
    exact .three (w := 0) le_rfl (by rw [mul_zero]; exact contact3_nonneg j le_rfl)
      (start_three_low j)
  rw [bonus_four j (by omega)]
  have h₀ : (4:ℝ) ≤ m := by exact_mod_cast (show 4 ≤ m by omega)
  have hx : 0 ≤ ((m:ℝ)-4)/2 := by linarith
  have hc := contact3_nonneg j (show (3:ℝ)/2 ≤ 2 by norm_num)
  rw [der3_eq j (by linarith),
      show contact3 j ((m:ℝ)/2) - 1 = contact3 j 2-1+((m:ℝ)-4)/2 by unfold contact3; ring,
      show contact3 j ((m:ℝ)/2) = contact3 j 2+((m:ℝ)-4)/2 by unfold contact3; ring]
  have ht := start_three j
  have hg : extra3 j m = extra3 j 4 := by simp [extra3,hm,h.ne']
  rw [hg]
  cases j
  · have hh := atThree_inc (fee false) 0 (contact3 false 2) (contact3 false 2 - 1)
      (u := 0.34) (by norm_num) (by norm_num) hx
    refine .three (by positivity) (by linarith) (le_trans ?_ hh)
    simp only [slope,Bool.false_eq_true,↓reduceIte]
    rw [show rateD false = 0.05112 by rfl] at ht ⊢
    linarith only [ht,hx,mul_le_mul_of_nonneg_left rowD1long.le hx]
  · have hh := atThree_inc (fee true) 0 (contact3 true 2) (contact3 true 2 - 1)
      (u := 0.50) (by norm_num) (by norm_num) hx
    refine .three (by positivity) (by linarith) (le_trans ?_ hh)
    simp only [slope,↓reduceIte]
    rw [show rateD true = 0.12199 by rfl] at ht ⊢
    linarith only [ht,hx,mul_le_mul_of_nonneg_left rowD1short.le hx]

variable {p : ℕ} [Fact p.Prime] {w x y z r : PadicAlgCl p} {j : Bool}

def precise (j : Bool) (p m : ℕ) := paidD j p m + premium j p m

lemma precise_near (hw : hex.Root w) (hm : 3 ≤ m)
    (hr : JExact (r^2) m ((m:ℝ)-1)) (hq : ∃ v : ℚ, r^2 = v)
    (hz : z^3 - ε j = ε j * (2*r/(1-r))) :
    Net .D w z (precise j p m) := by
  unfold precise premium
  have h₀ : (3:ℝ) ≤ m := by exact_mod_cast hm
  have hpos : 0 < (m:ℝ)/2 := by linarith
  have ht := hr.of_pow (show VExact p ((2:ℕ):PadicAlgCl p)
    (if p = 2 then 1 else 0) by simpa using (VExact.two (p:=p)))
  rw [Nat.cast_ofNat] at ht
  by_cases hp : p = 2
  · rw [ite_eq_left hp,show (m:ℝ)/2-1-1 = m/2-2 by ring] at ht
    have hv : VExact p (2:PadicAlgCl p) 1 := by simpa [hp] using (VExact.two (p:=p))
    apply net_active_two (by omega) hw (cube_diff (by norm_num) hpos ht hv hz) (by linarith)
    simp only [paidD,ite_eq_left hp,← add_assoc]
    rw [hp]
    exact fine_two j hm
  rw [ite_eq_right hp,sub_zero] at ht
  have h := cube_diff (by norm_num) hpos ht (two_unit hp) hz
  rw [zero_add] at h
  simp only [paidD,ite_eq_right hp]
  by_cases he : p = 3
  · simp only [ite_eq_left he,← add_assoc]
    by_cases h₁ : j = true ∧ m = 3
    · rcases h₁ with ⟨rfl,rfl⟩
      rw [Nat.cast_ofNat] at ht ⊢
      have heq : z^3-1 = 2*r/(1-r) := by simpa [ε] using hz
      refine (net_three_boundary he hw ht hq heq).mono ?_
      norm_num [rateD,bonus,extra3]
    have h₂ : j = true → 2 ≤ (m:ℝ)/2 := by
      intro hj
      have : (4:ℝ) ≤ m := by exact_mod_cast (show 4 ≤ m by grind)
      linarith
    apply (active3 he hw (by linarith) h₂ h (fine_three j hm)).mono
    linarith
  simp only [ite_eq_right he]
  exact active_large he hw hpos h (enhanced_large p j hm)

lemma local_precise_near (hw : hex.Root w) (hm : 3 ≤ m)
    (hx : JExact (x^2) 0 0) (hy : JExact (y^2) m ((m:ℝ)-1))
    (hq : ∃ v : ℚ, (y/x)^2 = v) (j : Bool) :
    Local .D w (ε j*(x+y)) (x-y) (precise j p m) := by
  have hv : VExact p x 0 := by simpa using hx.val.of_pow (by decide)
  have ht := hy.val.of_pow (by decide)
  have he : 0 < (m:ℝ)/((2:ℕ):ℝ) := by
    have : 0 < m := by omega
    positivity
  have ha : VExact p (ε j*(x+y)) 0 := by
    simpa using (exact_eps p j).val.mul (hv.add_of_lt ht.bound he)
  have hb := hv.sub_of_lt ht.bound he
  have h : JExact ((y/x)^2) m ((m:ℝ)-1) := by
    rw [div_pow]
    simpa only [sub_zero] using hy.div_loss (hx.mono (show (0:ℝ)-1 ≤ 0 by norm_num))
  apply local_zeros ha hb
  intro z hz
  apply precise_near hw hm h hq
  rw [hz,show 1-y/x=(x-y)/x by field_simp [hv.ne]]
  field_simp [hv.ne,hb.ne]
  ring

end OrderTriple.Witness
end

/-

Payment from the measured coefficient in each of the two orientations.
Adapted from OpenAI's FourthRoots.
-/
noncomputable section
namespace OrderTriple.Witness
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

variable {n t u v : ℕ} {X Y : ℤ}

def fare (j : Bool) (a b y z r : ℕ) :=
  g5 j * log y + g6 j * log z + g7 j * log r +
  (bonus j a + extra2 j a)*log 2 + (bonus j b + extra3 j b)*log 3
def fareOf (j : Bool) (n : ℕ) :=
  fare j (n.factorization 2) (n.factorization 3) (core n (tailAt 4 1))
    (core n (tailAt 4 2)) (core n (tailAt 4 3))

def uplift (j : Bool) (n : ℕ) (p : Nat.Primes) := premium j p.val (n.factorization p.val)

def fineD (t u v : ℕ) (p : Nat.Primes) := dTarget t u v p + uplift true u p + uplift false v p

lemma uplift_zero {p : Nat.Primes} (j : Bool) (h : ¬p.val ∣ u) : uplift j u p = 0 := by
  rw [uplift,vanishes h,premium_zero]

lemma uplift_sum (j : Bool) (n : ℕ) : HasPrimeSum (uplift j n) (fareOf j n) := by
  unfold fareOf fare
  refine ((((((HasPrimeSum.factorization _).const_mul _).add
      ((HasPrimeSum.factorization _).const_mul _)).add
      ((HasPrimeSum.factorization _).const_mul _)).add
      (HasPrimeSum.two.const_mul _)).add (HasPrimeSum.three.const_mul _)).congr ?_
  intro p
  rw [core_val _ _ _ (by decide),core_val _ _ _ (by decide),core_val _ _ _ (by decide)]
  rcases prime_cases p.val with h|h|h
  · norm_num [uplift,premium,h]
  · norm_num [uplift,premium,h]
  simp [uplift,premium,largeCost,h,show p.val ≠ 2 by omega,show p.val ≠ 3 by omega]

lemma sum_fineD (t u v : ℕ) : HasPrimeSum (fineD t u v)
    (rateD true*log u - lossD true*mass u + (rateD false*log v - lossD false*mass v)
      + dEven t u * log 2 - 7/78*log 3 + fareOf true u + fareOf false v) :=
  ((sum_d t u v).add (uplift_sum true u)).add (uplift_sum false v)

lemma Pair.fine_local (a : Pair t u v) (h : Signed t u v X Y) (p : Nat.Primes)
    {w x y : PadicAlgCl p.val} (hw : Shape.hex.Root w) (hx : x^2 = X) (hy : y^2 = Y) :
    Local .D w (x+y) (x-y) (fineD t u v p) := by
  by_cases hu : p.val ∣ u
  · have ht := cop_not h.sum.ab.symm hu
    have hv := cop_not h.sum.bc hu
    rw [fineD,uplift_zero _ hv,add_zero,dTarget,dTerm_zero _ hv,add_zero,paid_eq true u (by
      intro he; rw [he] at ht hu; simp [dEven,ht,hu])]
    simpa [Shape.ε,precise,uplift] using local_precise_near hw (a.fu _ p.property hu)
      (x:=x) (y:=y) (hx.symm ▸ h.at_left hv) (hy.symm ▸ h.jet_right)
      (rational_power (p:=p) hx hy) true
  by_cases hv : p.val ∣ v
  · have ht := cop_not h.sum.ac.symm hv
    rw [fineD,uplift_zero _ hu,add_zero,dTarget,dTerm_zero _ hu,zero_add,paid_eq false v (by
      intro he; rw [he] at ht hu; simp [dEven,ht,hu])]
    apply local_swap
    simpa [Shape.ε,precise,uplift,add_comm y x] using local_precise_near hw (a.fv _ p.property hv)
      (x:=y) (y:=x) (hy.symm ▸ h.at_right hu) (hx.symm ▸ h.jet_left)
      (rational_power (p:=p) hy hx) false
  rw [fineD,uplift_zero _ hu,uplift_zero _ hv,add_zero,add_zero]
  exact d_local h a.ft a.fu a.fv p hw hx hy

lemma Pair.dihedral {b z K : ℝ} (a : Pair t u v)
    (P : ArchPrice b z K) (ht : t ≤ max u v)
    (hp : (t:ℝ) ≤ b^3 * (max t (max u v) : ℕ)) :
    0.12199*log u + 0.05112*log v +
        fareOf true u + fareOf false v + dEven t u * log 2 <
      logHt t u v / 6 + K + 0.11725 := by
  have h := arch_dihedral P a.toPrimitiveSum ht hp (sum_fineD t u v).fin a.fine_local
  rw [(sum_fineD t u v).eq,a.mu,a.mv] at h
  simp only [rateD,Bool.false_eq_true,↓reduceIte] at h
  linarith only [h,phiD_lt,log_three_lt_d9]

lemma fare_nonneg (j : Bool) (n : ℕ) : 0 ≤ fareOf j n := by
  have hl (f : ℕ → ℕ) : 0 ≤ log (core n f) :=
    log_nonneg (by exact_mod_cast core_pos n f)
  have hn' (k : ℕ) : 0 ≤ bonus j k := by
    unfold bonus slope
    split <;> positivity
  have he2 (k : ℕ) : 0 ≤ extra2 j k := by unfold extra2; split_ifs <;> norm_num
  have he3 (k : ℕ) : 0 ≤ extra3 j k := by unfold extra3; split_ifs <;> norm_num
  have h5 : 0 ≤ g5 j := by unfold g5; split <;> norm_num
  have h6 : 0 ≤ g6 j := by unfold g6; split <;> norm_num
  have h7 : 0 ≤ g7 j := by unfold g7; split <;> norm_num
  exact add_nonneg (add_nonneg
    (add_nonneg (add_nonneg (mul_nonneg h5 (hl _)) (mul_nonneg h6 (hl _))) (mul_nonneg h7 (hl _)))
    (mul_nonneg (add_nonneg (hn' _) (he2 _)) (log_nonneg (by norm_num))))
    (mul_nonneg (add_nonneg (hn' _) (he3 _)) (log_nonneg (by norm_num)))

end OrderTriple.Witness
end

/-

Isolated tests at the small orders used by our coefficient lists.
The integrals are the cuts in OpenAI's Integrals.
-/

noncomputable section
namespace OrderTriple.Witness
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

theorem fullRowX5short :
    1.483912 < gainX (fee true) (47/20) (5) (4) := by
  have h0 := (enclose 80 47 531879029 531879036 (by decide) (by decide +kernel)).1
  norm_num at h0
  have h1 := (enclose 120 47 937344138 937344145 (by decide) (by decide +kernel)).1
  norm_num at h1
  rw [gainX_cuts,cut_eval (z := 80/47),cut_eval (z := 120/47)] <;> norm_num
  linarith only [fee_short,log_two_lt_d9,log_two_gt_d9,log4,h0,h1]

theorem fullRowX5long :
    0.727280 < gainX (fee false) (179/100) (5) (4) := by
  have h0 := (enclose 400 179 804078738 804078745 (by decide) (by decide +kernel)).1
  norm_num at h0
  have h1 := (enclose 600 179 1209543846 1209543853 (by decide) (by decide +kernel)).1
  norm_num at h1
  rw [gainX_cuts,cut_eval (z := 400/179),cut_eval (z := 600/179)] <;> norm_num
  linarith only [fee_long,log_two_lt_d9,log_two_gt_d9,log4,h0,h1]

end OrderTriple.Witness
end

/-

The extra payment on the marked term.
Adapted from OpenAI's Integrals, SmallPrimes and FourthRoots.
-/
noncomputable section
namespace OrderTriple.Witness
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

def sideX (m : ℕ) := 0.00897 * ((m-3 : ℕ):ℝ)

def addedX (p m : ℕ) :=
  if p=2 then sideX m else if p=3 then sideX m else 0.0163 * tailAt 3 2 m

variable {m : ℕ}

theorem near_big (hm : 3 ≤ m) :
    (m:ℝ) * 0.10729 - (if m = 3 then 3 else 0) * 0.00720 + 0.0163 * tailAt 3 2 m ≤
      (gainX (fee true) (wX true m) m (m-1) + gainX (fee false) (wX false m) m (m-1))/4 := by
  by_cases h : ¬m % 3 = 2
  · simpa [tailAt,h] using (order_gainX hm).le
  push Not at h
  rcases eq_or_ne m 5 with he|he
  · subst m
    have ha := fullRowX5short
    have hb := fullRowX5long
    norm_num [wX,tailAt] at ha hb ⊢
    linarith only [ha,hb]
  have hh : 3 < m := by omega
  have he' : (8:ℝ) ≤ m := by exact_mod_cast (show 8 ≤ m by omega)
  have hx : 0 ≤ (m:ℝ)-4 := by linarith
  have h₁ := gainX_inc (s := fee true) (w := 1.87) (c := 4) (d := 3) (u := 0.48)
    (by norm_num) hx
  have h₂ := gainX_inc (s := fee false) (w := 1.42) (c := 4) (d := 3) (u := 0.37)
    (by norm_num) hx
  rw [show 4+((m:ℝ)-4) = m by ring, show 3+((m:ℝ)-4) = m-1 by ring] at h₁ h₂
  simp only [wX, tailAt,h,hm,true_and,Nat.cast_one,ite_eq_right hh.ne', Bool.false_eq_true, ↓reduceIte]
  linarith only [he',h₁,h₂,hx,rowX4short,rowX4long,
    mul_le_mul_of_nonneg_left rowX1short.le hx, mul_le_mul_of_nonneg_left rowX1long.le hx]

lemma paid2 (hm : 3 ≤ m) :
    m*0.10729 - (3*0.10729-1/6) + sideX m ≤ xMean 2 m := by
  have hx : (3:ℝ) ≤ m := by exact_mod_cast hm
  rw [sideX,Nat.cast_sub hm]
  norm_num [xMean,xNear,xAway,tx]
  linarith only [hx]

lemma paid3 (hm : 3 ≤ m) :
    m*0.10729 - 5/36 + sideX m ≤ xMean 3 m := by
  have hx : (3:ℝ) ≤ m := by exact_mod_cast hm
  rw [sideX,Nat.cast_sub hm]
  norm_num [xMean,xNear,xAway,tx,bx3,extra]
  linarith only [hx]

def riseX (t : ℕ) (p : Nat.Primes) := addedX p.val (t.factorization p.val)

def chargeX (t : ℕ) :=
  0.0163*log (core t (tailAt 3 2)) + sideX (t.factorization 2)*log 2 +
    sideX (t.factorization 3)*log 3

lemma rise_sum (t : ℕ) : HasPrimeSum (riseX t) (chargeX t) := by
  unfold chargeX
  refine ((((HasPrimeSum.factorization _).const_mul _).add
    (HasPrimeSum.two.const_mul _)).add (HasPrimeSum.three.const_mul _)).congr ?_
  intro p
  rw [core_val _ _ _ (by decide)]
  rcases prime_cases p.val with h|h|h
  · norm_num [riseX,addedX,h]
  · norm_num [riseX,addedX,h]
  simp [riseX,addedX,h,show p.val ≠ 2 by omega,show p.val ≠ 3 by omega]

variable {p : Nat.Primes} {t u v : ℕ}

lemma price_on (ht : p.val ∣ t) (hm : 3 ≤ t.factorization p.val) (hu : ¬p.val ∣ u)
    (hv : ¬p.val ∣ v) : xTarget t u v p + riseX t p ≤ xMean p.val (t.factorization p.val) := by
  rw [xTarget,cost_zero hu,cost_zero hv,riseX,addedX]
  have he : p.val = 2 → 2 ∣ t := fun he => he ▸ ht
  rcases prime_cases p.val with hp|hp|hp
  · have h := paid2 hm
    norm_num [hp,cost,xEven,he hp] at h ⊢
    linarith only [h]
  · have h := paid3 hm
    norm_num [hp,cost] at h ⊢
    linarith only [h]
  simp only [cost,hp,true_and,ite_eq_right (show p.val ≠ 2 by omega),
    ite_eq_right (show p.val ≠ 3 by omega),zero_add,zero_div,sub_zero]
  rw [mul_comm (0.10729:ℝ),mul_comm (0.00720:ℝ)]
  simpa [xMean,xNear,xAway,rawX,show p.val ≠ 2 by omega,
    show p.val ≠ 3 by omega] using near_big hm

end OrderTriple.Witness
end

/-

Charging the exceptional part of the marked term in all dyadic cases.
Adapted from OpenAI's Covers and FourthRoots.
-/
noncomputable section
namespace OrderTriple.Witness
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.DegreeTwelve

variable {t u v : ℕ} {X Y : ℤ} {s : Bool}

def fineX (s : Bool) (t u v : ℕ) (p : Nat.Primes) :=
  (if s then newX t u v p else xTarget t u v p) + riseX t p

def credit (s : Bool) (t : ℕ) : ℝ := if s then (if 2 ∣ t then 0 else 1/8)*log 2 else 0

lemma fineX_sum (s : Bool) (t u v : ℕ) : HasPrimeSum (fineX s t u v)
    (0.10729*log t - 0.00720*mass t - (mass u + mass v)/24 -
      xEven t*log 2 - 5/36*log 3 + credit s t + chargeX t) := by
  cases s
  · rw [show credit false t = 0 from rfl,add_zero]
    exact (sum_x t u v).add (rise_sum t)
  · exact (sum_newX t u v).add (rise_sum t)

lemma Pair.fine_localX (a : Pair t u v) (hs : s = true → Strong t u v)
    (h : Signed t u v X Y) (p : Nat.Primes) {w i x y : PadicAlgCl p.val}
    (hw : Shape.hex.Root w) (hi : i^2 = -1) (hx : x^4 = X) (hy : y^4 = Y) :
    paidOrbit w i x y (fineX s t u v p) := by
  by_cases ht : p.val ∣ t
  · have hu := cop_not h.sum.ab ht
    have hv := cop_not h.sum.ac ht
    have hm := a.ft _ p.property ht
    have he : fineX s t u v p = xTarget t u v p + riseX t p := by
      have h₂ : p.val = 2 → 2 ∣ t := fun h => h ▸ ht
      unfold fineX newX
      split_ifs <;> grind
    rw [he]
    exact paid_measured hi hw hm (hx.symm ▸ h.at_left hv)
      (by rw [hx,hy]; exact h.jet_diff) (price_on ht hm hu hv)
  have hz : riseX t p = 0 := by
    norm_num [riseX,addedX,vanishes ht,tailAt,sideX]
  rw [fineX,hz,add_zero]
  split
  · exact (hs (by assumption)).localX h p hw hi hx hy
  · exact x_local h a.ft a.fu a.fv p hw hi hx hy

lemma Pair.fine_masterX (h : Pair t u v) (hs0 : s = true → Strong t u v) (huv : u ≤ v) :
    primeSum (fineX s t u v) ≤ logHt t u v / 12 +
      (if u+v=t then 0.368 else 0.3652) + log 3 / 4 + phiX := by
  have hg : Comparison .X := Completion.Suffices.comparison (Realization.suffices_bound .X)
  obtain ⟨X,Y,hs⟩ := signed h.toPrimitiveSum
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (X:Qbar) (show 0 < 4 by decide)
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (Y:Qbar) (show 0 < 4 by decide)
  obtain ⟨i,hi⟩ := Shape.square.exists_root Qbar
  obtain ⟨w,hw⟩ := Shape.hex.exists_root Qbar
  have hy' (j) : rot i y j ^ 4 = Y := (rot_pow i y hi j).trans hy
  have hn (j) := hs.branch_ne (by decide) hx (hy' j)
  have ha (j) : i*(x+rot i y j) ≠ 0 := mul_ne_zero hi.ne_zero (hn j).1
  refine hg w (fun j => i*(x+rot i y j)) (fun j => x-rot i y j) _ _ hw
    (fun j => ⟨ha j,(hn j).2⟩) ?_ (fineX_sum s t u v).fin ?_ ?_
  · intro j z hz
    have hnz : z^3 ≠ 0 := hz.symm ▸ div_ne_zero (ha j) (hn j).2
    exact Quadratic.fourth_mark hw hs.ne hx (hy' j) (square_root hi)
      ((eq_div_iff (hn j).2).mp hz) hnz
  · intro σ
    simp only [map_mul,map_add,map_sub,rot_map,Fintype.card_fin,Nat.cast_ofNat]
    rw [branch_sum _ _ (square_root (hi.map σ))]
    exact mul_le_mul_of_nonneg_left (hs.archX huv (square_root (hi.map σ))
      (by rw [← map_pow,hx,map_intCast]) (by rw [← map_pow,hy,map_intCast])) (by norm_num)
  · intro p σ
    simp only [map_mul,map_add,map_sub,rot_map,Fintype.card_fin,Nat.cast_ofNat]
    exact h.fine_localX hs0 hs p (hw.map σ) (square_root (hi.map σ))
      (by rw [← map_pow,hx,map_intCast]) (by rw [← map_pow,hy,map_intCast])

lemma price_tight {d : ℕ} (hd : 0 < d) (ht : 0 < t) (h : d*(base t)^3 ∣ t) :
    log d + mass t ≤ log t := by
  have hp : 0 < (base t : ℝ) := by exact_mod_cast base_pos t
  have gd : (d:ℝ)*(base t:ℝ)^3 ≤ t := by exact_mod_cast Nat.le_of_dvd ht h
  have l := log_le_log (by positivity) gd
  rw [log_mul (by positivity) (by positivity),log_pow,Nat.cast_ofNat] at l
  exact l

def xRate (s : Bool) (t u v : ℕ) : ℝ :=
  if s then (if u+v=t then 0.592 else 0.5892) else (if u+v=t then 0.6785 else 0.6757)

lemma Pair.paid_X {d : ℕ} (a : Pair t u v) (hs : s = true → Strong t u v) (hd : 0 < d)
    (hp : d*(base t)^3 ∣ t) (huv : u ≤ v) :
    0.10009*log t + 0.00720*log d + chargeX t <
      logHt t u v / 12 + xRate s t u v := by
  have h := a.fine_masterX hs huv
  rw [(fineX_sum s t u v).eq,a.mu,a.mv,xEven,credit] at h
  unfold xRate
  split_ifs at h ⊢ <;>
    linarith only [h,price_tight hd a.a_pos hp,phiX_lt,log_two_lt_d9,log_three_lt_d9]

end OrderTriple.Witness
end

/-

Dyadic intervals with exact integer endpoints. Each step locates a
power of two by halving the remaining range of exponents.
-/
namespace OrderTriple.Witness

variable {x k n a b : ℕ}

lemma order_lo (hx : 0 < x) (k : ℕ) : 2^orderBit k x ≤ x := by
  induction k generalizing x with
  | zero => rw [orderBit,pow_zero]; omega
  | succ k ih =>
    rw [orderBit,Nat.shiftRight_eq_div_pow]
    simp only [beq_iff_eq]
    split
    · exact ih hx
    rename_i h
    rw [pow_add,mul_comm]
    exact (Nat.le_div_iff_mul_le (by positivity)).mp (ih (Nat.pos_of_ne_zero h))

lemma order_hi (hx : x < 2^(2^k)) : x < 2^(orderBit k x + 1) := by
  induction k generalizing x with
  | zero => simpa [orderBit] using hx
  | succ k ih =>
    rw [pow_succ,mul_two,pow_add] at hx
    rw [orderBit,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,one_mul]
    simp only [beq_iff_eq]
    split
    · rename_i h
      rw [Nat.div_eq_zero_iff] at h
      exact ih (h.resolve_left (by positivity))
    rw [add_assoc,pow_add,mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by positivity)).mp
      (ih ((Nat.div_lt_iff_lt_mul (by positivity)).mpr hx))

lemma bounded_band (hx : x < 2^n) (hx' : 0 < x) : band x < 4*n := by
  have h := order_lo (pow_pos hx' 4) 9
  have hb : x^4 < 2^(4*n) := by
    rw [mul_comm,pow_mul]
    exact Nat.pow_lt_pow_left hx (by decide)
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp (h.trans_lt hb)

noncomputable section
open Real

lemma log2_pos : 0 < log 2 := log_pos (by norm_num)

lemma log_lower (hx : 0 < x) (k : ℕ) : (orderBit k x:ℝ)*log 2 ≤ log x := by
  have h : (2:ℝ)^orderBit k x ≤ x := by exact_mod_cast order_lo hx k
  simpa only [log_pow] using log_le_log (by positivity) h

lemma log16 (hx : 0 < x) : (scaleLog x:ℝ)*log 2 ≤ 16*log x := by
  have h := log_lower (pow_pos hx 16) 10
  rw [Nat.cast_pow,log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  exact h

lemma band_lo (hx : 0 < x) : (band x:ℝ)*log 2 ≤ 4*log x := by
  have h := log_lower (pow_pos hx 4) 9
  rw [Nat.cast_pow,log_pow,Nat.cast_ofNat] at h
  exact h

lemma pow4_bound (h : x < 2^n) (he : n*4 < 2^k) : x^4 < 2^(2^k) := by
  have hh := Nat.pow_lt_pow_right (by decide : (1:ℕ)<2) he
  rw [pow_mul] at hh
  exact (Nat.pow_lt_pow_left h (by decide : 4 ≠ 0)).trans hh

lemma band_hi (hx : 0 < x) (hz : x < 2^65) :
    4*log x < ((band x:ℝ)+1)*log 2 := by
  have ht := pow4_bound hz (by decide : 65*4 < 2^9)
  have hb : (x:ℝ)^4 < 2^(band x+1) := by exact_mod_cast order_hi ht
  have h := log_lt_log (by positivity) hb
  rw [log_pow,log_pow,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one] at h
  exact h

lemma band_ge (hx : 0 < x) (h : a ≤ band x) : (a:ℝ)*log 2 ≤ 4*log x :=
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) log2_pos.le).trans (band_lo hx)

lemma band_lt (hx : 0 < x) (hz : x < 2^65) (h : band x < a) :
    4*log x < (a:ℝ)*log 2 := by
  have hh : (band x:ℝ)+1 ≤ a := by exact_mod_cast h
  exact (band_hi hx hz).trans_le (mul_le_mul_of_nonneg_right hh log2_pos.le)

end
end OrderTriple.Witness

/-

Integer lower bounds for the contributions of the residual powers.
-/
namespace OrderTriple.Witness

noncomputable section
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

variable {t n a b x y z w : ℕ}

lemma cut_log (x : ℕ) : (cut x:ℝ)*16000000000 * log 2 ≤ (x:ℝ)*1024 * log 2 := by
  apply mul_le_mul_of_nonneg_right _ log2_pos.le
  have h : cut x*16000000000 ≤ x*1024 :=
    (Nat.mul_le_mul_right _ (min_le_right 8191 _)).trans (Nat.div_mul_le_self _ _)
  exact_mod_cast h

lemma ln3_lower (x : ℕ) : 253584*(x:ℝ)*log 2 ≤ 160000*x*log 3 := by
  have h : 253584*log 2 ≤ 160000*log 3 := by
    linarith only [log_two_lt_d9,log_three_gt_d9]
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) x)]

theorem Form3.lower (f : Form3 t a b x y z) :
    (price3 a b y z:ℝ)/1024 * log 2 ≤
      0.0072*log (↑(small a b * y^4 * z^5):ℝ) + chargeX t := by
  have hy := f.ypos
  have hz := f.zpos
  have h := cut_log (160000*fee3 a + 253584*fee3 b +
    10000*(2880*scaleLog y+5230*scaleLog z))
  change ((price3 a b y z:ℝ)*16000000000 * log 2 ≤ _) at h
  have hb := ln3_lower (fee3 b)
  simp only [fee3,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hb h
  rw [chargeX, f.va,f.vb,f.coz]
  simp (disch := positivity) only [sideX,small,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    log_mul,log_pow]
  linarith only [h,hb,log16 hy,log16 hz]

lemma credit3_cast (b : ℕ) : (credit3 b:ℝ) = 100000*extra3 true b := by
  simp only [credit3,extra3,↓reduceIte]
  split_ifs <;> norm_num

theorem Form4.lower (f : Form4 n a b x y z w) :
    ((price4 a b y z w:ℝ)/1024 + extra2 true a)*log 2 ≤ fareOf true n := by
  have h := cut_log (160000*fee4 a + 253584*(fee4 b + credit3 b) +
    10000*(4460*scaleLog y+8150*scaleLog z+11470*scaleLog w))
  change ((price4 a b y z w:ℝ)*16000000000 * log 2 ≤ _) at h
  have hb := ln3_lower (fee4 b+credit3 b)
  simp only [fee4,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,credit3_cast] at hb h
  rw [fareOf, f.va,f.vb,f.coy,f.coz,f.cow]
  simp only [fare,g5,g6,g7,bonus,slope,↓reduceIte]
  linarith only [h,hb,log16 f.ypos,log16 f.zpos,log16 f.wpos]

end
end OrderTriple.Witness

/-

Soundness of the rational archimedean grid.
-/
namespace OrderTriple.Witness

theorem allN_valid {test : ℕ → Bool} {n i : ℕ} (ht : allN test n = true)
    (hi : i < n) : test i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allN,Bool.and_eq_true] at ht
    obtain rfl|h := eq_or_lt_of_le (Nat.le_of_lt_succ hi)
    · exact ht.1
    · exact ih ht.2 h

noncomputable section
open Real

variable {s m b z k g t u v : ℕ}

lemma log_pow_cmp {x y : ℝ} {n k : ℕ} (hx : 0 < x) (hy : 0 < y)
    (h : x^n ≤ 2^k*y^n) : (n:ℝ)*log (x/y) ≤ k*log 2 := by
  have he := log_le_log (by positivity) h
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at he
  rw [log_div hx.ne' hy.ne']
  linarith only [he]

lemma cast_powArch (x n : ℕ) : (powArch x n:ℝ) = (x:ℝ)^n := by
  simp [powArch]

lemma tab_price (hm : 0 < (m:ℝ)) (hb : 0 < b) (hz : b ≤ z)
    (hc : 3*b^2*z + 4*m^3 < z^3 + 2*b^3) (hp : powArch z 50000 ≤ 2^k*powArch m 50000) :
    ArchPrice ((b:ℝ)/m) ((z:ℝ)/m) ((k:ℝ)/100000 * log 2) := by
  have hz' : 0 < (z:ℝ) := by exact_mod_cast hb.trans_le hz
  refine ⟨by positivity, div_le_div_of_nonneg_right (by exact_mod_cast hz) hm.le, ?_, ?_⟩
  · have hc' : (3:ℝ)*b^2*z + 4*(m:ℝ)^3 < (z:ℝ)^3 + 2*(b:ℝ)^3 := by exact_mod_cast hc
    field_simp
    linarith only [hc']
  · have hp' := (Nat.cast_le (α:=ℝ)).mpr hp
    simp only [Nat.cast_mul,cast_powArch,Nat.cast_pow,Nat.cast_ofNat] at hp'
    have he := log_pow_cmp (n:=50000) (k:=k) hz' hm hp'
    rw [Nat.cast_ofNat] at he
    linarith only [he]

lemma tab_ratio (hm : 0 < (m:ℝ)) (hb : 0 < b)
    (hr : m^12 ≤ b^12*2^s) (ht : 0 < (t:ℝ)) (hv : 0 < (v:ℝ))
    (hl : (s:ℝ)*log 2 ≤ 4*(log v - log t)) :
    (t:ℝ) ≤ ((b:ℝ)/m)^3 * v := by
  have hh : 0 < (b:ℝ) := by exact_mod_cast hb
  have he := log_pow_cmp (n:=12) (k:=s) hm hh (by rw [mul_comm]; exact_mod_cast hr)
  rw [Nat.cast_ofNat,log_div hm.ne' hh.ne'] at he
  apply (log_le_log_iff ht (by positivity)).mp
  rw [log_mul (by positivity) hv.ne',log_pow,log_div hh.ne' hm.ne',Nat.cast_ofNat]
  linarith only [hl,he]

lemma tab_span (hm : 0 < (m:ℝ)) (hb : b < m)
    (hp : powArch m 12000 ≤ 2^g*powArch (m^3-b^3) 4000) (he : t + u = v)
    (hu : 0 < (u:ℝ)) (hv : 0 < (v:ℝ)) (ht : (t:ℝ) ≤ ((b:ℝ)/m)^3 * v) :
    4000*(log v - log u) ≤ (g:ℝ)*log 2 := by
  have hd := Nat.pow_lt_pow_left hb (by decide : 3 ≠ 0)
  have hd' : (b:ℝ)^3 < (m:ℝ)^3 := by exact_mod_cast hd
  have hm' := pow_pos hm 3
  have hy := sub_pos.mpr hd'
  have hh := log_pow_cmp (n:=4000) (k:=g) hm' hy (by
    rw [← pow_mul,show 3*4000=12000 from rfl]
    have ha := (Nat.cast_le (α:=ℝ)).mpr hp
    simp only [Nat.cast_mul,cast_powArch,Nat.cast_pow,Nat.cast_sub hd.le,Nat.cast_ofNat] at ha
    exact ha)
  have he' : (t:ℝ)+u=v := by exact_mod_cast he
  have hc : (v:ℝ)/u ≤ (m:ℝ)^3/((m:ℝ)^3-(b:ℝ)^3) := by
    rw [div_le_div_iff₀ hu hy]
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ hm'] at ht
    linarith only [ht,congrArg (fun x : ℝ => x*(m:ℝ)^3) he']
  have hc' := log_le_log (div_pos hv hu) hc
  rw [log_div hv.ne' hu.ne'] at hc'
  rw [Nat.cast_ofNat] at hh
  linarith only [hh,hc']

lemma log_power_bound {x n : ℕ} (hx : 0 < (x:ℝ)) (h : x < 2^n) :
    log x < (n:ℝ)*log 2 := by
  have he := (Nat.cast_lt (α:=ℝ)).mpr h
  rw [Nat.cast_pow,Nat.cast_ofNat] at he
  simpa only [log_pow] using log_lt_log hx he

lemma tab_step (hm : 0 < (m:ℝ)) (h : testArchRow s b z m k g = true) (he : t + u = v)
    (ht : 0 < t) (hu : 0 < u) (hv : v < 2^65)
    (hl : (s:ℝ)*log 2 ≤ 4*(log v-log t)) :
    (∃ b z, ArchPrice b z ((k:ℝ)/100000 * log 2) ∧ (t:ℝ) ≤ b^3 * v) ∧
      4000*(log v-log u) ≤ (g:ℝ)*log 2 := by
  simp only [testArchRow,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hb,hz⟩,hr⟩,hc⟩,hp⟩,hg⟩ := h
  have hv' : 0 < (v:ℝ) := by exact_mod_cast (show 0 < v by omega)
  have hb' := tab_ratio hm hb hr (show 0 < (t:ℝ) by positivity) hv' hl
  refine ⟨⟨_,_,tab_price (k:=k) (z:=z) hm hb hz hc hp,hb'⟩,?_⟩
  by_cases hs : s = 0
  · rw [ite_eq_left hs] at hg
    have ha := log_power_bound hv' hv
    rw [Nat.cast_ofNat] at ha
    rw [show g = 260000 by simpa using hg,Nat.cast_ofNat]
    linarith only [ha,log_nonneg (show 1 ≤ (u:ℝ) by exact_mod_cast hu)]
  · simp only [ite_eq_right hs,Bool.and_eq_true,decide_eq_true_eq] at hg
    exact tab_span (g:=g) hm hg.1 hg.2 he (by positivity) hv' hb'

theorem tab_correct (hs : s ≤ 48) (he : t + u = v)
    (ht : 0 < t) (hu : 0 < u) (hv : v < 2^65)
    (hl : (s:ℝ)*log 2 ≤ 4*(log v-log t)) :
    (∃ b z, ArchPrice b z ((costArch s:ℝ)/100000 * log 2) ∧ (t:ℝ) ≤ b^3 * v) ∧
      4000*(log v-log u) ≤ (maxArch s:ℝ)*log 2 := by
  have hr : testArch s = true := allN_valid arch_tabulated (show s < 49 by omega)
  unfold testArch at hr
  exact tab_step (k:=costArch s) (g:=maxArch s) (s:=s) (b:=bdArch s) (z:=zArch s) (m:=denArch) (by norm_num [denArch])
    hr he ht hu hv hl

end
end OrderTriple.Witness

/-

Classification at two and a lower bound for the gap between the
marked term and the largest term, in quarter bits.
-/
namespace OrderTriple.Witness

noncomputable section
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

variable {t u v q r g p e a b x y z w : ℕ} {sum : Bool}

def tag (n : ℕ) := twoKind (n.factorization 2)

lemma two_tag (f : Full 3 u) : (2 ∣ u ↔ tag u ≠ 0) ∧ (tag u = 0 ∨ tag u = 3 ∨ tag u = 4) := by
  unfold tag twoKind
  by_cases h : 2 ∣ u
  · have := f 2 Nat.prime_two h
    omega
  · rw [vanishes h]
    omega

lemma Pair.kind (h : Pair t u v) :
    ((tag u = 0 ∧ (tag v = 0 ∨ tag v = 3 ∨ tag v = 4)) ∨
      ((tag u = 3 ∨ tag u = 4) ∧ tag v = 0)) ∧
    (2 ∣ t ↔ regime (tag u) (tag v) = 0) := by
  have hu := two_tag h.fu
  have hv := two_tag h.fv
  have hn : 2 ∣ u → ¬2 ∣ v := cop_not h.bc
  unfold regime
  rcases h.eqn with h|h|h <;> omega

lemma Pair.marked_kind (h : Pair t u v) (f : Form3 t a b x y z) :
    markKind a = needKind (regime (tag u) (tag v)) := by
  have he := (two_tag h.ft).1
  have hq := h.kind.2
  rw [tag,f.va,twoKind] at he
  unfold markKind needKind
  split_ifs <;> omega

lemma Pair.is_strong (h : Pair t u v) (hg : regime (tag u) (tag v) ≠ 3) : Strong t u v := by
  have hh := h.kind.1
  unfold regime tag twoKind at hg
  unfold tag twoKind at hh
  exact ⟨h,fun hu => by have := h.fu _ Nat.prime_two hu; omega,
    fun hv => by have := h.fv _ Nat.prime_two hv; omega⟩

lemma Pair.bound_bits (h : Pair t u v) :
    max t (max u v) < 2^bits (regime (tag u) (tag v)) := by
  unfold bits
  split
  · exact h.bound
  · exact (h.is_strong (by assumption)).bound

lemma xrate_upper (he : (u+v=t) ↔ sum = true) (g : ℕ) :
    xRate (decide (g ≠ 3)) t u v ≤ (allowance g sum:ℝ)/100000*log 2 := by
  unfold xRate allowance
  simp only [he]
  simp only [decide_eq_true_eq]
  by_cases hg : g = 3 <;> cases sum <;>
    simp only [hg,ne_eq,not_true_eq_false,not_false_eq_true,↓reduceIte,
      Bool.false_eq_true,Nat.cast_ofNat] <;> linarith only [log_two_gt_d9]

lemma Pair.grid_X (h : Pair t u v) (f : Form3 t a b x y z)
    (hg : g = regime (tag u) (tag v)) (he : (u+v=t) ↔ sum = true)
    (ht : e ≤ band t) (huv : u ≤ v) :
    (loadX e (price3 a b y z):ℝ)*log 2 <
      (grace g sum:ℝ)*log 2 + 800000*(logHt t u v-log t) := by
  have hy := f.ypos
  have hz := f.zpos
  have hs := small_pos a b
  have hx := h.paid_X (s:=decide (g ≠ 3)) (fun hg' =>
    h.is_strong (hg ▸ of_decide_eq_true hg' : regime (tag u) (tag v) ≠ 3))
      (by positivity) f.price huv
  simp only [loadX,grace,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  linarith only [hx,f.lower,xrate_upper he g,band_ge h.a_pos ht]

lemma Pair.sum_X (h : Pair t u v) (f : Form3 t a b x y z)
    (hg : g = regime (tag u) (tag v)) (he : u+v=t)
    (ht : e ≤ band t) (huv : u ≤ v) :
    loadX e (price3 a b y z) < grace g true := by
  have hx := h.grid_X (sum:=true) f hg (by simp [he]) ht huv
  rw [logHt,show max t (max u v) = t by omega,sub_self,mul_zero,add_zero] at hx
  exact Nat.cast_lt.mp ((mul_lt_mul_iff_left₀ log2_pos).mp hx)

lemma shift_lower (hl : (loadX e p:ℝ)*log 2 <
      (grace g false:ℝ)*log 2 + 800000*(log v-log t)) (h : log t ≤ log v) :
    (shiftX g e p:ℝ)*log 2 ≤ 4*(log v-log t) := by
  by_cases hh : loadX e p ≤ grace g false
  · rw [shiftX,Nat.sub_eq_zero_of_le hh,Nat.zero_div,Nat.cast_zero]
    linarith only [h]
  have hs : (shiftX g e p:ℝ)*200000 ≤ (loadX e p:ℝ) - grace g false := by
    rw [← Nat.cast_sub (le_of_not_ge hh)]
    exact_mod_cast Nat.div_mul_le_self (loadX e p-grace g false) 200000
  linarith only [hl,mul_le_mul_of_nonneg_right hs log2_pos.le]

lemma Pair.diff_X (h : Pair t u v) (f : Form3 t a b x y z)
    (hg : g = regime (tag u) (tag v)) (he : t+u=v) (ht : e ≤ band t) :
    (shiftX g e (price3 a b y z):ℝ)*log 2 ≤ 4*(log v-log t) := by
  have hu := h.b_pos
  have hx := h.grid_X (sum:=false) f hg (by simp; omega) ht (by omega)
  rw [logHt,show max t (max u v) = v by omega] at hx
  exact shift_lower hx (log_le_log (by exact_mod_cast h.a_pos)
    (by exact_mod_cast (show t ≤ v by omega)))

end
end OrderTriple.Witness

/-

A necessary pair of inequalities on the two unmarked terms.
-/
namespace OrderTriple.Witness

noncomputable section
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

variable {t u v q r g p e a b x y z w E h i j k d s : ℕ}

lemma band_mono (hp : 0 < u) (huv : u ≤ v) (hv : v < 2^65) : band u ≤ band v := by
  have hh := log_le_log (by exact_mod_cast hp : 0 < (u:ℝ))
    (Nat.cast_le.mpr huv : (u:ℝ) ≤ v)
  have hb := band_hi (hp.trans_le huv) hv
  by_contra! ho
  have h₁ := band_ge hp (show band v + 1 ≤ band u by omega)
  rw [Nat.cast_add,Nat.cast_one] at h₁
  linarith only [hb,h₁,hh]

lemma gap_index (ht : 0 < t) (hv : 0 < v) (hvc : v < 2^65) (he : e ≤ band t)
    (hh : (h:ℝ)*log 2 ≤ 4*(log v-log t)) : e+h ≤ band v := by
  by_contra! ho
  have ha := band_lt hv hvc ho
  rw [Nat.cast_add] at ha
  linarith only [ha,hh,band_ge ht he]

lemma gap_sector (ht : 0 < t) (hv : 0 < v) (htc : t < 2^65) (he : band t < E)
    (hh : (h:ℝ)*log 2 ≤ 4*(log v-log t)) :
    (sector E h (band v):ℝ)*log 2 ≤ 4*(log v-log t) := by
  have hr : sector E h (band v) ≤ max h (band v-E) := min_le_right _ _
  apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr) log2_pos.le)
  rcases le_total (band v-E) h with h₁|h₁
  · rwa [max_eq_left h₁]
  by_cases hl : band v ≤ E
  · rw [Nat.sub_eq_zero_of_le hl,max_eq_left (by omega)]
    exact hh
  rw [max_eq_right h₁,Nat.cast_sub (le_of_not_ge hl)]
  linarith only [band_lo hv,band_lt ht htc he]

lemma delta_bound (hu : 0 < u) (hv : 0 < v) (hv' : v < 2^65)
    (h : 4000*(log v-log u) ≤ (maxArch s:ℝ)*log 2) :
    4000*(log v-log u) ≤ (delta s (band v) (band u):ℝ)*log 2 := by
  unfold delta
  rw [Nat.cast_min,min_mul_of_nonneg _ _ log2_pos.le]
  refine le_min h ?_
  have he : (band v:ℝ)+1-band u ≤ ((band v+1-band u:ℕ):ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show band v+1 ≤ band v+1-band u + band u by omega)
  rw [Nat.cast_mul,Nat.cast_ofNat]
  linarith only [band_hi hv hv',band_lo hu,mul_le_mul_of_nonneg_right he log2_pos.le]

lemma Pair.dyadic_charge (P : Pair t u v) (ha : u.factorization 2 = a)
    (hg : g = regime (tag u) (tag v)) :
    (charge g (tag u):ℝ)/100000 ≤ dEven t u + extra2 true a := by
  have hu := (two_tag P.fu).1
  have ht := P.kind.2
  have hm := P.kind.1
  rw [← hg] at ht
  have hq : tag u = min 4 a := by rw [tag,ha,twoKind]
  unfold regime at hg
  simp only [dEven,twoSave,extra2,charge,ht,hu,Bool.false_eq_true,↓reduceIte]
  split_ifs <;> norm_num1 <;> omega

lemma grid_low {U V : ℝ} (hv : 0 ≤ V)
    (hi : (i:ℝ)*log 2 ≤ 4*V)
    (hs : 4000*(V-U) ≤ (d:ℝ)*log 2)
    (hx : 0.12199*U + 0.05112*V + ((p:ℝ)/1024 + (charge g q:ℝ)/100000)*log 2 <
      V/6 + (k:ℝ)/100000*log 2 + 0.11725) :
    owed g q i p < offerD k d 12199 := by
  apply (Nat.cast_lt (α:=ℝ)).mp
  apply (mul_lt_mul_iff_left₀ log2_pos).mp
  simp only [owed,offerD,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add]
  linarith only [hi,hv,hs,hx,log_two_gt_d9]

lemma grid_high {U V : ℝ} (hv : 0 ≤ V)
    (hi : (i:ℝ)*log 2 ≤ 4*V)
    (hs : 4000*(V-U) ≤ (d:ℝ)*log 2)
    (hx : 0.12199*V + 0.05112*U + ((p:ℝ)/1024 + (charge g q:ℝ)/100000)*log 2 <
      V/6 + (k:ℝ)/100000*log 2 + 0.11725) :
    owed g q i p < offerD k d 5112 := by
  apply (Nat.cast_lt (α:=ℝ)).mp
  apply (mul_lt_mul_iff_left₀ log2_pos).mp
  simp only [owed,offerD,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add]
  linarith only [hi,hv,hs,hx,log_two_gt_d9]

lemma Pair.discount (P : Pair t u v) (f : Form4 u a b x y z w)
    (hg : g = regime (tag u) (tag v)) :
    ((price4 a b y z w:ℝ)/1024 + (charge g (tag u):ℝ)/100000)*log 2 ≤
      fareOf true u + fareOf false v + dEven t u * log 2 := by
  have hc := mul_le_mul_of_nonneg_right (P.dyadic_charge f.va hg) log2_pos.le
  linarith only [hc,f.lower,fare_nonneg false v]

lemma Pair.grid_D {a' b' x' y' z' w' : ℕ} (P : Pair t u v) (he : t + u = v)
    (f : Form4 u a b x y z w) (f' : Form4 v a' b' x' y' z' w')
    (hg : g = regime (tag u) (tag v)) (hs : s ≤ 48)
    (hl : (s:ℝ)*log 2 ≤ 4*(log v-log t)) :
    owed g (tag u) (band v) (price4 a b y z w) <
      offerD (costArch s) (delta s (band v) (band u)) 12199 ∧
    owed g (tag v) (band v) (price4 a' b' y' z' w') <
      offerD (costArch s) (delta s (band v) (band u)) 5112 := by
  have hv := P.c_pos
  have hv' := P.diff_bound he
  have hp : 0 ≤ log v := log_nonneg (by exact_mod_cast hv)
  obtain ⟨⟨β,ζ,H,hd⟩,hh⟩ := tab_correct hs he P.a_pos P.b_pos hv' hl
  have hδ := delta_bound P.b_pos hv hv' hh
  refine ⟨grid_low hp (band_lo hv) hδ ?_,grid_high hp (band_lo hv) hδ ?_⟩
  · have hx := P.dihedral H (by omega) (by rwa [show max t (max u v) = v by omega])
    rw [logHt,show max t (max u v) = v by omega] at hx
    linarith only [hx,P.discount f hg]
  · have hx := P.swap.dihedral H (by omega) (by rwa [show max t (max v u) = v by omega])
    rw [logHt,show max t (max v u) = v by omega] at hx
    have hr : g = regime (tag v) (tag u) := by rw [hg,regime,regime,max_comm]
    linarith only [hx,P.swap.discount f' hr]

end
end OrderTriple.Witness

/-

Passing from logarithm bands to integral intervals.
-/
namespace OrderTriple.Witness

variable {x e E i j t u v : ℕ}

lemma endpoints (he : e ≤ 260) : (endpoint e-1)^4 < 2^e ∧ 2^e ≤ (endpoint e)^4 := by
  have h := allN_valid endpoint_tabulated (show e < 261 by omega)
  simpa only [testEndpoint,Bool.and_eq_true,decide_eq_true_eq] using h

lemma ep_mono (h : i ≤ j) (hj : j ≤ 260) : endpoint i ≤ endpoint j := by
  by_contra! hc
  have he := Nat.pow_le_pow_left (show endpoint j ≤ endpoint i-1 by omega) 4
  have hh := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) h
  exact (not_lt.mpr (hh.trans ((endpoints hj).2.trans he))) (endpoints (h.trans hj)).1

lemma ep_le (hx : 0 < x) (hz : x < 2^65) (he : e ≤ 260) :
    endpoint e ≤ x ↔ e ≤ band x := by
  have hn := endpoints he
  constructor
  · intro h
    have hu : x^4 < 2^(band x+1) := order_hi (pow4_bound hz (by decide : 65*4<2^9))
    have hl := hn.2.trans (Nat.pow_le_pow_left h _)
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp
      (hl.trans_lt hu))
  intro h
  have hg : 2^band x ≤ x^4 := order_lo (pow_pos hx 4) _
  have hi := (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) h).trans hg
  have hr := (Nat.pow_lt_pow_iff_left (by decide : 4 ≠ 0)).mp (hn.1.trans_le hi)
  omega

lemma ep_lt (hx : 0 < x) (hz : x < 2^65) (he : e ≤ 260) :
    x < endpoint e ↔ band x < e := lt_iff_lt_of_le_iff_le (ep_le hx hz he)

lemma ep_range (hx : 0 < x) (hz : x < 2^65) :
    endpoint (band x) ≤ x ∧ x < endpoint (band x+1) := by
  have hi := bounded_band hz hx
  exact ⟨(ep_le hx hz (by omega)).mpr le_rfl,(ep_lt hx hz (by omega)).mpr (by omega)⟩

lemma Pair.ep_sum (P : Pair t u v) (hs : u+v=t) (he : e ≤ band t)
    (he' : band t < E) (hE : E ≤ 260) :
    endpoint (band u) + endpoint (band v) < endpoint E ∧
    endpoint e + 2 ≤ endpoint (band u + 1) + endpoint (band v + 1) := by
  have h := P.bound
  have h₁ := (ep_le P.a_pos (by omega) (show e ≤ 260 by omega)).mpr he
  have h₂ := (ep_lt P.a_pos (by omega) hE).mpr he'
  have hu := ep_range P.b_pos (by omega)
  have hv := ep_range P.c_pos (by omega)
  omega

lemma Pair.ep_diff (P : Pair t u v) (hs : t+u=v) (he : e ≤ band t)
    (he' : band t < E) (hE : E ≤ 260) :
    endpoint e + endpoint (band u) < endpoint (band v+1) ∧
    endpoint (band v) + 2 ≤ endpoint E + endpoint (band u+1) := by
  have h := P.bound
  have h₁ := (ep_le P.a_pos (by omega) (show e ≤ 260 by omega)).mpr he
  have h₂ := (ep_lt P.a_pos (by omega) hE).mpr he'
  have hu := ep_range P.b_pos (by omega)
  have hv := ep_range P.c_pos (by omega)
  omega

end OrderTriple.Witness
