import Conjectures.Erdos.Oai14OrderTriple.SpectralPrice2

/-
SPDX-License-Identifier: Apache-2.0
The fourth-root profile with a possible simple factor two.
Adapted for the interval [1,2) from the OpenAI NumberTheory
constructions in Conjectures.Erdos.Oai14OrderTriple under Apache-2.0.
Source modules include Covers, FourthRoots, SmallPrimes.
-/

noncomputable section
namespace OrderTriple
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Shape

variable {p : ℕ} [Fact p.Prime] {i w x y z r : PadicAlgCl p} {m : ℕ}

lemma net_X_two_small (hw : hex.Root w) (hi : i^2 = -1) (hm : 1 ≤ m) (hp2 : p = 2)
    (hr : JExact (r^4) m ((m:ℝ)-1)) 
    (hz : z^3 = i*(1+r)/(1-r)) : Net .X w z (-13/24) := by
  have h₃ : (1:ℝ) ≤ m := by exact_mod_cast hm
  have ht := hr.of_pow four_val
  rw [Nat.cast_ofNat] at ht
  have hpos : 0 < (m:ℝ)/4 := by linarith
  by_cases hp : p = 2
  · rw [ite_eq_left hp] at ht
    let L := max 1 (2-(m:ℝ)/4)
    have hL : 1 ≤ L := le_max_left _ _
    have hL' : 2-(m:ℝ)/4 ≤ L := le_max_right _ _
    have he : JExact i 0 (0-L) := (root_square (by rw [hi]; exact JExact.one.neg)
      (x:=i)).mono (by linarith)
    have hv : VExact p (2:PadicAlgCl p) 1 := by simpa [hp] using (VExact.two (p:=p))
    have hh := unit_quotient hpos (by norm_num) ht hv he (by linarith) (by linarith) hz
    apply net_off (d := -L) hw hh (fun h => by omega)
    · norm_num [vd,wild,n,hp]; linarith
    · norm_num [vd,wild,n,hp]
    intro s
    rw [hp]
    apply Offer.twoX rfl (by positivity)
    rw [zeroX2]
    apply le_min (by norm_num)
    unfold L
    rw [max_def]
    split <;> linarith
  contradiction

lemma local_X_two_small (hw : hex.Root w) (hi : i^2 = -1) (hm : 1 ≤ m) (hp : p = 2)
    (hx : JExact (x^4) 0 0) (hy : JExact (y^4) m ((m:ℝ)-1))
    :
    Local .X w (i*(x+y)) (x-y) (-13/24) := by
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
  apply net_X_two_small hw hi hm hp h
  rw [hz]
  field_simp [hv.ne]

end OrderTriple
end


noncomputable section
namespace OrderTriple
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Shape OAI.NumberTheory.Beal.Cyclic.DegreeTwelve

def fourAway (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → p ≠ 2 → 4 ≤ n.factorization p

def lowPrime (p : ℕ) : ℝ :=
  if p = 2 then -13/24 else if p = 3 then -5/36 else 0

def fourthAmount (t : ℕ) (p : Nat.Primes) := 0.10729*t.factorization p.val + lowPrime p.val

lemma sum_fourthAmount (t : ℕ) : HasPrimeSum (fourthAmount t)
    (0.10729*log t - 13/24*log 2 - 5/36*log 3) := by
  refine ((((HasPrimeSum.factorization t).const_mul 0.10729).sub
    (HasPrimeSum.two.const_mul (13/24))).sub (HasPrimeSum.three.const_mul (5/36))).congr ?_
  intro p
  unfold fourthAmount lowPrime
  split_ifs <;> first | omega | ring

variable {t u v : ℕ} {p : Nat.Primes} {X Y : ℤ}

lemma short_unmeasured {i w x y : PadicAlgCl p.val} (hw : hex.Root w) (hi : i^2 = -1)
    {m : ℕ} (hm : 0 < m) (hh : p.val ≠ 2 → 4 ≤ m)
    (hx : JExact (x^4) 0 0) (hy : JExact (y^4) m ((m:ℝ)-1))
    (hq : ∃ q : ℚ, (y/x)^4 = q) :
    Local .X w (i*(x+y)) (x-y) (lowPrime p.val) := by
  by_cases hp : p.val = 2
  · rw [lowPrime,ite_eq_left hp]
    exact local_X_two_small hw hi hm hp hx hy
  have ha := hh hp
  have he : lowPrime p.val = xOff p.val m := by
    simp [lowPrime,xOff,hp,show m ≠ 3 by omega]
  rw [he]
  exact local_X_off hw hi (by omega) hx hy hq

lemma corrected_local (h : Signed t u v X Y) (ft : Full 4 t)
    (fu : fourAway u) (fv : fourAway v)
    (p : Nat.Primes) {w i x y : PadicAlgCl p.val}
    (hw : hex.Root w) (hi : i^2 = -1) (hx : x^4 = X) (hy : y^4 = Y) :
    paidOrbit w i x y (fourthAmount t p) := by
  by_cases ht : p.val ∣ t
  · have hu := cop_not h.sum.ab ht
    have hv := cop_not h.sum.ac ht
    have hm := ft _ p.property ht
    refine paid_measured hi hw (by omega : 3 ≤ t.factorization p.val)
      (hx.symm ▸ h.at_left hv) (by rw [hx,hy]; exact h.jet_diff) ?_
    refine le_trans ?_ (price_X_on ht (by omega) hu hv)
    have hc : cost t p = 0 := by simp [cost,show t.factorization p.val ≠ 3 by omega]
    rw [fourthAmount,xTarget,hc,cost_zero hu,cost_zero hv]
    unfold lowPrime xEven
    split_ifs <;> first | omega | linarith
  rw [fourthAmount,vanishes ht,Nat.cast_zero,mul_zero,zero_add]
  apply paid_uniform hi
  intro r hr
  rw [hy] at hr
  by_cases hu : p.val ∣ u
  · have hv := cop_not h.sum.bc hu
    exact short_unmeasured (p:=p) hw hi (p.prop.factorization_pos_of_dvd h.sum.b_pos.ne' hu)
      (fu _ p.prop hu) (hx.symm ▸ h.at_left hv) (hr.symm ▸ h.jet_right)
      (rational_power (p:=p) hx hr)
  by_cases hv : p.val ∣ v
  · apply local_swap
    simpa [add_comm r x] using short_unmeasured (p:=p) hw (by rw [neg_sq,hi] : (-i)^2 = -1)
      (m:=v.factorization p.val) (p.prop.factorization_pos_of_dvd h.sum.c_pos.ne' hv)
      (fv _ p.prop hv) (x:=r) (y:=x)
      (hr.symm ▸ h.at_right hu) (hx.symm ▸ h.jet_left) (rational_power (p:=p) hr hx)
  have hp : p.val ≠ 2 := by
    intro he
    rw [he] at ht hu hv
    exact hv (h.even ht hu)
  rw [lowPrime,ite_eq_right hp]
  exact local_X_unit hp hw hi (hx.symm ▸ h.at_left hv) (hr.symm ▸ h.at_right hu)
    (by rw [hx,hr]; exact (h.at_diff ht).val)

lemma fourth_major (h : PrimitiveSum t u v)
    (ft : Full 4 t) (fu : fourAway u) (fv : fourAway v) (huv : u ≤ v) :
    primeSum (fourthAmount t) ≤ logHt t u v / 12 +
       (if u+v=t then 0.368 else 0.3652) + log 3 / 4 + phiX := by
  have hg : Comparison .X := Completion.Suffices.comparison (Realization.suffices_bound .X)
  obtain ⟨X,Y,hs⟩ := signed h
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (X:Qbar) (show 0 < 4 by decide)
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (Y:Qbar) (show 0 < 4 by decide)
  obtain ⟨i,hi⟩ := Shape.square.exists_root Qbar
  obtain ⟨w,hw⟩ := Shape.hex.exists_root Qbar
  have hy' (j) : rot i y j ^ 4 = Y := (rot_pow i y hi j).trans hy
  have hn (j) := hs.branch_ne (by decide) hx (hy' j)
  have ha (j) : i*(x+rot i y j) ≠ 0 := mul_ne_zero hi.ne_zero (hn j).1
  refine hg w (fun j => i*(x+rot i y j)) (fun j => x-rot i y j) _ _ hw
    (fun j => ⟨ha j,(hn j).2⟩) ?_ (sum_fourthAmount t).fin ?_ ?_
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
    exact corrected_local hs ft fu fv p (hw.map σ) (square_root (hi.map σ))
      (by rw [← map_pow,hx,map_intCast]) (by rw [← map_pow,hy,map_intCast])

lemma fourth_uniform (h : PrimitiveSum t u v)
    (ft : Full 4 t) (fu : fourAway u) (fv : fourAway v)
    (ht : max t (max u v) ≤ 2*t) : max t (max u v) < 2^56 := by
  have hb : primeSum (fourthAmount t) ≤ logHt t u v / 12 +
       (if u+v=t then 0.368 else 0.3652) + log 3 / 4 + phiX := by
    rcases le_total u v with he|he
    · exact fourth_major h ft fu fv he
    simpa only [logHt, max_comm v u, add_comm v u] using fourth_major h.acb ft fv fu he
  rw [(sum_fourthAmount t).eq] at hb
  have hp : (0:ℝ) < t := by exact_mod_cast h.a_pos
  have hm : (0:ℝ) < (max t (max u v) : ℕ) :=
    hp.trans_le (by exact_mod_cast le_max_left _ _)
  have hs : log (max t (max u v) : ℕ) ≤ log 2 + log t := by
    rw [← log_mul (by norm_num) hp.ne']
    exact log_le_log hm (by exact_mod_cast ht)
  have hl : log (max t (max u v) : ℕ) < log ((2:ℝ)^56) := by
    rw [log_pow,Nat.cast_ofNat]
    unfold logHt at hb
    split_ifs at hb <;> linarith only [hb,hs,phiX_lt,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]
  exact_mod_cast (log_lt_log_iff hm (by positivity)).mp hl

end OrderTriple
end
