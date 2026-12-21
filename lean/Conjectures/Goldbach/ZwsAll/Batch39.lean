import Conjectures.Goldbach.ZwsAll.Batch20
import Conjectures.Goldbach.ZwsAll.Batch36
import Conjectures.Goldbach.ZwsAll.Batch34
import Conjectures.Goldbach.ZwsAll.Batch23
import Conjectures.Goldbach.ZwsAll.Batch16

/- Adapted and regrouped from Zhe Wei, Higgsinos/goldbach, c8c2428650c432de7b09617d66e92834a3c541fa,
spectral-chen-grh. Apache-2.0. Sources and additional credits in ZwsAll.lean. -/

/- SpectralChen.Prime.GlobalMarkPrefix -/
section
noncomputable section
namespace SpectralChen.Lanes.Short
open SpectralChen.Resolvent.Finite (lower prec log_bound inverse_bound)
open SpectralChen.Intervals.Rows.Ordered.Grid (up tick)
open Real

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
def divisors : List ℕ := [2,3,5,7,11,13,17,19,23,29,31]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
def primes : List ℕ := (List.range 1097).filter fun q =>
  decide (3 ≤ q) && divisors.all (fun p => decide (1 < p ∧ p < q → ¬ p ∣ q))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
def shifts : ℕ := 0xe000e0000000e00000000000000000000000000000000000e00000000000e000df000000000000000000df00df000000000000000000df0000000000df00df000000000000000000de00de0000000000de000000de0000000000000000000000dd0000000000dd00000000000000dd0000000000dd0000000000dd000000dc00000000000000000000000000dc0000000000dc0000000000dc000000db00000000000000db000000000000000000db00000000000000db000000da00000000000000000000000000000000000000da000000da00d9000000d900000000000000000000000000d9000000d900d9000000d800000000000000000000000000d8000000000000000000d800d7000000d700d7000000000000000000d700d70000000000000000000000d6000000000000000000d600000000000000000000000000d5000000d500000000000000d5000000d50000000000d400000000000000d4000000d40000000000d40000000000d300000000000000d3000000000000000000d300000000000000d2000000000000000000d200000000000000d10000000000d1000000d10000000000000000000000d000d00000000000d00000000000d0000000cf00cf000000000000000000cf0000000000000000000000ce00ce000000ce0000000000ce0000000000cd00cd0000000000cd0000000000cd000000000000000000cc0000000000cc00cc0000000000cb0000000000cb000000000000000000ca0000000000ca0000000000000000000000000000000000c900c90000000000000000000000c80000000000c8000000c700000000000000c7000000c700000000000000c60000000000000000000000c5000000c500c5000000c400000000000000c40000000000c3000000c30000000000c300c3000000000000000000c200c2000000000000000000c100000000000000c0000000c000000000000000bf0000000000bf000000bf0000000000be0000000000bd00000000000000bd0000000000bc000000bc00bc000000000000000000bb0000000000ba00000000000000000000000000b9000000b800b8000000b800000000000000000000000000b6000000000000000000b500b5000000b40000000000b400b40000000000b30000000000b20000000000b1000000000000000000b000b00000000000af000000ae00ae000000ae0000000000000000000000ac0000000000000000000000aa00aa000000a900a9000000000000000000a700a60000000000a50000000000a4000000a40000000000a20000000000a100a10000000000000000009e009e00000000009d0000009c000000000000000000000000009800000097009600000095009400000093000000000000009000000000008e0000008c00000000008a008900000087000000000084008300000000008000000000007c0000007900770000007400000000006e006c0000000000650000005f005b00000053004d0000003f00340024000000
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
def jump (q : ℕ) := (shifts >>> (8*q)) &&& 255

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
def light (b : ℕ) := primes.filter (fun p => b < p)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
def fee (q : ℕ) (sq : Bool) := SpectralChen.Intervals.Rows.Ordered.Grid.up
  S (if sq then q*(q-1) else q-1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
def jumpBy (q : ℕ) (sq : Bool) := if sq then 2*jump q else jump q

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
def initialCost (b X k : ℕ) (sq : Bool) :=
  ((light b).map (fun q => fee q sq * (S+fetch X (k-jumpBy q sq)))).sum

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
def squareFee (j : ℕ) :=
  SpectralChen.Intervals.Rows.Ordered.Grid.up (tick 32 j * prec) (lower (j-1) 32)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
def extraCost (X k : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 =>
    let j := 224+(n+1)
    extraCost X k n + squareFee j * (S+fetch X (k-2*j))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
def markedCost (b X k y : ℕ) := initialCost b X k false + charge 32 X k 224 y
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
def squaredCost (b X k J : ℕ) := initialCost b X k true + extraCost X k (J-224)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem nodup : primes.Nodup := List.nodup_range.filter _
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem complete : ∀ q : Fin 1097, 3 ≤ q.val → q.val.Prime → q.val ∈ primes := by
  intro q hq hp
  refine List.mem_filter.mpr ⟨List.mem_range.mpr q.isLt,
    (Bool.and_eq_true _ _).mpr ⟨decide_eq_true hq,List.all_eq_true.mpr ?_⟩⟩
  intro a _
  apply decide_eq_true
  intro h hd
  exact (Nat.dvd_prime hp).mp hd |>.elim (ne_of_gt h.1) (ne_of_lt h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem grades : ∀ q ∈ primes, 3 ≤ q ∧ jump q ≤ 224 ∧ q*prec ≤ lower (jump q) 32 ∧
    S ≤ fee q false * (q-1) ∧ S ≤ fee q true * (q*(q-1)) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem quantity : ∀ j : Fin 417, 225 ≤ j.val →
    tick 32 j.val * prec ≤ squareFee j.val * lower (j.val-1) 32 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem end_bound : exp 7 < 1097 := by
  have h := pow_le_pow_left₀ (exp_pos _).le Real.exp_one_lt_d9.le 7
  rw [←exp_nat_mul] at h
  norm_num at h
  linarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem present {q b : ℕ} (hq : q.Prime) (hb : 2 ≤ b) (hl : b < q) (hu : (q:ℝ) ≤ exp 7) :
    q ∈ light b := by
  have hq' : q < 1097 := by exact_mod_cast hu.trans_lt end_bound
  exact List.mem_filter.mpr ⟨complete ⟨q,hq'⟩ (by change 3 ≤ q;omega) hq,decide_eq_true hl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem scale {q b : ℕ} (h : q ∈ light b) :
    log q ≤ (jump q:ℝ)/32 ∧ jump q ≤ 224 ∧
    1/((q:ℝ)-1) ≤ val (fee q false) ∧
    1/((q:ℝ)*(q-1)) ≤ val (fee q true) := by
  obtain ⟨ht,hu,hc,hf,hg⟩ := grades q (List.mem_filter.mp h).1
  have hq : (3:ℝ) ≤ q := by exact_mod_cast ht
  have hp : (0:ℝ) < q-1 := by linarith
  have hh := positive
  refine ⟨by simpa using log_bound (by omega : 0 < q) (by decide : 0 < 32) hc,hu,?_,?_⟩
  · rw [val,div_le_div_iff₀ hp hh,one_mul]
    exact_mod_cast (show (S:ℝ) ≤ ↑(fee q false) * (↑q-1) by
      have hx := Nat.cast_le (α:=ℝ) |>.mpr hf
      rwa [Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one] at hx)
  · rw [val,div_le_div_iff₀ (by positivity) hh,one_mul]
    have hx := Nat.cast_le (α:=ℝ) |>.mpr hg
    rwa [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one] at hx

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 30000 in
theorem square_fee {j : ℕ} (hj : 225 ≤ j) (hu : j ≤ 416) :
    val (tick 32 j) * exp (-(↑(j-1:ℕ)/32)) ≤ val (squareFee j) := by
  have he := inverse_bound (by decide : 0 < 32) (quantity ⟨j,by omega⟩ hj)
  rw [val,val,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by simpa using he) positive.le

end SpectralChen.Lanes.Short
end
end

/- SpectralChen.Prime.GlobalMarkExact -/
section
noncomputable section
namespace SpectralChen.Lanes.Short
open SpectralChen.Intervals.Rows.Ordered.Grid (tick extra)
open SignedReflection.Targets (GRH)
open Finset Real

variable {X k b y j J q : ℕ} {Z : ℝ} {F : Finset ℕ} {W : ℕ → ℝ}

set_option maxHeartbeats 1200000 in
def order (sq : Bool) (a : ℕ) := if sq then 2*a else a
set_option maxHeartbeats 1200000 in
def den (sq : Bool) (p : ℕ) : ℝ :=
  if sq then (p:ℝ)*((p:ℝ)-1) else (p:ℝ)-1

set_option maxHeartbeats 1200000 in
theorem roll (T : List ℕ) (hd : T.Nodup) (g : ℕ → ℕ) :
    units (T.map g).sum = ∑ q ∈ T.toFinset, units (g q) := by
  rw [List.sum_toFinset _ hd]
  induction T with
  | nil => simp [units]
  | cons p T ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,units_add,ih hd.of_cons]

set_option maxHeartbeats 1200000 in
theorem initial_rate (b X k : ℕ) (sq : Bool)
    (hw : ∀ i, W i = 1 + Lanes.val (fetch X (k-i))) :
    units (initialCost b X k sq) =
      ∑ q ∈ (light b).toFinset, Lanes.val (fee q sq) * W (jumpBy q sq) := by
  rw [initialCost,roll (light b) (nodup.filter _)]
  exact sum_congr rfl fun q _ => by rw [units_mul,hw]

set_option maxHeartbeats 1200000 in
theorem first_part (sq : Bool) (hb : 2 ≤ b) (hz : (b:ℝ) ≤ exp Z)
    (hs : ∀ p ∈ F, Nat.Prime p ∧ exp Z < (p:ℝ) ∧ (p:ℝ) ≤ exp 7)
    (hw : ∀ i, W i = 1 + Lanes.val (fetch X (k-i))) (hm : Monotone W) :
    (∑ p ∈ F, W (order sq (shift 32 p)) / den sq p) ≤ units (initialCost b X k sq) := by
  have hsub : F ⊆ (light b).toFinset := by
    intro p hp
    obtain ⟨hpr,hl,hu⟩ := hs p hp
    exact List.mem_toFinset.mpr (present hpr hb (Nat.cast_lt.mp (hz.trans_lt hl)) hu)
  have hW : ∀ i, 0 ≤ W i := by
    intro i
    rw [hw]
    exact add_nonneg zero_le_one (val_nonneg _)
  rw [initial_rate _ _ _ _ hw]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub
    (fun p _ _ => mul_nonneg (val_nonneg _) (hW _)))
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hl,_,hf,hg⟩ := scale (List.mem_toFinset.mp (hsub hp))
  have ht : shift 32 p ≤ jump p := by
    rw [shift,Nat.ceil_le,Nat.cast_ofNat]
    exact (le_div_iff₀ (by norm_num)).mp hl
  have h' : 1/den sq p ≤ Lanes.val (fee p sq) := by cases sq <;> first | exact hf | exact hg
  have hs' : order sq (shift 32 p) ≤ jumpBy p sq := by
    cases sq
    · exact ht
    · exact Nat.mul_le_mul_left _ ht
  exact (show W (order sq (shift 32 p)) / den sq p =
      1/den sq p * W (order sq (shift 32 p)) by ring).trans_le
    (mul_le_mul h' (hm hs') (hW _) (val_nonneg _))

set_option maxHeartbeats 1200000 in
theorem ordinary_bound (G : GRH) (hb : 2 ≤ b) (hz : (b:ℝ) ≤ exp Z)
    (hy : 224 < y)
    (hs : ∀ p ∈ F, p.Prime ∧ exp Z < (p:ℝ) ∧ (p:ℝ) ≤ exp ((y:ℝ)/32))
    (hw : ∀ i, W i = 1 + Lanes.val (fetch X (k-i))) (hm : Monotone W) :
    (∑ p ∈ F, W (shift 32 p)/((p:ℝ)-1)) ≤ units (markedCost b X k y) := by
  rw [markedCost,units_add,←sum_filter_add_sum_filter_not F (fun p => (p:ℝ) ≤ exp 7)]
  apply add_le_add
  · exact first_part false hb hz (fun p hp => by
      obtain ⟨hp,hu⟩ := mem_filter.mp hp
      exact ⟨(hs p hp).1,(hs p hp).2.1,hu⟩) hw hm
  have hw' : ∀ i, 0 ≤ W i := by
    intro i
    rw [hw]
    exact add_nonneg zero_le_one (val_nonneg _)
  have H := marked_bound_base G (K:=32) (by decide) (by decide) (i:=224) (by norm_num)
    hy (F.filter (fun p => ¬ (p:ℝ) ≤ exp 7)) (by
      intro p hp
      obtain ⟨hp,hu⟩ := mem_filter.mp hp
      norm_num only [Nat.cast_ofNat,show (224:ℝ)/32=7 by norm_num]
      exact ⟨(hs p hp).1,not_le.mp hu,(hs p hp).2.2⟩) W hw' hm
  apply H.trans
  simp_rw [hw,fetch_lane]
  exact (charge_cost _ _ _ _ _ hy.le).le

set_option maxHeartbeats 1200000 in
theorem extra_cost (X k n : ℕ) (hw : ∀ i, W i = 1 + Lanes.val (fetch X (k-i))) :
    units (extraCost X k n) =
     ∑ j ∈ Ioc 224 (224+n), Lanes.val (squareFee j) * W (2*j) := by
  induction n with
  | zero => simp [extraCost,units]
  | succ n ih =>
    rw [← Nat.add_assoc,sum_Ioc_succ_top (Nat.le_add_right _ _)]
    simp only [extraCost,units_add,units_mul,ih,hw,Nat.add_assoc]

set_option maxHeartbeats 1200000 in
theorem square_bin (G : GRH) (hj : 224 < j) (hj' : j ≤ 416)
    (hf : ∀ p ∈ F, p.Prime ∧ exp 7 < (p:ℝ) ∧ shift 32 p = j) (hW : 0 ≤ W (2*j)) :
    (∑ p ∈ F, W (2*shift 32 p)/((p:ℝ)*((p:ℝ)-1))) ≤ Lanes.val (squareFee j)*W (2*j) := by
  let t := ((↑(j-1:ℕ):ℝ)/32)
  have hprime : ∀ p ∈ F, Nat.Prime p ∧ exp (153/32) < (p:ℝ) ∧
      exp ((↑(j-1:ℕ):ℝ)/↑(32:ℕ)) < (p:ℝ) ∧ (p:ℝ) ≤ exp ((j:ℝ)/↑(32:ℕ)) := by
    intro p hp
    obtain ⟨hh,hl,he⟩ := hf p hp
    have hs := shift_le (r:=j-1) (by decide : 0 < 32) hh.pos
    refine ⟨hh,lt_trans (exp_lt_exp.mpr (by norm_num)) hl,?_,?_⟩
    · rw [←not_le,←hs,he]
      omega
    · rw [←shift_le (by decide : 0 < 32) hh.pos,he]
  have hq := SpectralChen.Intervals.Rows.Ordered.Grid.grid_bound G
    (by decide : 32 ∣ 32) (by decide) (show 32*153/32 ≤ j-1 by omega)
    (Nat.sub_le j 1) F hprime
  have hi : Ioc (j-1) j = {j} := by
    ext m
    simp only [mem_Ioc,mem_singleton]
    omega
  rw [hi,sum_singleton,extra,ite_eq_right (by omega),add_zero] at hq
  have hq' : (∑ p ∈ F, 1/((p:ℝ)-2)) ≤ Lanes.val (tick 32 j) := by
    simpa only [Lanes.val,S,Nat.cast_pow,Nat.cast_ofNat] using hq
  have hpos := (exp_pos (-t)).le
  apply le_trans _ (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hq' hpos).trans (square_fee hj hj')) hW)
  rw [sum_mul,sum_mul]
  apply sum_le_sum
  intro p hp
  obtain ⟨hpr,hl,he⟩ := hf p hp
  have hin : exp t < (p:ℝ) := by simpa [t] using (hprime p hp).2.2.1
  have hp' : (2:ℝ) < p := by linarith only [add_one_le_exp 7,hl]
  have hu : 1/(p:ℝ) ≤ exp (-t) := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (exp_pos _) hin.le
  rw [he,show W (2*j) / ((p:ℝ)*((p:ℝ)-1)) =
    (1/((p:ℝ)-1)*(1/(p:ℝ)))*W (2*j) by rw [div_mul_eq_div_div]; ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    (one_div_le_one_div_of_le (by linarith) (by linarith)) hu
      (by positivity) (div_nonneg zero_le_one (by linarith))) hW

set_option maxHeartbeats 1200000 in
theorem square_bound (G : GRH) (hb : 2 ≤ b) (hz : (b:ℝ) ≤ exp Z)
    (hj : 224 ≤ J) (hj' : J ≤ 416)
    (hs : ∀ p ∈ F, p.Prime ∧ exp Z < (p:ℝ) ∧ (p:ℝ) ≤ exp ((J:ℝ)/32))
    (hw : ∀ i, W i = 1 + Lanes.val (fetch X (k-i))) (hm : Monotone W) :
    (∑ p ∈ F, W (2*shift 32 p)/((p:ℝ)*((p:ℝ)-1))) ≤ units (squaredCost b X k J) := by
  rw [squaredCost,units_add,←sum_filter_add_sum_filter_not F (fun p => (p:ℝ) ≤ exp 7)]
  apply add_le_add
  · exact first_part true hb hz (fun p hp => by
      obtain ⟨hp,hu⟩ := mem_filter.mp hp
      exact ⟨(hs p hp).1,(hs p hp).2.1,hu⟩) hw hm
  let T := F.filter (fun p : ℕ => ¬ (p:ℝ) ≤ exp 7)
  have ht : ∀ p ∈ T, shift 32 p ∈ Ioc 224 J := by
    intro p hp
    obtain ⟨hp,hu⟩ := mem_filter.mp hp
    obtain ⟨hpr,_,hv⟩ := hs p hp
    rw [mem_Ioc,←not_le,shift_le (by decide) hpr.pos,shift_le (by decide) hpr.pos]
    norm_num
    exact ⟨not_le.mp hu,hv⟩
  rw [extra_cost _ _ _ hw,Nat.add_sub_of_le hj,←sum_fiberwise_of_maps_to ht]
  refine sum_le_sum fun j h => square_bin G (mem_Ioc.mp h).1
    ((mem_Ioc.mp h).2.trans hj') ?_ ?_
  · intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨hp,hl⟩ := mem_filter.mp hp
    exact ⟨(hs p hp).1,not_le.mp hl,he⟩
  · rw [hw]
    exact add_nonneg zero_le_one (val_nonneg _)

end SpectralChen.Lanes.Short
end
end

/- Chen.Intervals.S45.S45Run -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Tiny
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered.Grid (extra)
open SignedReflection.Reciprocal.Lower (Quote C lowerOK upperOK)
open S09 (Row)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
def prices : List Quote := [
  ⟨5411,156,1803254365,1505401419,172059505,258682,1220892215,53⟩,
  ⟨5424,156,1803254365,1505401419,172059505,250723,1254492858,53⟩,
  ⟨5440,156,1803254365,1505401419,172059505,243009,1288355972,53⟩,
  ⟨5456,156,1803254365,1505401419,172059505,235532,1322475838,53⟩,
  ⟨5472,156,1803254365,1505401419,172059505,228286,1356846873,53⟩,
  ⟨5488,156,1803254365,1505401419,172059505,221262,1391463633,53⟩,
  ⟨5504,156,1803254365,1505401419,172059505,214455,1384784224,53⟩,
  ⟨5520,156,1803254365,1505401419,172059505,207857,1419496769,53⟩,
  ⟨5536,156,1803254365,1505401419,172059505,201461,1412756214,53⟩,
  ⟨5552,156,1803254365,1505401419,172059505,195263,1406097353,53⟩,
  ⟨5568,156,1803254365,1505401419,172059505,189256,1399518453,53⟩,
  ⟨5584,156,1803254365,1505401419,172059505,183433,1434038917,53⟩,
  ⟨5600,156,1803254365,1505401419,172059505,177789,1427398806,53⟩,
  ⟨5616,156,1803254365,1505401419,172059505,172319,1420836679,53⟩,
  ⟨5632,156,1803254365,1505401419,172059505,167018,1414350919,53⟩,
  ⟨5648,156,1803254365,1505401419,172059505,161879,1448683710,53⟩,
  ⟨5664,156,1803254365,1505401419,172059505,156898,1442136748,53⟩,
  ⟨5680,156,1803254365,1505401419,172059505,152071,1435664325,53⟩,
  ⟨5696,157,1803254365,1493821431,172059505,147392,1418270607,53⟩,
  ⟨5712,157,1803254365,1493821431,172059505,142858,1452157114,53⟩,
  ⟨5728,157,1803254365,1493821431,172059505,138462,1445746288,53⟩,
  ⟨5744,158,1803254365,1472092293,172059505,134202,1418468641,53⟩,
  ⟨5760,158,1803254365,1472092293,172059505,130073,1412289210,53⟩,
  ⟨5776,158,1803254365,1472092293,172059505,126072,1445506957,53⟩,
  ⟨5792,158,1803254365,1472092293,172059505,122193,1439267884,53⟩,
  ⟨5808,158,1803254365,1472092293,172059505,118433,1433095666,53⟩,
  ⟨5824,161,1803254365,1452398124,172059505,114789,1407898249,53⟩,
  ⟨5840,162,1803254365,1443087898,172059505,111258,1431267518,53⟩,
  ⟨5856,162,1803254365,1443087898,172059505,107835,1425222897,53⟩,
  ⟨5872,162,1803254365,1443087898,172059505,104517,1419241165,53⟩,
  ⟨5888,164,1803254365,1425540345,172059505,101301,1396135534,53⟩,
  ⟨5904,164,1803254365,1425540345,172059505,98185,1427971990,53⟩,
  ⟨5920,164,1668210840,1425540345,134000077,95164,1378059998,73⟩,
  ⟨5936,165,1668210840,1417252337,134000077,92236,1364341457,73⟩,
  ⟨5952,166,1668210840,1409290262,134000077,89398,1351059690,73⟩,
  ⟨5968,167,1668210840,1401460888,134000077,86648,1375346154,73⟩,
  ⟨5984,167,1668210840,1401460888,134000077,83982,1369699957,73⟩,
  ⟨6000,167,1668210840,1401460888,134000077,81398,1364109911,73⟩,
  ⟨6016,169,1668210840,1386823950,134000077,78894,1344385963,73⟩,
  ⟨6032,169,1668210840,1386823950,134000077,76466,1375703241,73⟩,
  ⟨6048,169,1668210840,1386823950,134000077,74114,1370166709,73⟩,
  ⟨6064,170,1668210840,1372779921,134000077,71834,1350863900,73⟩,
  ⟨6080,172,1668210840,1366242888,134000077,69624,1339081426,73⟩,
  ⟨6096,172,1668210840,1366242888,134000077,67481,1369795054,73⟩,
  ⟨6112,172,1668210840,1366242888,134000077,65405,1364387133,73⟩,
  ⟨6128,172,1668210840,1366242888,134000077,63393,1359030104,73⟩,
  ⟨6144,174,1668210840,1348131682,134000077,61443,1335777847,73⟩,
  ⟨6160,175,1668210840,1342320782,134000077,59552,1360061433,73⟩,
  ⟨6176,175,1668210840,1342320782,134000077,57720,1354790685,73⟩,
  ⟨6192,176,1668210840,1331111300,134000077,55944,1338298231,73⟩,
  ⟨6208,177,1668210840,1325786866,134000077,54223,1327833826,73⟩,
  ⟨6224,178,1668210840,1320608022,134000077,52555,1352071554,73⟩,
  ⟨6240,179,1668210840,1315567544,134000077,50938,1341784097,73⟩,
  ⟨6256,179,1668210840,1315567544,134000077,49371,1336702982,73⟩,
  ⟨6272,179,1668210840,1315567544,134000077,47852,1331666893,73⟩,
  ⟨6288,180,1668210840,1301073275,134000077,46379,1345857338,73⟩,
  ⟨6304,181,1668210840,1291829348,134000077,44953,1331296411,73⟩,
  ⟨6320,182,1668210840,1287405285,134000077,43569,1321798860,73⟩,
  ⟨6336,182,1668210840,1287405285,134000077,42229,1302747161,73⟩,
  ⟨6344,182,1668210840,1287405285,134000077,42229,1316903208,73⟩,
  ⟨6352,182,1668210840,1287405285,134000077,40930,1331100180,73⟩,
  ⟨6360,182,1668210840,1287405285,134000077,40930,1312049557,73⟩,
  ⟨6368,184,1668210840,1274959210,134000077,39671,1313377987,73⟩,
  ⟨6376,184,1668210840,1274959210,134000077,39671,1294599442,73⟩,
  ⟨6384,185,1668210840,1270924538,134000077,38450,1304424555,73⟩,
  ⟨6392,185,1668210840,1270924538,134000077,38450,1318386355,73⟩,
  ⟨6400,182,1505398419,1287405285,76350943,37267,1235390651,127⟩,
  ⟨6416,184,1505398419,1274959210,76350943,36120,1218951023,127⟩,
  ⟨6432,185,1505398419,1270924538,76350943,35009,1243348623,127⟩,
  ⟨6448,186,1505398419,1267073260,76350943,33932,1235055964,127⟩,
  ⟨6464,187,1505398419,1263302217,76350943,32888,1226906311,127⟩,
  ⟨6480,187,1505398419,1263302217,76350943,31876,1222469418,127⟩,
  ⟨6496,188,1505398419,1252463121,76350943,30896,1239728850,127⟩,
  ⟨6512,188,1505398419,1252463121,76350943,29945,1235274936,127⟩,
  ⟨6528,189,1505398419,1245552165,76350943,29024,1224065529,127⟩,
  ⟨6544,190,1505398419,1242203914,76350943,28131,1248290290,127⟩,
  ⟨6560,190,1505398419,1242203914,76350943,27265,1243854668,127⟩,
  ⟨6576,191,1505398419,1232489714,76350943,26426,1229761869,127⟩,
  ⟨6592,192,1505398419,1226303937,76350943,25613,1219280563,127⟩,
  ⟨6608,193,1505398419,1223298297,76350943,24825,1243293787,127⟩,
  ⟨6624,193,1505398419,1223298297,76350943,24062,1238942414,127⟩,
  ⟨6640,194,1505398419,1217466113,76350943,23321,1228738942,127⟩,
  ⟨6656,194,1505398419,1217466113,76350943,22604,1211147181,127⟩,
  ⟨6664,195,1505398419,1206321026,76350943,22604,1213266428,127⟩,
  ⟨6672,195,1505398419,1206321026,76350943,22604,1226513320,127⟩,
  ⟨6680,195,1505398419,1206321026,76350943,22604,1209074867,127⟩,
  ⟨6688,196,1505398419,1200988821,76350943,22604,1216877022,127⟩,
  ⟨6696,196,1505398419,1200988821,76350943,22604,1230063340,127⟩,
  ⟨6704,196,1505398419,1200988821,76350943,22604,1212694539,127⟩,
  ⟨6712,197,1505398419,1193218042,76350943,22604,1217907688,127⟩,
  ⟨6720,197,1505398419,1193218042,76350943,22604,1231006454,127⟩,
  ⟨6728,198,1505398419,1190721776,76350943,22604,1211203711,127⟩,
  ⟨6736,198,1505398419,1190721776,76350943,22604,1224234031,127⟩,
  ⟨6744,198,1505398419,1190721776,76350943,22604,1237302945,127⟩,
  ⟨6752,198,1505398419,1190721776,76350943,22604,1220068678,127⟩,
  ⟨6760,199,1505398419,1183465485,76350943,22604,1225582226,127⟩,
  ⟨6768,199,1505398419,1183465485,76350943,22604,1208524703,127⟩,
  ⟨6776,200,1505398419,1178782980,76350943,22604,1216600332,127⟩,
  ⟨6784,201,1505398419,1174262238,76350943,22604,1224780108,127⟩,
  ⟨6792,201,1505398419,1174262238,76350943,22604,1207848388,127⟩,
  ⟨6800,202,1505398419,1169941007,76350943,22604,1216162173,127⟩,
  ⟨6808,202,1505398419,1169941007,76350943,22604,1228957819,127⟩,
  ⟨6816,202,1505398419,1169941007,76350943,22604,1212081841,127⟩,
  ⟨6824,203,1505398419,1165758804,76350943,22604,1220459565,127⟩,
  ⟨6832,203,1505398419,1165758804,76350943,22604,1233206642,127⟩,
  ⟨6840,203,1505398419,1165758804,76350943,22604,1216384697,127⟩,
  ⟨6848,204,1505398419,1159648057,76350943,22604,1222649891,127⟩,
  ⟨6856,204,1505398419,1159648057,76350943,22604,1205984727,127⟩,
  ⟨6864,204,1505398419,1159648057,76350943,22604,1218587352,127⟩,
  ⟨6872,204,1505398419,1159648057,76350943,22604,1231225840,127⟩,
  ⟨6880,205,1505398419,1151858031,76350943,22604,1206395473,127⟩,
  ⟨6888,205,1505398419,1151858031,76350943,22604,1218910813,127⟩,
  ⟨6896,205,1505398419,1151858031,76350943,22604,1231461396,127⟩,
  ⟨6904,206,1505398419,1144359798,76350943,22604,1206987243,127⟩,
  ⟨6912,206,1505398419,1144359798,76350943,22604,1219418307,127⟩,
  ⟨6920,206,1505398419,1144359798,76350943,22604,1231884012,127⟩,
  ⟨6928,207,1505398419,1138981260,76350943,22604,1209707987,127⟩,
  ⟨6936,207,1505398419,1138981260,76350943,22604,1222077641,127⟩,
  ⟨6944,207,1505398419,1138981260,76350943,22604,1234481409,127⟩,
  ⟨6952,207,1505398419,1138981260,76350943,22604,1218089780,127⟩,
  ⟨6960,208,1505398419,1132030504,76350943,22604,1222947270,127⟩,
  ⟨6968,208,1505398419,1132030504,76350943,22604,1206720802,127⟩,
  ⟨6976,209,1505398419,1127018891,76350943,22604,1213578468,127⟩,
  ⟨6984,209,1505398419,1127018891,76350943,22604,1225811749,127⟩,
  ⟨6992,210,1505398419,1123777844,76350943,22604,1206172924,127⟩,
  ⟨7000,210,1505398419,1123777844,76350943,22604,1218334639,127⟩,
  ⟨7008,210,1505398419,1123777844,76350943,22604,1230529252,127⟩,
  ⟨7016,211,1505398419,1119084094,76350943,22604,1209338012,127⟩,
  ⟨7024,211,1505398419,1119084094,76350943,22604,1221445626,127⟩,
  ⟨7032,211,1505398419,1119084094,76350943,22604,1233585658,127⟩,
  ⟨7040,212,1505398419,1113050854,76350943,22604,1210965045,127⟩,
  ⟨7048,212,1505398419,1113050854,76350943,22604,1223003924,127⟩,
  ⟨7056,212,1505398419,1113050854,76350943,22604,1207096477,127⟩,
  ⟨7064,212,1505398419,1113050854,76350943,22604,1219099872,127⟩,
  ⟨7072,213,1505398419,1107234410,76350943,22604,1224701605,127⟩,
  ⟨7080,213,1505398419,1107234410,76350943,22604,1208872269,127⟩,
  ⟨7088,214,1505398419,1104436493,76350943,22604,1217724574,127⟩,
  ⟨7096,214,1505398419,1104436493,76350943,22604,1229662907,127⟩,
  ⟨7104,214,1505398419,1104436493,76350943,22604,1213868789,127⟩,
  ⟨7112,215,1505398419,1097695089,76350943,22604,1218290207,127⟩,
  ⟨7120,215,1505398419,1097695089,76350943,22604,1230151762,127⟩,
  ⟨7128,215,1505398419,1097695089,76350943,22604,1214449514,127⟩,
  ⟨7136,216,1505398419,1093775779,76350943,22604,1221898146,127⟩,
  ⟨7144,216,1505398419,1093775779,76350943,22604,1233713299,127⟩,
  ⟨7152,216,1505398419,1093775779,76350943,22604,1218062811,127⟩,
  ⟨7160,217,1505398419,1087477368,76350943,22604,1222761784,127⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
def ticket (r : Row) := (prices.find? (fun t => t.lo == r.lo)).getD default
set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
def idx (r : Row) :=
  if r.lo < 5440 then 0 else if r.lo < 5504 then 1 else
  if r.lo < 5632 then 2 else if r.lo < 5760 then 3 else
  if r.lo < 5920 then 4 else if r.lo < 6144 then 5 else
  if r.lo < 6400 then 6 else if r.lo < 6784 then 7 else 8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
def group (i : ℕ) := SpectralChen.Resolvent.Finite.Lower.groups i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
def count (i : ℕ) := SpectralChen.Resolvent.Finite.Lower.count i
set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
def degree : ℕ := 3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
def last (r : Row) (z : OpeningGroup) := min 416 (r.k z/2)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
def shape (r : Row) (z : OpeningGroup) (a : ℕ) (t : Quote) :=
  decide (42*128 ≤ r.lo ∧ r.hi ≤ 56*128 ∧ 512 ≤ r.iz ∧ 10*r.iz ≤ r.lo ∧
    32*r.hi ≤ 100*r.iy ∧ 2*(r.iy+r.iz) ≤ r.lo ∧ r.hi ≤ r.iz+3*r.iy ∧
    z.K = 32 ∧ z.d = 256 ∧ r.hi ≤ 128*z.H ∧ 256*z.G + r.hi*2*z.d ≤ (r.lo+4*r.iy)*z.d ∧
    156 ≤ t.j ∧ r.iz ≤ 4*t.j ∧ 20*t.j ≤ r.lo ∧ r.k z < z.n ∧
    256*r.k z ≤ r.lo*z.K ∧ 128*r.lower z = r.iz*z.K ∧ 128*r.upper z = r.iy*z.K ∧
    r.iz = (r.iz/4)*4 ∧ 224 < r.upper z ∧ r.upper z ≤ r.k z ∧ 336 ≤ last r z ∧
    last r z ≤ r.upper z ∧ r.iz ≤ 7*128 ∧
    ((r.iz=520 ∧ a=15) ∨ (r.iz=552 ∧ a=20) ∨ (r.iz=624 ∧ a=29)) ∧
    2 ≤ t.g ∧ t.g*prec ≤ lower r.iz 128 ∧
    0 < t.v ∧ 6*128*C ≤ r.lo*t.v ∧ C*prec ≤ t.e*lower r.iz 128 ∧
    C*prec ≤ t.f*lower (last r z) 32 ∧ r.s ≤ z.W ∧ z.m ≤ r.m ∧
    (10*C+11*t.e)*t.w*r.m ≤ 10*t.r*t.v*S)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
def certify (r : Row) :=
  let t := ticket r
  decide (idx r < 9) && shape r (group (idx r)) (count (idx r)) t &&
    lowerOK (r.iz/4) t.v && upperOK t.j t.w

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
theorem checked : S45.rows.all certify = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
def ordinary (r : Row) (z : OpeningGroup) (a : ℕ) (mark : Bool) :=
  if a = 29 then SpectralChen.Resolvent.Finite.Lower.terminal z false mark a degree (r.lower z)
  else SpectralChen.Resolvent.Finite.Lower.initial z false mark a

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
def passes (r : Row) (z : OpeningGroup) (a : ℕ) :=
  if a = 29 then
    SpectralChen.Resolvent.Finite.Lower.accept z false true a degree (r.lower z) &&
    SpectralChen.Resolvent.Finite.Lower.accept z false false a degree (r.lower z) &&
    pays (extra z.K (r.lower z))
  else true

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
def minus (r : Row) (z : OpeningGroup) (a : ℕ) :=
  fetch (ordinary r z a false).d (r.k z)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
def partner (r : Row) (z : OpeningGroup) (t : Quote) :=
  fetch (SpectralChen.Resolvent.Finite.Lower.terminal z true false 29 degree t.j).u (r.k z)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
def marks (r : Row) (z : OpeningGroup) (t : Quote) (a : ℕ) :=
  let x := (ordinary r z a true).u
  Short.markedCost t.g x (r.k z) (r.upper z) +
    2*Short.squaredCost t.g x (r.k z) (last r z)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
def budget (t : Quote) (b D X A : ℕ) :=
  decide (5*t.r*(S+A) ≤ 2*S*C ∧
    1000*((2*D*S+X)*(50*128*t.v*C) +
      128*t.v*S*(100*t.r*(S+A)) + 15*b*t.f*S^2*C) ≤ 999*(100*128*t.v*C*S^2))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
def checkAt (z : OpeningGroup) (a : ℕ) (r : Row) :=
  let t := ticket r
  passes r z a && SpectralChen.Resolvent.Finite.Lower.accept z true false 29 degree t.j &&
    pays (extra z.K t.j) && antiCheck z.n (ordinary r z a true) &&
    budget t r.hi (minus r z a) (marks r z t a) (partner r z t)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
def validAt (i : ℕ) :=
  S45.rows.all fun r => !(idx r == i) || checkAt (group i) (count i) r

end SignedReflection.Reciprocal.Tiny
end
end

/- Chen.Intervals.S45.S45Check -/
section
namespace SignedReflection.Reciprocal.Tiny

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem cert0 : validAt 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem cert1 : validAt 1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem cert2 : validAt 2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem cert3 : validAt 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem cert4 : validAt 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem cert5 : validAt 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem cert6 : validAt 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem cert7 : validAt 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem cert8 : validAt 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem replayed (i : ℕ) (hi : i < 9) : validAt i = true := by
  interval_cases i
  · exact cert0
  · exact cert1
  · exact cert2
  · exact cert3
  · exact cert4
  · exact cert5
  · exact cert6
  · exact cert7
  · exact cert8

end SignedReflection.Reciprocal.Tiny
end

/- Chen.Intervals.S45.S45Geometry -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Tiny
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Quadratic
open Real Finset SpectralChen.Resolvent.Finite.Corrections SignedReflection.Targets
open SignedReflection.Reciprocal.Clock
open SpectralChen.Resolvent SpectralChen.Resolvent.Finite
variable {N : ℕ} {Z Y U X D V₀ b : ℝ}

theorem v_le_V_low {r : ℝ} (hr : 4 ≤ r) (N : ℕ) : v (P r ++ seven) ≤ V N (exp r) := by
  rw [v_eq_W,W,V]
  refine prod_le_prod_of_subset_of_le_one₀ ?_ ?_ ?_
  · intro p hp
    obtain ⟨h,h₁,h₂,-⟩ := mem_filter.mp hp
    exact List.mem_toFinset.mpr ((SpectralChen.Resolvent.Finite.Lower.mem_P_low hr).mpr ⟨h₁,h₂,
      (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp h))).trans
        (Nat.floor_le (exp_pos _).le)⟩)
  · intro p hp
    have h := ((SpectralChen.Resolvent.Finite.Lower.mem_P_low hr).mp (List.mem_toFinset.mp hp)).2.1
    exact sub_nonneg.mpr (g_pos h).2.le
  · intro p hp _
    have h := ((SpectralChen.Resolvent.Finite.Lower.mem_P_low hr).mp (List.mem_toFinset.mp hp)).2.1
    exact sub_le_self _ (g_pos h).1.le

structure Shape (N : ℕ) (Z Y : ℝ) : Prop where
  hn : 4 ≤ N
  low : 42 ≤ log N
  high : log N ≤ 56
  zmin : 4 ≤ Z
  zmax : Z ≤ log N/10
  ymin : 0.32 * log N ≤ Y
  sum : Y+Z ≤ log N/2
  mass : 6 ≤ log N * v (P Z ++ seven)

namespace Shape
variable (h : Shape N Z Y)
include h

theorem unit : 6 ≤ log N * V N (exp Z) :=
  h.mass.trans (mul_le_mul_of_nonneg_left (v_le_V_low h.zmin N)
    (log_natCast_nonneg N))

theorem endpoint :
    √N*log N ≤ 0.000004 * B .first N (exp Z) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by have := h.hn; omega)
  have hl := h.low
  have hL : 0 < log N := by linarith
  have hs : 1000000000 ≤ √N := by
    have ht := log_bound (a:=21) (b:=1) (x:=1000000000)
      (by decide) (by decide) (by decide +kernel)
    norm_num at ht
    rw [←log_le_log_iff (by norm_num) (by positivity),log_sqrt hn.le]
    linarith
  have hs' : (log N)^2 ≤ 56^2 := pow_le_pow_left₀ hL.le h.high _
  have hc : log N ≤ 0.000004 * √N * V N (exp Z) / 6 := by
    apply le_of_mul_le_mul_right _ hL
    linarith only [mul_le_mul_of_nonneg_left h.unit (sqrt_nonneg N),hs,hs']
  have hb := mul_le_mul_of_nonneg_left hc (sqrt_nonneg N)
  rw [show √N * (0.000004 * √N * V N (exp Z) / 6) =
      0.000004 * ((√N * √N) * V N (exp Z) / 6) by ring,
      mul_self_sqrt hn.le] at hb
  exact hb

theorem sizes :
    53 ≤ exp Z ∧ exp Z ≤ exp (Y/2) ∧ exp (Y/2) ≤ exp Y ∧ exp Y ≤ N ∧
      (exp Y + 1)*(exp Z + 1) ≤ 4*√N := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by have := h.hn; omega)
  have hz := h.zmin
  have h₁ : 53 ≤ exp Z := by
    have h₀ := log_bound (a:=4) (b:=1) (x:=53) (by decide) (by decide) (by decide +kernel)
    norm_num at h₀
    exact (log_le_iff_le_exp (by norm_num : (0:ℝ)<53)).mp (by linarith)
  have h₂ : exp Z ≤ exp (Y/2) := exp_le_exp.mpr (by linarith only [h.zmax,h.ymin,h.low])
  have h₃ : exp (Y/2) ≤ exp Y := exp_le_exp.mpr (by linarith only [h.ymin,h.low])
  have h₄ : exp Y ≤ N := (exp_le_exp.mpr
    (show Y ≤ log N by linarith only [h.sum,h.low,hz])).trans_eq (exp_log hn)
  refine ⟨h₁,h₂,h₃,h₄,?_⟩
  have hh : exp Y * exp Z ≤ √N := by
    rw [←exp_add,←log_le_log_iff (by positivity) (by positivity),log_exp,log_sqrt hn.le]
    exact h.sum
  have hv := mul_le_mul (show exp Y+1 ≤ 2*exp Y by linarith)
    (show exp Z+1 ≤ 2*exp Z by linarith) (by positivity) (by positivity)
  linarith only [hv,hh]

theorem unmarked
    (hd : B .first N (exp Z) * (1-D) ≤ starred N (exp Z) 1) :
    B .first N (exp Z) * (1-D-0.00002) ≤ S .first N (exp Z) 1 := by
  have hn : 0 < N := by have := h.hn; omega
  have hu := unmarked_le_row hn h.sizes.1
  have h₁ : 1 ≤ √N := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hf : (⌊√N⌋₊ : ℝ)+2 ≤ 4 * √N := by
    linarith only [h₁,Nat.floor_le (sqrt_nonneg (N:ℝ))]
  have ht := mul_le_mul_of_nonneg_right hf (log_natCast_nonneg N)
  linarith only [hu,ht,h.endpoint,hd,B_pos h.hn .first (exp Z)]

end Shape

end SignedReflection.Reciprocal.Tiny
end
end

/- Chen.Intervals.S45.S45Bounds -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Tiny
open SpectralChen.Lanes SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered.Grid (extra)
open SignedReflection.Reciprocal.Lower (Quote C lowerOK upperOK norm norm_exp norm_nn scale_pos norm_pos priceLo priceHi)
open S09 (Row)
open Clock (P)
open Real SignedReflection.Targets

set_option maxHeartbeats 1800000 in
structure Place (r : Row) (z : OpeningGroup) (a : ℕ) (t : Quote) : Prop where
  low : 42*128 ≤ r.lo
  high : r.hi ≤ 56*128
  zmin : 512 ≤ r.iz
  zmax : 10*r.iz ≤ r.lo
  ymin : 32*r.hi ≤ 100*r.iy
  sum : 2*(r.iy+r.iz) ≤ r.lo
  cover : r.hi ≤ r.iz+3*r.iy
  grid : z.K = 32
  den : z.d = 256
  hi : r.hi ≤ 128*z.H
  gap : 256*z.G + r.hi*2*z.d ≤ (r.lo+4*r.iy)*z.d
  jmin : 156 ≤ t.j
  refl : r.iz ≤ 4*t.j
  time : 20*t.j ≤ r.lo
  fits : r.k z < z.n
  k : 256*r.k z ≤ r.lo*z.K
  i : 128*r.lower z = r.iz*z.K
  j : 128*r.upper z = r.iy*z.K
  cut : r.iz = r.iz/4*4
  band : 224 < r.upper z
  top : r.upper z ≤ r.k z
  start : 336 ≤ last r z
  stop : last r z ≤ r.upper z
  small : r.iz ≤ 7*128
  branch : (r.iz=520 ∧ a=15) ∨ (r.iz=552 ∧ a=20) ∨ (r.iz=624 ∧ a=29)
  two : 2 ≤ t.g
  prime : t.g*prec ≤ lower r.iz 128
  pos : 0 < t.v
  density : 6*128*C ≤ r.lo*t.v
  decay : C*prec ≤ t.e*lower r.iz 128
  tail : C*prec ≤ t.f*lower (last r z) 32
  weight : r.s ≤ z.W
  mass : z.m ≤ r.m
  ratio_ok : (10*C+11*t.e)*t.w*r.m ≤ 10*t.r*t.v*S
  loOK : lowerOK (r.iz/4) t.v = true
  hiOK : upperOK t.j t.w = true

variable {t : Quote} {z : OpeningGroup} {r : Row} {a b D X A N : ℕ}

set_option maxHeartbeats 1800000 in
structure Notes (r : Row) (z : OpeningGroup) (a : ℕ) (t : Quote) : Prop extends Place r z a t where
  valid : SpectralChen.Resolvent.Finite.Lower.valid z = true
  cert : SpectralChen.Resolvent.Finite.Lower.certificate z a = true
  first : passes r z a = true
  product : SpectralChen.Resolvent.Finite.Lower.accept z true false 29 degree t.j = true
  paid : pays (extra z.K t.j) = true
  anti : antiCheck z.n (ordinary r z a true) = true
  money : budget t r.hi (minus r z a) (marks r z t a) (partner r z t) = true

set_option maxHeartbeats 1800000 in
theorem notes (hr : r ∈ S45.rows) :
    Notes r (group (idx r)) (count (idx r)) (ticket r) := by
  have ht := List.all_eq_true.mp checked r hr
  simp only [certify,Bool.and_eq_true,decide_eq_true_eq,shape] at ht
  obtain ⟨⟨⟨hi,s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33⟩,h₁⟩,h₂⟩ := ht
  have hp := List.all_eq_true.mp (replayed _ hi) r hr
  simp only [beq_self_eq_true,Bool.not_true,Bool.false_or] at hp
  unfold checkAt at hp
  simp only [Bool.and_eq_true] at hp
  exact ⟨⟨s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,h₁,h₂⟩,
    SpectralChen.Resolvent.Finite.Lower.all_valid _ hi,
    SpectralChen.Resolvent.Finite.Lower.all_checked _ hi,
    hp.1.1.1.1,hp.1.1.1.2,hp.1.1.2,hp.1.2,hp.2⟩

namespace Place
variable (p : Place r z a t)
include p

set_option maxHeartbeats 1800000 in
theorem Z_eq : (r.iz:ℝ)/128 = (↑(r.iz/4:ℕ):ℝ)/32 := by
  have h : (r.iz:ℝ) = ↑(r.iz/4:ℕ)*4 := by exact_mod_cast p.cut
  linarith

set_option maxHeartbeats 1800000 in
theorem boundLo (G : GRH) : norm t.v ≤ v (P ((r.iz:ℝ)/128) ++ seven) := by
  rw [p.Z_eq]
  exact priceLo G (by have := p.zmin; omega) p.loOK

set_option maxHeartbeats 1800000 in
theorem boundHi (G : GRH) : v (P ((t.j:ℝ)/32) ++ seven) ≤ norm t.w :=
  priceHi G (by have := p.refl; have := p.zmin; omega) p.hiOK

set_option maxHeartbeats 1800000 in
theorem costExp : exp (-((r.iz:ℝ)/128)) ≤ norm t.e := by
  simpa using norm_exp (by decide : 0 < 128) p.decay

set_option maxHeartbeats 1800000 in
theorem shape_of (G : GRH) (hn : 4 ≤ N) (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128) :
    Shape N (r.iz/128) (r.iy/128) := by
  have h₁ : (42:ℝ)*128 ≤ r.lo := by exact_mod_cast p.low
  have h₂ : (r.hi:ℝ) ≤ 56*128 := by exact_mod_cast p.high
  have h₃ : (512:ℝ) ≤ r.iz := by exact_mod_cast p.zmin
  have h₄ : (10:ℝ)*r.iz ≤ r.lo := by exact_mod_cast p.zmax
  have h₅ : (32:ℝ)*r.hi ≤ 100*r.iy := by exact_mod_cast p.ymin
  have h₆ : (2:ℝ)*(r.iy+r.iz) ≤ r.lo := by exact_mod_cast p.sum
  refine ⟨hn,by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,?_⟩
  apply le_trans _ (mul_le_mul ha (p.boundLo G) (norm_nn _) (log_natCast_nonneg N))
  have ht : (6:ℝ)*128*C ≤ r.lo*t.v := by exact_mod_cast p.density
  have hC := SignedReflection.Reciprocal.Lower.scale_pos
  unfold SignedReflection.Reciprocal.Lower.norm
  field_simp
  linarith only [ht]

end Place
set_option maxHeartbeats 1800000 in
theorem cap (p : budget t b D X A = true) :
    norm t.r * (1+val A) ≤ 0.4 := by
  unfold budget at p
  have h' : (5:ℝ)*t.r*(S+(A:ℝ)) ≤ 2*S*C := by exact_mod_cast (of_decide_eq_true p).1
  have hS := SpectralChen.Lanes.positive
  have hC := SignedReflection.Reciprocal.Lower.scale_pos
  unfold SignedReflection.Reciprocal.Lower.norm val
  field_simp
  linarith only [h']

set_option maxHeartbeats 1800000 in
theorem ticket_budget (hp : 0 < t.v) (p : budget t b D X A = true) :
    val D + units X / 2 + 1.5*((b:ℝ)/128)/norm t.v*(0.1*norm t.f)
    + norm t.r*(1+val A) ≤ 0.999 := by
  have hC := SignedReflection.Reciprocal.Lower.scale_pos
  have hS := SpectralChen.Lanes.positive
  have hV : 0 < (t.v:ℝ) := by positivity
  unfold budget at p
  have h' := (of_decide_eq_true p).2
  have hc : (1000:ℝ)*((2*D*S+X)*(50*128*t.v*C) +
      128*t.v*S*(100*t.r*(S+(A:ℝ))) +
      15*b*t.f*(S:ℝ)^2*C) ≤ 999*(100*128*t.v*C*(S:ℝ)^2) := by
    exact_mod_cast h'
  unfold val units SignedReflection.Reciprocal.Lower.norm
  field_simp
  linarith only [hc]

end SignedReflection.Reciprocal.Tiny
end
end

/- Chen.Intervals.S45.S45Read -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Tiny
open SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Resolvent.Finite.Lower (mem_P_low segment15 segment20 small_initial marked_initial prime_initial)
open SpectralChen.Intervals.Rows (B B_pos V)
open SpectralChen.Intervals.Rows.Quadratic (starred activeBand)
open SpectralChen.Lanes SpectralChen.SignedStep
open SignedReflection.Packets.FinitePrime
open SignedReflection.Reciprocal.Lower (Quote norm)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open S09 (Row)
open Real Finset SignedReflection.Targets

namespace Shape
variable {N q b : ℕ} {Z Y : ℝ} (h : Shape N Z Y)
include h

set_option maxHeartbeats 1500000 in
theorem base (hq : 0 < q) (hu : N.Coprime q) (hb : b ∣ q)
    (hv : ∀ p, Nat.Prime p → p ∣ q → p = b)
    (hc : ∀ p ∈ P Z ++ seven, q.Coprime p) : Base N q b (exp Z) (P Z) :=
  ⟨by have := h.hn; omega, by linarith only [h.low],
    exp_le_exp.mpr h.zmax,P_seven_nodup _,fun _ => mem_P_low h.zmin,
    hq,hu,hb,hv,hc⟩

set_option maxHeartbeats 1500000 in
theorem base_one : Base N 1 1 (exp Z) (P Z) := by
  apply h.base (by decide) (by simp) (by decide)
  · exact fun p hp hd => False.elim (hp.not_dvd_one hd)
  · simp

set_option maxHeartbeats 1500000 in
theorem base_power {u : ℝ} (hq : q ∈ activeBand N (exp Z) u)
    {e : ℕ} (he : 0 < e) : Base N (q^e) q (exp Z) (P Z) := by
  obtain ⟨hq',hu⟩ := mem_filter.mp hq
  obtain ⟨_,hp,hs⟩ := mem_filter.mp (mem_filter.mp hq').1
  apply h.base (pow_pos hp.pos e) ((hp.coprime_iff_not_dvd.mpr hu).symm.pow_right _)
    (dvd_pow_self _ he.ne')
  · exact fun p hpr hd => (Nat.prime_dvd_prime_iff_eq hpr hp).mp (hpr.dvd_of_dvd_pow hd)
  · intro p hm
    obtain ⟨hpr,_,hle⟩ := (mem_P_low h.zmin).mp hm
    apply Nat.Coprime.pow_left
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have hqp := (Nat.prime_dvd_prime_iff_eq hp hpr).mp hd
    exact (hle.trans_lt hs).ne (congrArg Nat.cast hqp.symm)

end Shape

variable {N q b a l : ℕ} {z : OpeningGroup} {r : Row} {t : Quote}

set_option maxHeartbeats 1500000 in
def level (r : Row) (z : OpeningGroup) (a j : ℕ) :=
  1+val (fetch (ordinary r z a true).u (r.k z-j))

namespace Notes
variable (p : Notes r z a t)
include p

set_option maxHeartbeats 1500000 in
theorem cutoff : r.iz/128 = (r.lower z:ℝ)/z.K := by
  rw [div_eq_div_iff (by norm_num) (by rw [p.grid]; norm_num),mul_comm (r.lower z:ℝ)]
  exact_mod_cast p.i.symm

set_option maxHeartbeats 1500000 in
theorem top_eq : r.iy/128 = (r.upper z:ℝ)/32 := by
  have hh := p.j
  rw [p.grid] at hh
  rw [div_eq_div_iff (by norm_num) (by norm_num),mul_comm (r.upper z:ℝ)]
  exact_mod_cast hh.symm

set_option maxHeartbeats 1500000 in
theorem rate (G : GRH) : norm t.v ≤ V N (exp (r.iz/128)) := by
  have hh : (512:ℝ) ≤ r.iz := by exact_mod_cast p.zmin
  exact (p.toPlace.boundLo G).trans (v_le_V_low (by linarith) _)

set_option maxHeartbeats 1500000 in
theorem start_reads (G : GRH) (hn : 4 ≤ N) (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128)
    (base : Base N q b (exp (r.iz/128)) (P (r.iz/128))) (mark : Bool)
    (hm : mark = true → 3 ≤ log q) :
    Covers (data N q (exp (r.iz/128)) 0 (P (r.iz/128))) 1 ((r.k z:ℝ)/z.K) (1/z.K)
      [] (P (r.iz/128) ++ seven) (view z.n 1.0005 (ordinary r z a mark)) := by
  have h := p.toPlace.shape_of G hn ha hb
  have ht : (r.k z:ℝ)/z.K ≤ log N/2 := by
    have hk := p.k
    rw [p.grid] at hk ⊢
    have hh : (256:ℝ)*r.k z ≤ r.lo*32 := by exact_mod_cast hk
    norm_num
    linarith only [ha,hh]
  have hh : log N ≤ z.H := by
    have hhi : (r.hi:ℝ) ≤ 128*z.H := by exact_mod_cast p.hi
    linarith only [hb,hhi]
  by_cases he : a = 29
  · subst a
    have hz : 4.875 ≤ (r.iz:ℝ)/128 := by
      rw [show r.iz = 624 by have := p.branch; omega]
      norm_num
    have hp := p.first
    simp only [passes,ite_true,Bool.and_eq_true] at hp
    have hgood : SpectralChen.Resolvent.Finite.Lower.accept z false mark 29 degree
        (r.lower z) = true := by
      cases mark
      · exact hp.1.2
      · exact hp.1.1
    have hc := finite_prime_cap (key:=0) base.hn base.positive
      (by linarith only [base.low]) base.nodup base.cover base.clear h.mass
    have hi : Covers (data N q (exp (r.iz/128)) 0 (P (r.iz/128))) 1 ((r.k z:ℝ)/z.K)
        (1/z.K) (outerList (r.iz/128)) opening
        (view z.n 1.0005 (SpectralChen.Resolvent.Finite.Lower.initial z false mark 29)) := by
      cases mark
      · exact prime_initial p.valid p.cert base G ht hh (split_base hz) h.mass
      · exact marked_initial p.valid p.cert base G (hm rfl) ht hh (split_base hz) h.mass
    exact SpectralChen.Resolvent.Finite.Lower.transfer G p.valid p.cert
      (SpectralChen.Resolvent.Finite.Lower.prime_ok p.cert mark)
      (by rw [p.grid]) hz p.cutoff (by linarith only [ht,hh]) hgood le_rfl hp.2 (by norm_num)
      hi hc.cap_bound
  · have he' : P (r.iz/128) ++ seven = SpectralChen.Resolvent.Finite.Lower.segment a := by
      rcases p.branch with ⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨_,h₂⟩
      · rw [h₁,h₂,show ((520:ℕ):ℝ)/128 = 65/16 by norm_num]
        exact segment15
      · rw [h₁,h₂,show ((552:ℕ):ℝ)/128 = 69/16 by norm_num]
        exact segment20
      · exact (he h₂).elim
    rw [ordinary,ite_eq_right he]
    exact small_initial p.valid p.cert base G ht hh he' h.mass mark hm

set_option maxHeartbeats 1500000 in
theorem minimum (G : GRH) (hn : 4 ≤ N) (he : Even N) (ha : r.lo/128 ≤ log N)
    (hb : log N ≤ r.hi/128) :
    B .first N (exp (r.iz/128)) * (1-val (minus r z a)-0.00002) ≤
      SpectralChen.Intervals.Rows.S .first N (exp (r.iz/128)) 1 := by
  have h := p.toPlace.shape_of G hn ha hb
  have base := h.base_one
  have hc := p.start_reads G hn ha hb base false (by simp)
  have hi := (prime_reading (k:=r.k z) hn he base.positive base.nodup base.cover
    hc (by rw [←div_eq_mul_one_div]; simp)).1
  rw [view_at _ _ p.fits,Nat.totient_one,Nat.cast_one,div_one] at hi
  apply h.unmarked
  rw [minus,fetch_lane]
  exact le_trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (min_le_right _ _) _) (B_pos hn _ _).le) hi

set_option maxHeartbeats 1500000 in
theorem upper (G : GRH) (hn : 4 ≤ N) (he : Even N)
    (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128)
    (base : Base N q b (exp (r.iz/128)) (P (r.iz/128)))
    (h3 : 3 ≤ log q) (hq : log q ≤ l*(1/(32:ℝ))) (hl : l ≤ r.k z) :
    starred N (exp (r.iz/128)) q ≤ B .first N (exp (r.iz/128)) * level r z a l / q.totient := by
  have hc := p.start_reads G hn ha hb base true (fun _ => h3)
  have ht : (↑(r.k z-l:ℕ):ℝ)*(1/(z.K:ℝ)) ≤ (r.k z:ℝ)/z.K - log q := by
    rw [p.grid,Nat.cast_sub hl,Nat.cast_ofNat]
    linarith only [hq]
  have h := (prime_reading hn he base.positive base.nodup base.cover hc ht).2
  rw [view_at _ _ ((Nat.sub_le _ _).trans_lt p.fits)] at h
  rw [level,fetch_lane]
  exact h

set_option maxHeartbeats 1500000 in
theorem mono : Monotone (level r z a) := by
  intro x y hxy
  have hh := (anti_spec (by norm_num : (0:ℝ) ≤ 1.0005) p.anti
    (Nat.sub_le_sub_left hxy (r.k z))).1
  rw [view_at _ _ ((Nat.sub_le _ y).trans_lt p.fits),
    view_at _ _ ((Nat.sub_le _ x).trans_lt p.fits)] at hh
  rw [level,level,fetch_lane,fetch_lane]
  exact add_le_add le_rfl hh

end Notes

end SignedReflection.Reciprocal.Tiny
end
end

/- Chen.Intervals.S45.S45Marks -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Tiny
open SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Resolvent.Finite.Lower (mem_P_low segment15 segment20 small_initial marked_initial prime_initial)
open SpectralChen.Intervals.Rows (B B_pos V)
open SpectralChen.Intervals.Rows.Quadratic (starred activeBand)
open SpectralChen.Lanes SpectralChen.SignedStep
open SignedReflection.Packets.FinitePrime
open SignedReflection.Reciprocal.Lower (Quote norm)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open S09 (Row)
open Real Finset SignedReflection.Targets

open SpectralChen.Intervals.Rows (band outer)
open SignedReflection.Reciprocal.Lower (norm_exp norm_pos)
variable {N a q : ℕ} {z : OpeningGroup} {r : Row} {t : Quote}

set_option maxHeartbeats 1500000 in
theorem level_ge (r : Row) (z : OpeningGroup) (a j : ℕ) : 1 ≤ level r z a j :=
  le_add_of_nonneg_right (val_nonneg _)

namespace Notes
variable (p : Notes r z a t)
include p

set_option maxHeartbeats 1500000 in
theorem bound_g : (t.g:ℝ) ≤ exp (r.iz/128) := by
  have hh := log_bound (by have := p.two; omega : 0 < t.g) (by decide : 0 < 128) p.prime
  exact (log_le_iff_le_exp (by exact_mod_cast (show 0 < t.g by have := p.two; omega))).mp
    (by simpa using hh)

set_option maxHeartbeats 1500000 in
theorem total (G : GRH) (hn : 4 ≤ N) (he : Even N)
    (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128) :
    (∑ q ∈ activeBand N (exp (r.iz/128)) (exp (r.iy/128)), starred N (exp (r.iz/128)) q) +
      B .first N (exp (r.iz/128)) * Middle.rebate N (r.iz/128) (r.iy/128) ≤
      B .first N (exp (r.iz/128)) * units (Short.markedCost t.g
        (ordinary r z a true).u (r.k z) (r.upper z)) := by
  let Z := (r.iz:ℝ)/128
  let Y := (r.iy:ℝ)/128
  have h := p.toPlace.shape_of G hn ha hb
  have hp := (B_pos hn .first (exp Z)).le
  have hs : ∀ q ∈ band N (exp Z) (exp Y), q.Prime ∧ exp Z < (q:ℝ) ∧
      (q:ℝ) ≤ exp ((r.upper z:ℝ)/32) := by
    intro q hq
    obtain ⟨hh,hl⟩ := mem_filter.mp hq
    obtain ⟨_,hq,hz⟩ := mem_filter.mp hh
    exact ⟨hq,hz,by rw [← p.top_eq];exact hl⟩
  have hv := Short.ordinary_bound G p.two p.bound_g p.band hs
    (X:=(ordinary r z a true).u) (k:=r.k z) (fun _ => rfl) p.mono
  apply le_trans _ (mul_le_mul_of_nonneg_left hv hp)
  rw [mul_sum,←sum_filter_add_sum_filter_not (band N (exp Z) (exp Y)) (fun p => p ∣ N)]
  rw [add_comm,Middle.rebate,mul_sum]
  apply add_le_add
  · apply sum_le_sum
    intro q hq
    have hpr := (hs q (mem_filter.mp hq).1).1
    have hq' : (1:ℝ) < q := by exact_mod_cast hpr.one_lt
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (level_ge _ _ _ _) (sub_nonneg.mpr hq'.le)) hp
  apply sum_le_sum
  intro q hq
  obtain ⟨hpr,hz,hle⟩ := hs q (mem_filter.mp hq).1
  have base : Base N q q (exp Z) (P Z) := by
    simpa only [pow_one] using h.base_power hq (by decide : 0 < 1)
  have h3 := (lt_log_iff_exp_lt (by exact_mod_cast hpr.pos : (0:ℝ)< q)).mpr hz
  unfold Z at h3
  have hl : SpectralChen.Lanes.shift 32 q ≤ r.upper z := (shift_le (by decide : 0 < 32) hpr.pos).mpr (by norm_num; exact hle)
  have hh := p.upper G hn he ha hb base (by linarith only [h3,h.zmin])
    (by have h₁ := shift_time (by decide : 0 < 32) q; norm_num at h₁ ⊢; exact h₁) (hl.trans p.top)
  rw [Nat.totient_prime hpr,Nat.cast_sub hpr.one_lt.le,Nat.cast_one] at hh
  rw [←mul_div_assoc]
  exact hh

set_option maxHeartbeats 1500000 in
theorem squares (G : GRH) (hn : 4 ≤ N) (he : Even N)
    (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128) :
    (∑ q ∈ activeBand N (exp (r.iz/128)) (exp ((last r z:ℝ)/32)),
        starred N (exp (r.iz/128)) (q^2)) ≤
      B .first N (exp (r.iz/128)) * units (Short.squaredCost t.g
        (ordinary r z a true).u (r.k z) (last r z)) := by
  let Z := (r.iz:ℝ)/128
  let T := (last r z:ℝ)/32
  have h := p.toPlace.shape_of G hn ha hb
  have hp := (B_pos hn .first (exp Z)).le
  have hs : ∀ q ∈ activeBand N (exp Z) (exp T), q.Prime ∧ exp Z < (q:ℝ) ∧ (q:ℝ) ≤ exp T := by
    intro q hq
    obtain ⟨hh,hl⟩ := mem_filter.mp (mem_filter.mp hq).1
    obtain ⟨_,hq,hz⟩ := mem_filter.mp hh
    exact ⟨hq,hz,hl⟩
  have hv := Short.square_bound G p.two p.bound_g (J:=last r z)
    (by have := p.start;omega) (min_le_left _ _) hs
    (X:=(ordinary r z a true).u) (k:=r.k z) (fun _ => rfl) p.mono
  apply le_trans _ (mul_le_mul_of_nonneg_left hv hp)
  rw [mul_sum]
  apply sum_le_sum
  intro q hq
  obtain ⟨hpr,hz,hle⟩ := hs q hq
  have base := h.base_power hq (by decide : 0 < 2)
  have h3 := (lt_log_iff_exp_lt (by exact_mod_cast hpr.pos : (0:ℝ)< q)).mpr hz
  unfold Z at h3
  have hl : SpectralChen.Lanes.shift 32 q ≤ last r z := (shift_le (by decide : 0 < 32) hpr.pos).mpr (by norm_num; exact hle)
  have hle' : 2 * SpectralChen.Lanes.shift 32 q ≤ r.k z := by unfold last at hl; omega
  have hh := p.upper G hn he ha hb base (by
    rw [Nat.cast_pow,log_pow,Nat.cast_ofNat]; linarith only [h3,h.zmin])
    (by
      have hs := shift_time (by decide : 0 < 32) q
      norm_num at hs
      rw [Nat.cast_pow,log_pow,Nat.cast_mul,Nat.cast_ofNat]
      linarith only [hs]) hle'
  rw [show (2:ℕ) = 1+1 by decide,Nat.totient_prime_pow_succ hpr,pow_one,
    Nat.cast_mul,Nat.cast_sub hpr.one_lt.le,Nat.cast_one] at hh
  rw [←mul_div_assoc]
  exact hh

end Notes

end SignedReflection.Reciprocal.Tiny
end
end

/- Chen.Intervals.S45.S45Ordinary -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Tiny
open SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Resolvent.Finite.Lower (mem_P_low segment15 segment20 small_initial marked_initial prime_initial)
open SpectralChen.Intervals.Rows (B B_pos V)
open SpectralChen.Intervals.Rows.Quadratic (starred activeBand)
open SpectralChen.Lanes SpectralChen.SignedStep
open SignedReflection.Packets.FinitePrime
open SignedReflection.Reciprocal.Lower (Quote norm)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open S09 (Row)
open Real Finset SignedReflection.Targets

open SpectralChen.Intervals.Rows (band outer)
open SignedReflection.Reciprocal.Lower (norm_exp norm_pos)
variable {N a q : ℕ} {z : OpeningGroup} {r : Row} {t : Quote}

open SpectralChen.Intervals.Rows.Quadratic (marked_total)
open SpectralChen.Resolvent.Finite.Corrections (marked_squares half_debit)
open SpectralChen.Intervals.Rows (debit)

set_option maxHeartbeats 1500000 in
def cost (r : Row) (z : OpeningGroup) (t : Quote) (a : ℕ) : ℝ :=
  units (marks r z t a) / 2 + 1.5*((r.hi:ℝ)/128)/norm t.v*(0.1*norm t.f)

set_option maxHeartbeats 1500000 in
theorem outer_tick {u b : ℝ} (G : GRH) (hu : 10.5 ≤ u) (hb : u ≤ b) :
    Middle.SquareTail (b:=b) u (0.1*exp (-u)) := by
  intro s hs
  apply ((Middle.initial_high G (by linarith : 9.875 ≤ u)).square
    (by linarith) hb s hs).trans
  exact mul_le_mul_of_nonneg_right
    (by linarith only [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<10.5) hu]) (exp_pos _).le

set_option maxHeartbeats 1500000 in
theorem charge (G : GRH) (p : Notes r z a t) (hn : 4 ≤ N) (he : Even N)
    (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128) :
    debit .first N (exp (r.iz/128)) (exp (r.iy/128)) +
      B .first N (exp (r.iz/128)) * Middle.rebate N (r.iz/128) (r.iy/128)/2 ≤
    B .first N (exp (r.iz/128))*(cost r z t a + 0.00002) := by
  let Z := (r.iz:ℝ)/128
  let Y := (r.iy:ℝ)/128
  let T := (last r z:ℝ)/32
  have h := p.toPlace.shape_of G hn ha hb
  have ht : 10.5 ≤ T := by
    have hh : (336:ℝ) ≤ last r z := by exact_mod_cast p.start
    unfold T; linarith only [hh]
  have hzt : Z ≤ T := by
    have hh : (r.iz:ℝ) ≤ 7*128 := by exact_mod_cast p.small
    unfold Z; linarith only [hh,ht]
  have hty : T ≤ Y := by
    unfold T Y; rw [p.top_eq]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr p.stop) (by norm_num)
  have hy : Y ≤ r.hi/128 := by unfold Y; linarith only [hb,h.sum,h.zmin,h.low]
  have he' : exp (-T) ≤ norm t.f := by
    have hq := norm_exp (by decide : 0 < 32) p.tail
    rw [Nat.cast_ofNat] at hq
    exact hq
  have htail : Middle.SquareTail (b:=r.hi/128) T (0.1*norm t.f) := by
    intro s hs
    exact (outer_tick G ht (hty.trans hy) s hs).trans
      (mul_le_mul_of_nonneg_left he' (by norm_num))
  have hl := Middle.outside hn hb htail (mul_nonneg (by norm_num) (SignedReflection.Reciprocal.Lower.norm_nn _))
    (norm_pos p.pos) (p.rate (N:=N) G)
  have hs := half_debit N (exp_le_exp.mpr hzt) (exp_le_exp.mpr hty)
  have hm := marked_total N (exp_pos Z).le (exp_pos Y).le
  have hu := marked_squares N (exp_pos Z).le (exp_pos T).le
  have hc : (exp Y + 1)*(exp Z + 1) ≤ 4*√N := h.sizes.2.2.2.2
  have hcard := mul_le_mul_of_nonneg_right hc (log_natCast_nonneg N)
  have hcard' := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (add_le_add (exp_le_exp.mpr hty) (le_refl 1))
      (by positivity : 0 ≤ exp Z + 1)).trans hc) (log_natCast_nonneg N)
  have hi := p.total G hn he ha hb
  have hh := p.squares G hn he ha hb
  have hn' := B_pos hn .first (exp Z)
  have hx := mul_nonneg hn'.le (show 0 ≤ units (Short.squaredCost t.g
    (ordinary r z a true).u (r.k z) (last r z)) by unfold units; positivity)
  unfold cost marks
  rw [units_add,show 2*Short.squaredCost t.g (ordinary r z a true).u (r.k z) (last r z) = _ from two_mul _,units_add]
  unfold Z Y T at *
  linarith only [hs,hm,hu,hl,hcard,hcard',h.endpoint,hi,hh,hn',hx]

end SignedReflection.Reciprocal.Tiny
end
end
