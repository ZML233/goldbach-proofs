import Conjectures.Goldbach.BuchstabD1aMultibandL4.Alt.First
import Conjectures.Goldbach.BuchstabD1aMultibandL4.Alt.Cash
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.IntegerBound

/- The endpoint estimates and the bisection argument are unchanged.
   Adapted from BuchstabD1aMultibandL2c/Contract and IntegerBound,
   Goldbach-Proofs contributors, Apache-2.0. -/
noncomputable section
namespace L4Alt
open L2cAlt Filter L2cCurve
variable {A a b c d θ x y z : ℝ} {w : Window} {l p q : Box}
  {tm tp : ℝ → ℝ} {Q : ℕ → Box → ℝ} {up mix keep : Bool}

def Offers (Q : ℕ → Box → ℝ) (A : ℝ) (tm tp : ℝ → ℝ) : Prop :=
  ∀ (l : Box) (g : ℝ) (up mix : Bool), Slice l g up mix →
    Bound Q l up (localFee l g A tm tp up mix * vol l)

structure Wide (l : Box) (θ : ℝ) (up mix keep : Bool) : Prop where
  adm : Admissible l
  pos : 0 < θ - rightEnd l
  cap : θ - leftEnd l ≤ 0.56
  lower : up = false → 0.14 ≤ θ - rightEnd l
  lowPos : 0 < 0.49478 - rightEnd l
  retain : Retain up keep (0.49478 - rightEnd l)
  single : l.length = 1 → up = true
  mode : Permit l θ up mix

theorem Wide.part (h : Wide (slot p q a c) θ up mix keep)
    (hax : a ≤ x) (hxy : x < y) (hyc : y ≤ c) :
    Wide (slot p q x y) θ up mix keep := by
  have hr : rightEnd (slot p q x y) ≤ rightEnd (slot p q a c) := by
    rw [right_slot,right_slot]
    linarith
  have hl : leftEnd (slot p q a c) ≤ leftEnd (slot p q x y) := by
    rw [left_slot,left_slot]
    linarith
  exact ⟨slot_admissible h.adm hax hxy hyc,
    by linarith [h.pos], by linarith [h.cap],
    fun he => by linarith [h.lower he], by linarith [h.lowPos],
    h.retain.mono (by linarith),
    fun ht => h.single (by simpa only [slot,List.length_append,List.length_cons,List.length_nil] using ht),
    h.mode.inner (inside_slot p q hax hyc)⟩

theorem Wide.leaf (h : Wide l θ up mix keep) (hf : Fine l) :
    Slice l (θ-center l) up mix := by
  have ht := h.adm.le
  have hh := ends l
  exact ⟨h.adm,hf,by linarith [h.pos],by linarith [h.cap],fun he => by linarith [h.lower he],
    by linarith [h.lowPos],h.single,by rw [sub_add_cancel]; exact h.mode⟩

theorem small_bound (offer : Offers Q A tm tp) (hs : Slopes A tm tp) (hA : 0 < A)
    (hl : Wide l θ up mix keep) (hf : Fine l) :
    Bound Q l up (totalPrice l A tm tp θ up mix keep) := by
  have ht := hl.adm.le
  have hh := ends l
  apply Bound.weaken (offer l _ _ _ (hl.leaf hf))
  unfold totalPrice
  apply along_mul_right _ (vol_nonneg hl.adm.2.2)
  have he := blend_leaf (l:=l) (mix:=mix) hs hA hl.pos
    (show θ - rightEnd l ≤ θ - leftEnd l by linarith) hl.lower hl.lowPos
    (show 0.49478 - rightEnd l ≤ 0.49478 - leftEnd l by linarith) hl.retain
    (by linarith)
  rwa [show (θ-rightEnd l+(θ-leftEnd l))/2 = θ-center l by linarith] at he

theorem split_cost (hs : Slopes A tm tp) (hA : 0 < A)
    (hl : Wide (slot p q a c) θ up mix keep)
    (hab : a < b) (hbc : b < c) (hb : b = (a+c)/2) :
    Along up
      (totalPrice (slot p q b c) A tm tp θ up mix keep +
       totalPrice (slot p q a b) A tm tp θ up mix keep)
      (totalPrice (slot p q a c) A tm tp θ up mix keep) := by
  have ht := (hl.part hab.le hbc le_rfl).adm.le
  have h₁ : leftEnd (slot p q b c) = leftEnd (slot p q a c) + (b-a) := by
    simp only [left_slot]
    ring
  have h₂ : rightEnd (slot p q a b) = rightEnd (slot p q a c) - (b-a) := by
    simp only [right_slot]
    linarith
  have h₃ : rightEnd (slot p q b c) = rightEnd (slot p q a c) := by simp
  have h₄ : leftEnd (slot p q a b) = leftEnd (slot p q a c) := by simp
  have hh := blend_join (h:=θ-leftEnd (slot p q a c)) (y:=0.49478-leftEnd (slot p q a c))
    mix hs hA hl.pos hl.lower hl.lowPos hl.retain (sub_nonneg.mpr hab.le)
    (by linarith) (by linarith)
    (vol_nonneg (hl.part hab.le hbc le_rfl).adm.2.2) (vol_order hl.adm hb)
  rw [vol_split hl.adm hab hbc] at hh
  unfold totalPrice
  have h₅ (r : ℝ) : r - (rightEnd (slot p q a c) - (b-a)) = r - rightEnd (slot p q a c) + (b-a) := by ring
  rw [h₁,h₂,h₃,h₄,← sub_sub,← sub_sub,h₅,h₅]
  exact hh

theorem large_bound (offer : Offers Q A tm tp) (h : CellInput Q A tm tp) (hs : Slopes A tm tp) (hA : 0 < A)
    (hl : Wide l θ up mix keep) :
    Bound Q l up (totalPrice l A tm tp θ up mix keep) := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((rightEnd l - leftEnd l) * 1000000)
  induction n generalizing l with
  | zero =>
    rw [Nat.cast_zero] at hn
    linarith [hl.adm.le]
  | succ n ih =>
    by_cases hf : Fine l
    · exact small_bound offer hs hA hl hf
    obtain ⟨⟨a,c⟩,hw,hh⟩ : ∃ w ∈ l, ¬w.2-w.1 ≤ 0.000002 := by
      by_contra ht
      exact hf fun w hw => by_contra fun hh => ht ⟨w,hw,hh⟩
    obtain ⟨p,q,rfl⟩ := List.append_of_mem hw
    have ee : p ++ (a,c) :: q = slot p q a c := by simp [slot]
    rw [ee] at hl hn ⊢
    change (rightEnd (slot p q a c) - leftEnd (slot p q a c)) * 1000000 < (↑(n+1) : ℝ) at hn
    change ¬c-a ≤ 0.000002 at hh
    let b := (a+c)/2
    have hab : a < b := by dsimp [b]; linarith
    have hbc : b < c := by dsimp [b]; linarith
    have hb : b = (a+c)/2 := rfl
    simp only [right_slot,left_slot,Nat.cast_succ] at hn
    apply Bound.weaken _ (split_cost hs hA hl hab hbc hb)
    apply Bound.join h hl.adm hab hbc
    · exact ih (hl.part hab.le hbc le_rfl) (by rw [right_slot,left_slot]; linarith)
    exact ih (hl.part le_rfl hab hbc.le) (by rw [right_slot,left_slot]; linarith)

end L4Alt
end

noncomputable section
namespace L4Nat
open L2cNat L4Alt
variable {up : Bool} {l p : Box} {x : Axis} {k h : ℕ}

theorem lock_ok (hl : 0.57 ≤ unit h) (he : lock h x p) :
    Fit (decode (x::p)) (unit h) up := by
  simp only [lock,decide_eq_true_eq] at he
  have hr : (h:ℝ)+1 ≤ 49983 + x.1 ∧ (x.2:ℝ)+1+2*h ≤ 124861 ∧
      (roof p:ℝ) ≤ 33285 ∧ 2*((x.2:ℝ)+1)+roof p ≤ h := by exact_mod_cast he
  apply lock_rule (p:=[axis x]) (q:=decode p) hl
  · simp [L2cAlt.floorSum,L2cAlt.low,axis,unit]
    linarith
  · simp [L2cAlt.ceilSum,L2cAlt.high,axis,unit]
    linarith
  · rw [ceil_sum];unfold unit;linarith
  rw [ceil_sum]
  simp [L2cAlt.ceilSum,L2cAlt.high,axis,unit]
  linarith

theorem first_ok (hl : 0.57 ≤ unit h) (he : first h x p) :
    Fit (decode (x::p)) (unit h) false := by
  simp only [first,decide_eq_true_eq] at he
  have hr : (h:ℝ) ≤ 57800 ∧ (roof p:ℝ) ≤ 33285 ∧
      25*(h:ℝ)+1+p.length ≤ 1398761+x.1+(left p:ℝ) ∧
      ((x.2:ℝ)+1 ≤ 10802 ∨ (2*(h:ℝ)+1 ≤ 99967+x.1 ∧
        (x.2:ℝ)+1+4*h ≤ 249723 ∧ 2*((x.2:ℝ)+1)+roof p ≤ h)) := by
    exact_mod_cast he
  apply first_rule (w:=axis x) (q:=decode p) hl
  · unfold unit;linarith
  · rw [ceil_sum];unfold unit;linarith
  · rw [floor_sum]
    simp only [L2cAlt.low,axis,unit]
    linarith
  rw [ceil_sum]
  simp only [L2cAlt.low,L2cAlt.high,axis,unit]
  rcases hr.2.2.2 with hh|⟨ha,hb,hc⟩
  · exact Or.inl (by linarith)
  exact Or.inr ⟨by linarith,by linarith,by linarith⟩

theorem test_ok (hl : 0.57 ≤ unit h) (he : test up k h l) :
    (k=1 ∨ k=2) ∧ Fit (decode l) (unit h) up := by
  match l with
  | [] => contradiction
  | x::p =>
    simp only [test,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at he
    rcases he with ⟨rfl,he⟩|⟨⟨rfl,rfl⟩,he⟩
    · exact ⟨Or.inl rfl,lock_ok hl he⟩
    · exact ⟨Or.inr rfl,first_ok hl he⟩

theorem permit_ok (he : good up k l) :
    Permit (decode l) (unit (level k)) up (mix k) := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at he
  have ht : (57000:ℝ) ≤ H k ∧ (H k:ℝ) ≤ 58249 := by exact_mod_cast he.1
  have hl : 0.57 ≤ unit (H k) := by unfold unit;linarith
  have hu : unit (H k) ≤ 0.58249 := by unfold unit;linarith
  obtain ⟨hk,hf⟩ := test_ok hl he.2
  have hm : mix k = false := by
    unfold mix
    rcases hk with h|h <;> rw [h] <;> decide
  have hj : level k = H k - 7 := by
    unfold level
    rw [hm]
    rcases hk with h|h <;> rw [h] <;> rfl
  have heq : unit (level k) + 0.00007 = unit (H k) := by
    rw [hj]
    simp only [unit,Nat.cast_sub (show 7 ≤ H k by omega)]
    norm_num
    linarith
  have hp : (decode l).Perm (decode (reorder (k/8) l)) := (reorder_perm _ _).map _
  exact ⟨hm,heq.symm ▸ hl,heq.symm ▸ hu,by rw [heq]; exact Fit.perm hf hp⟩

end L4Nat
end

noncomputable section
namespace L4Nat
open L2cAlt L2cCurve Filter L4Alt
open L2cNat
variable {amp : ℝ} {tm tp : ℝ → ℝ} {up : Bool} {l x y : L2cNat.Box} {n i t k : ℕ}
  {Q : ℕ → L2cAlt.Box → ℝ}

theorem wide_ok (ho : ok up k l) (h₁ : l.length = 1 → up = true)
    (hs : useLevel up (level k) l) :
    Wide (decode l) (unit (level k)) up (mix k) (useLevel up 49478 l) := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at ho
  have he : (right l:ℝ) < level k ∧ (level k:ℝ) ≤ left l + (56000:ℝ) ∧
      (right l:ℝ) < 49478 := by exact_mod_cast ho.2
  refine ⟨box_ok ho.1.1,?_,?_,?_,?_,⟨?_,?_⟩,?_,permit_ok ho.1.2⟩
  · rw [right_ok];unfold unit;linarith
  · rw [left_ok];unfold unit;linarith
  · intro hup
    have hr : (right l:ℝ)+14000 ≤ level k := by exact_mod_cast level_min hs hup
    rw [right_ok];unfold unit;linarith
  · rw [right_ok];unfold unit;linarith
  · intro he'
    cases up
    · rfl
    simp [useLevel] at he'
  · intro hk hup
    have hr : (right l:ℝ)+14000 ≤ 49478 := by exact_mod_cast level_min hk hup
    rw [right_ok];unfold unit;linarith
  simpa only [decode_length] using h₁

theorem charge_ok (e : Estimates amp tm tp) (ho : ok up k l)
    (hs : useLevel up (level k) l) :
    Along up
      (totalPrice (decode l) amp tm tp (unit (level k)) up (mix k) (useLevel up 49478 l))
      ((charge up k l:ℝ)/D) := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at ho
  obtain ⟨h₁,h₂⟩ := blend_bounds e ho.1.1 ho.2.1 ho.2.2.1 ho.2.2.2 hs
  have hw := Wpos
  have h := along_prod h₁ (volume_ok e ho.1.1 up) h₂ (by positivity)
    (vol_nonneg (box_ok ho.1.1).2.2) (by positivity)
  have hh : charge up k l = mixture up k l * volume up l := by
    rw [charge,ite_eq_left hs]
    rfl
  rw [hh,Nat.cast_mul]
  change Along up (blendRate amp tm tp up k l * vol (decode l)) _
  convert h using 1
  norm_num [D,W]; ring

theorem atom_bound (ofr : Offers Q amp tm tp) (h : CellInput Q amp tm tp) (e : Estimates amp tm tp)
    (he : leaf up k l = some n) :
    Bound Q (decode l) up ((n:ℝ)/D) := by
  rw [leaf] at he
  split at he
  · rename_i ho
    cases he
    by_cases hs : useLevel up (level k) l
    · exact (L4Alt.large_bound ofr h e.slopes e.positive (wide_ok ho.1 ho.2 hs)).weaken
        (charge_ok e ho.1 hs)
    rw [charge,ite_eq_right hs,Nat.cast_zero,zero_div]
    cases up
    · exact Bound.zero h _
    simp [useLevel] at hs
  exact L2cNat.atom_bound h e he

theorem Cert.bound (ofr : Offers Q amp tm tp) (h : CellInput Q amp tm tp) (e : Estimates amp tm tp)
    (hcert : Cert up l n) :
    Bound Q (decode l) up ((n:ℝ)/D) := by
  induction hcert with
  | atom _ he => exact atom_bound ofr h e he
  | node _ _ hp _ _ h₁ h₂ => exact split_join h hp h₁ h₂

end L4Nat
end
