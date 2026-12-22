import Conjectures.TriangleLogSaving.Je05.ED_Scan

namespace Je05

theorem tb_or (x b v : ℕ) :
    Nat.testBit (x ||| 1 <<< b) v = (Nat.testBit x v || decide (b = v)) := by
  rw [Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]

theorem cnt_snoc (p : List ℕ) (b v : ℕ) :
    (p ++ [b]).count v = p.count v + if b = v then 1 else 0 := by
  rw [List.count_append, List.count_singleton]
  by_cases h : b = v <;> simp [h]

def scInv (p : List ℕ) (s : ℕ × ℕ × ℕ × Bool) : Prop :=
  (∀ v, (Nat.testBit s.1 v = true ↔ 1 ≤ p.count v) ∧
    (Nat.testBit s.2.1 v = true ↔ 2 ≤ p.count v) ∧
    (Nat.testBit s.2.2.1 v = true ↔ 3 ≤ p.count v)) ∧
  (s.2.2.2 = true → ∀ v, p.count v ≤ 3)

theorem step3_inv (p : List ℕ) (B1 B2 B3 : ℕ) (ok : Bool) (b : ℕ)
    (h : scInv p (B1, B2, B3, ok)) : scInv (p ++ [b]) (step3 (B1, B2, B3, ok) b) := by
  obtain ⟨hb, hok⟩ := h
  have e1 := (hb b).1
  have e2 := (hb b).2.1
  have e3 := (hb b).2.2
  cases t1 : Nat.testBit B1 b <;> cases t2 : Nat.testBit B2 b <;>
    cases t3 : Nat.testBit B3 b <;>
    simp only [t1, t2, t3, Bool.false_eq_true, false_iff, true_iff] at e1 e2 e3 <;>
    simp only [step3, t1, t2, t3, Bool.cond_true, Bool.cond_false] <;>
    refine ⟨fun v => ?_, ?_⟩ <;>
    first
    | (intro hk; exact absurd hk Bool.false_ne_true)
    | (intro hk v
       have hv3 := hok hk v
       rw [cnt_snoc]
       by_cases hv : b = v
       · subst hv; rw [if_pos rfl]; omega
       · rw [if_neg hv]; omega)
    | (simp only [tb_or, Bool.or_eq_true, decide_eq_true_eq, cnt_snoc, (hb v).1, (hb v).2.1,
         (hb v).2.2]
       by_cases hv : b = v
       · subst hv; rw [if_pos rfl]; omega
       · rw [if_neg hv]; (try simp only [hv, or_false]); omega)

theorem fold_inv (l : List ℕ) : ∀ (p : List ℕ) (s : ℕ × ℕ × ℕ × Bool),
    scInv p s → scInv (p ++ l) (l.foldl step3 s) := by
  induction l with
  | nil => intro p s h; simpa using h
  | cons b l ih =>
    intro p s h
    obtain ⟨B1, B2, B3, ok⟩ := s
    rw [List.foldl_cons]
    have h' := ih (p ++ [b]) _ (step3_inv p B1 B2 B3 ok b h)
    simpa [List.append_assoc] using h'

theorem scan3_count (l : List ℕ) (h : scan3 l = true) (v : ℕ) : l.count v ≤ 3 := by
  have h0 : scInv [] (0, 0, 0, true) := by
    refine ⟨fun v => ?_, fun _ v => ?_⟩ <;> simp
  have h1 := fold_inv l [] _ h0
  simp only [List.nil_append] at h1
  exact h1.2 h v

theorem divC {c a1 b1 a2 b2 : ℕ} (hb1 : 0 < b1) (hb2 : 0 < b2)
    (h : (a1 : ℤ) * b2 = a2 * b1) : c * a1 / b1 = c * a2 / b2 := by
  have h' : a1 * b2 = a2 * b1 := by exact_mod_cast h
  rw [← Nat.mul_div_mul_right (c * a1) b1 hb2, ← Nat.mul_div_mul_right (c * a2) b2 hb1,
    Nat.mul_comm b2 b1, Nat.mul_assoc c a1 b2, h', Nat.mul_assoc c a2 b1]

theorem condble {α : Type} (a b : ℕ) (x y : α) :
    (bif Nat.ble a b then x else y) = if a ≤ b then x else y := by
  by_cases h : a ≤ b
  · rw [if_pos h, Nat.ble_eq_true_of_le h]; rfl
  · rw [if_neg h]
    have hf : Nat.ble a b = false := by
      cases hb : Nat.ble a b
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true hb) h
    rw [hf]; rfl

theorem keyN_eq {fp1 fn1 gp1 gn1 fp2 fn2 gp2 gn2 : ℕ} (hF1 : fp1 ≠ fn1) (hF2 : fp2 ≠ fn2)
    (hG1 : gp1 ≠ gn1) (hG2 : gp2 ≠ gn2)
    (h : ((fp1:ℤ) - fn1) * ((gp2:ℤ) - gn2) = ((fp2:ℤ) - fn2) * ((gp1:ℤ) - gn1)) :
    keyN fp1 fn1 gp1 gn1 = keyN fp2 fn2 gp2 gn2 := by
  unfold keyN
  simp only [condble]
  rcases Nat.lt_or_gt_of_ne hF1 with f1 | f1 <;>
  rcases Nat.lt_or_gt_of_ne hF2 with f2 | f2 <;>
  rcases Nat.lt_or_gt_of_ne hG1 with g1 | g1 <;>
  rcases Nat.lt_or_gt_of_ne hG2 with g2 | g2 <;>
  split_ifs <;> (try omega) <;>
  first
  | (exfalso; zify at f1 f2 g1 g2; nlinarith)
  | ((try rw [Nat.add_right_cancel_iff]); rw [Nat.mul_left_cancel_iff (by norm_num : 0 < 2)]
     apply divC (by omega) (by omega)
     push_cast [f1.le, f2.le, g1.le, g2.le]
     first | linear_combination h | linear_combination -h)

end Je05
