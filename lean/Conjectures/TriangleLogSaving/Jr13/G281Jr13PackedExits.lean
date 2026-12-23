import Conjectures.TriangleLogSaving.Jr13.G279Jr13LegacyPackets

/- Reuses JE09 Packed.cert_word and the connector masks in JE09 Triangles,
   goldbach-proofs commit cf84d48d5d1f055a50680fc29f5047e97f87b230. -/

namespace JR13

open Finset
open Puncture (V normal)
open TLS09 (Avoid X Y modulus stopBit loc fitsWord firstSet secondSet entireSet)

private def retired : ℕ :=
  stopBit 1124 ||| stopBit 1125 ||| stopBit 1126 |||
    stopBit 1127 ||| stopBit 1128 ||| stopBit 1129

private def legacySlot (r : ℕ) : ℕ := if IsLegacy r then oldIndex r else 1131

private lemma slot_exact {a r : ℕ} (hr : IsLegacy r) :
    legacySlot a = oldIndex r ↔ a = r := by
  by_cases ha : IsLegacy a
  · simpa [legacySlot,ha] using oldIndex_eq ha hr
  · have hlt := mem_range.mp (oldIndex_mem hr)
    have hn : a ≠ r := fun eq => ha (eq.symm ▸ hr)
    simp [legacySlot,ha,hn,show 1131 ≠ oldIndex r by omega]

private lemma not_retired {r : ℕ} (hr : IsLegacy r) :
    retired.testBit (loc (oldIndex r)) ≠ true := by
  have ho : oldIndex r < 1124 ∨ oldIndex r = 1130 := by
    rcases hr with hr | rfl
    · exact Or.inl (by simpa [oldIndex,show r ≠ 1132 by omega] using hr)
    · exact Or.inr rfl
  intro h
  simp only [retired,Nat.testBit_or,Bool.or_eq_true,TLS09.stop_at] at h
  omega

private lemma masked_word {n : V} {r mask : ℕ} (hr : IsLegacy r)
    (h : fitsWord n (mask ||| retired) = true)
    (hm : mask.testBit (loc (oldIndex r)) ≠ true) :
    ¬modulus ∣ Puncture.bil n (TLS09.vec (oldIndex r)) := by
  apply TLS09.cert_word (oldIndex_mem hr) h
  intro ht
  rw [Nat.testBit_or,Bool.or_eq_true] at ht
  exact ht.elim hm (not_retired hr)

private lemma no_dvd_twice {t : ℤ} (h : ¬modulus ∣ t) : ¬modulus ∣ 2 * t := by
  rintro ⟨q,hq⟩
  apply h
  refine ⟨62179257 * q - t,?_⟩
  change 2 * t = 124358513 * q at hq
  change t = 124358513 * (62179257 * q - t)
  linear_combination 62179257 * hq

def packedLegacy (a b c : ℕ) (n : V) : Bool :=
  let i := legacySlot a
  let j := legacySlot b
  let k := legacySlot c
  fitsWord (TLS09.removeLast n) (firstSet i j k ||| retired) &&
    fitsWord (TLS09.onlyLast n) (secondSet ||| retired) &&
    fitsWord n (entireSet i j k ||| retired)

private lemma lift_avoid {a b c r : ℕ} (hr : IsLegacy r) (h : Avoid a b c r) :
    Avoid (legacySlot a) (legacySlot b) (legacySlot c) (oldIndex r) := by
  unfold Avoid at *
  exact ⟨fun e => h.1 ((slot_exact hr).mp e.symm).symm,
    fun e => h.2.1 ((slot_exact hr).mp e.symm).symm,
    fun e => h.2.2 ((slot_exact hr).mp e.symm).symm⟩

lemma packed_legacy_residues {a b c r : ℕ} {u v w : Bool} (hr : IsLegacy r) (h4 : r ≠ 4)
    (h : packedLegacy a b c (normal (bv a u) (bv b v) (bv c w)) = true) :
    Residues a b c r u v w := by
  let n := normal (bv a u) (bv b v) (bv c w)
  have h' : packedLegacy a b c n = true := h
  simp only [packedLegacy,Bool.and_eq_true] at h'
  obtain ⟨⟨hx,hy⟩,hz⟩ := h'
  let m := oldIndex r
  have hn4 : m ≠ 4 := fun e => h4 ((oldIndex_small (by decide : 4 < 140)).mp e)
  have ex : X n (coefficient r) = 2 * X n (TLS09.vec m) := by
    simp only [m,TLS09.first_xy,old_coefficient hr]
    ring
  have ey : Y n (coefficient r) = 2 * Y n (TLS09.vec m) := by
    simp only [m,TLS09.last_xy,old_coefficient hr]
    ring
  change ((r < 3 → Avoid a b c r) → (r = 3 → Avoid a b c 4) →
    ¬modulus ∣ X n (coefficient r)) ∧ (3 ≤ r → ¬modulus ∣ Y n (coefficient r)) ∧
    (Avoid a b c r → ¬modulus ∣ X n (coefficient r) + Y n (coefficient r))
  refine ⟨?_,?_,?_⟩
  · intro p q
    rw [ex]
    apply no_dvd_twice
    apply masked_word hr hx
    intro hit
    simp only [firstSet,Nat.testBit_or,Bool.or_eq_true,TLS09.stop_at] at hit
    rcases hit with ((hit|hit)|hit)|hit
    · exact hn4 hit.symm
    all_goals
      rcases TLS09.mark_at hit with ⟨hsmall,eq⟩ | ⟨hthree,eq⟩
      · have ho := lift_avoid hr (p ((oldIndex_lt (by decide : 3 ≤ 140)).mp hsmall))
        rcases ho with ⟨ha,hb,hc⟩
        first | exact ha eq | exact hb eq | exact hc eq
      · have hreal := (oldIndex_small (by decide : 3 < 140)).mp hthree
        have hlegacy : IsLegacy 4 := by decide
        have ho := lift_avoid hlegacy (q hreal)
        have e : oldIndex 4 = 4 := rfl
        rw [e] at ho
        rcases ho with ⟨ha,hb,hc⟩
        first | exact ha eq.symm | exact hb eq.symm | exact hc eq.symm
  · intro p
    rw [ey]
    apply no_dvd_twice
    apply masked_word hr hy
    intro hit
    simp only [secondSet,Nat.testBit_or,Bool.or_eq_true,TLS09.stop_at] at hit
    have hm : 3 ≤ m := Nat.le_of_not_gt fun e =>
      p.not_gt ((oldIndex_lt (by decide : 3 ≤ 140)).mp e)
    rcases hit with ((h|h)|h)|h
    · exact hn4 h.symm
    all_goals omega
  · intro p
    rw [ex,ey,← mul_add,TLS09.add_xy]
    apply no_dvd_twice
    apply masked_word hr hz
    intro hit
    simp only [entireSet,Nat.testBit_or,Bool.or_eq_true,TLS09.stop_at] at hit
    obtain ⟨ha,hb,hc⟩ := lift_avoid hr p
    rcases hit with ((h|h)|h)|h
    · exact hn4 h.symm
    · exact ha h.symm
    · exact hb h.symm
    · exact hc h.symm

end JR13
