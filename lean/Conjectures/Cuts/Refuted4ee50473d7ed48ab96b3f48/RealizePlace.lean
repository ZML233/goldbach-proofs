import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.RealizeCRT

namespace Drift.Realize
open Finset

variable {S : Finset ℕ} {p : ℕ → ℕ} {Q D r n q y X u a e ell : ℕ}

def hit (D r q y z : ℕ) : Finset ℕ :=
  (range q).filter (fun i => r + D*i + y ≡ z [MOD q])

def banned (S : Finset ℕ) (D r n q : ℕ) : Finset ℕ :=
  S.biUnion (fun y => hit D r q y 0 ∪ hit D r q y n)

theorem hit_card {z : ℕ} (hq : q.Prime) (hd : ¬ q ∣ D) :
    (hit D r q y z).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  have hm := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  have hh := Nat.ModEq.add_right_cancel (Nat.ModEq.refl y) hm
  have hm' := Nat.ModEq.add_left_cancel (Nat.ModEq.refl r) hh
  exact (Nat.ModEq.cancel_left_of_coprime (hq.coprime_iff_not_dvd.mpr hd) hm').eq_of_lt_of_lt
    (mem_range.mp (mem_filter.mp hi).1) (mem_range.mp (mem_filter.mp hj).1)

theorem banned_card (hq : q.Prime) (hd : ¬ q ∣ D) :
    (banned S D r n q).card ≤ 2*S.card := by
  rw [Nat.mul_comm]
  apply card_biUnion_le_card_mul
  intro y _
  exact (card_union_le _ _).trans (Nat.add_le_add (hit_card hq hd) (hit_card hq hd))

theorem banned_range : banned S D r n q ⊆ range q := by
  intro i hi
  obtain ⟨y,_,hh⟩ := mem_biUnion.mp hi
  rcases mem_union.mp hh with hh | hh <;> exact (mem_filter.mp hh).1

theorem avoids (hq : q.Prime) (hu : u % q ∉ banned S D r n q) (hy : y ∈ S)
    (hb : r + D*u + y ≤ n) : ¬ q ∣ r + D*u + y ∧ ¬ q ∣ n - (r + D*u + y) := by
  have hm : u % q ≡ u [MOD q] := Nat.mod_mod _ _
  have hr := ((hm.mul_left D).add_left r).add_right y
  have hq' := mem_range.mpr (Nat.mod_lt u hq.pos)
  constructor
  · exact fun hd => hu (mem_biUnion.mpr ⟨y,hy,mem_union_left _
      (mem_filter.mpr ⟨hq',hr.trans (Nat.modEq_zero_iff_dvd.mpr hd)⟩)⟩)
  · exact fun hd => hu (mem_biUnion.mpr ⟨y,hy,mem_union_right _
      (mem_filter.mpr ⟨hq',hr.trans ((Nat.modEq_iff_dvd' hb).mpr hd)⟩)⟩)

def omitted (D a : ℕ) : Finset ℕ :=
  (range (2^(512*a))).filter (fun q => q.Prime ∧ ¬ q ∣ D)

/-- Number of bits spent on the reciprocal density estimate. -/
def cost (s : ℕ) := 16*(2*s)*9

/-- Number of bits sufficient for the multiplier of the CRT modulus. -/
def bits (a s : ℕ) := cost s + 2 + (512*a*(2*(cost s+1)) + cost s) + 2

theorem find_multiplier (n : ℕ) (ha : 0 < a) (hQ : 2^a ≤ Q)
    (hc : 4*S.card ≤ Q) (hh : Datum S p Q D r) (hl : 2^(bits a S.card) ≤ ell) :
    ∃ u : ℕ, ell ≤ u ∧ u < 2*ell ∧ ∀ q ∈ omitted D a, u % q ∉ banned S D r n q := by
  let P := omitted D a
  let B := banned S D r n
  have hP (q) (hq : q ∈ P) : q.Prime ∧ Q < q ∧ q < 2^(512*a) ∧ ¬ q ∣ D := by
    obtain ⟨ht,hp,hd⟩ := mem_filter.mp hq
    exact ⟨hp,lt_of_not_ge (fun hl => hd (hh.small q hp hl)),mem_range.mp ht,hd⟩
  have hB (q) (hq : q ∈ P) : (B q).card ≤ 2*S.card :=
    banned_card (hP q hq).1 (hP q hq).2.2.2
  have he : Dyadic.budget B P ≤ (2:ℚ)^(cost S.card) :=
    LineSieve.budget_blocks (m:=9) ha (fun q hq =>
      ⟨(hP q hq).1, hQ.trans (hP q hq).2.1.le, (hP q hq).2.2.1⟩) hB
  have hs : ∀ q ∈ P, q.Prime ∧ 2 * (B q).card ≤ q ∧ q ≤ 2^(512*a) := by
    intro q hq
    exact ⟨(hP q hq).1,by have := hB q hq; have := (hP q hq).2.1; omega,
      (hP q hq).2.2.1.le⟩
  have hn := LineSieve.interval_bound hs (fun _ _ => banned_range) he hl
  have hpos : 0 < ell := lt_of_lt_of_le (by positivity) hl
  have hcnt : 0 < ((GroupSieve.interval ell).filter (fun i => ∀ q ∈ P, i % q ∉ B q)).card := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, mul_zero] at hn
    omega
  obtain ⟨u,hu⟩ := card_pos.mp hcnt
  obtain ⟨hi,hs⟩ := mem_filter.mp hu
  exact ⟨u,(mem_Ico.mp hi).1,(mem_Ico.mp hi).2,hs⟩

private theorem least {z P : ℕ} (hz : 2 ≤ z) (hp : P.Prime) (hd : P ∣ z)
    (hs : ∀ q : ℕ, q.Prime → q < P → ¬ q ∣ z) : z.minFac = P :=
  Nat.le_antisymm (Nat.minFac_le_of_dvd hp.two_le hd)
    (le_of_not_gt (fun hlt => hs _ (Nat.minFac_prime (by omega)) hlt (Nat.minFac_dvd _)))

theorem label_realized (hh : Datum S p Q D r) (hn : D ∣ n)
    (hu : ∀ q ∈ omitted D a, u % q ∉ banned S D r n q)
    (hy : y ∈ S) (hp : (p y).Prime) (hb : p y ≤ 2^(512*a))
    (hl : 2 ≤ r + D*u + y) (hr : r + D*u + y + 2 ≤ n) :
    Nat.minFac (r + D*u + y) = p y ∧ Nat.minFac (n-(r + D*u + y)) = p y := by
  have hmod (q) (hd : q ∣ D) : q ∣ r + D*u + y ↔ q ∣ r + y := by
    rw [Nat.add_right_comm, ← Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hd u)]
  have hd : p y ∣ r + D*u + y := (hmod _ (hh.label y hy).1).mpr (hh.label y hy).2
  have hx : r + D*u + y ≤ n := by omega
  have hd' := (Nat.dvd_sub_iff_right hx ((hh.label y hy).1.trans hn)).mpr hd
  have hsmall (q) (hq : Nat.Prime q) (hlt : q < p y) :
      ¬ q ∣ r + D*u + y ∧ ¬ q ∣ n - (r + D*u + y) := by
    by_cases hdq : q ∣ D
    · have hf : ¬ q ∣ r + D*u + y := fun hc => hh.avoid y hy q hq hlt hdq ((hmod q hdq).mp hc)
      exact ⟨hf, fun h => hf ((Nat.dvd_sub_iff_right hx (hdq.trans hn)).mp h)⟩
    · exact avoids hq (hu q (mem_filter.mpr
        ⟨mem_range.mpr (hlt.trans_le hb),hq,hdq⟩)) hy hx
  exact ⟨least hl hp hd (fun q hq ht => (hsmall q hq ht).1),
    least (by omega) hp hd' (fun q hq ht => (hsmall q hq ht).2)⟩

end Drift.Realize
