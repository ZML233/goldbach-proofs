import Conjectures.TriangleLogSaving.Jr13.G285Jr13PacketInterface

/- The completed certificate for the JE09 board is reused via its public
   DenseAll and Triangles theorems, commit cf84d48d5d1f055a50680fc29f5047e97f87b230. -/

namespace JR13

open Finset
open Puncture (V normal)
open TLS09 (Avoid X Y modulus)

def IsLegacy (r : ℕ) : Prop := r < 1124 ∨ r = 1132

instance (r : ℕ) : Decidable (IsLegacy r) := by
  unfold IsLegacy
  infer_instance

def oldIndex (r : ℕ) := if r = 1132 then 1130 else r

lemma oldIndex_mem {r : ℕ} (h : IsLegacy r) : oldIndex r ∈ TLS09.I := by
  apply mem_range.mpr
  rcases h with h | rfl
  · simpa [oldIndex, show r ≠ 1132 by omega] using (show r < 1131 by omega)
  · decide

lemma oldIndex_eq {r s : ℕ} (hr : IsLegacy r) (hs : IsLegacy s) :
    oldIndex r = oldIndex s ↔ r = s := by
  by_cases er : r = 1132 <;> by_cases es : s = 1132 <;>
    simp_all [oldIndex,IsLegacy] <;> omega

lemma oldIndex_lt {r k : ℕ} (hk : k ≤ 140) : oldIndex r < k ↔ r < k := by
  unfold oldIndex
  split <;> omega

lemma oldIndex_small {r k : ℕ} (hk : k < 140) : oldIndex r = k ↔ r = k := by
  unfold oldIndex
  split <;> omega

private lemma old_parent {r : ℕ} (hr : IsLegacy r) : par r = TLS09.par (oldIndex r) := by
  rcases hr with h | rfl
  · simp [parent,oldIndex,h,show r ≠ 1132 by omega]
  · decide

lemma old_coefficient {r : ℕ} (hr : IsLegacy r) (j : Fin 4) :
    coefficient r j = 2 * TLS09.vec (oldIndex r) j := by
  rcases hr with h | rfl
  · simp [coefficient,oldIndex,h,show r ≠ 1132 by omega]
  · rfl

private lemma old_bv {r : ℕ} (hr : IsLegacy r) (u : Bool) (j : Fin 4) :
    bv r u j = 2 * TLS09.bv (oldIndex r) u j := by
  have hp : par r < 140 := by rw [old_parent hr]; exact TLS09.par_lt (oldIndex_mem hr)
  have hp' : IsLegacy (par r) := Or.inl (by omega)
  have hi : oldIndex (par r) = TLS09.par (oldIndex r) := by
    rw [show oldIndex (par r) = par r by simp [oldIndex,show par r ≠ 1132 by omega],
      old_parent hr]
  cases u <;> simp [bv,TLS09.bv,old_coefficient hr j,old_coefficient hp' j,hi] <;> ring

private lemma old_normal {a b c : ℕ} (ha : IsLegacy a) (hb : IsLegacy b) (hc : IsLegacy c)
    (u v w : Bool) (j : Fin 4) :
    normal (bv a u) (bv b v) (bv c w) j =
      8 * normal (TLS09.bv (oldIndex a) u) (TLS09.bv (oldIndex b) v)
        (TLS09.bv (oldIndex c) w) j := by
  fin_cases j <;> simp [Puncture.normal,Puncture.minor,old_bv ha,old_bv hb,old_bv hc] <;> ring

private lemma no_dvd_sixteen {t : ℤ} (h : ¬modulus ∣ t) : ¬modulus ∣ 16 * t := by
  rintro ⟨q,hq⟩
  apply h
  refine ⟨116586106 * q - 15 * t,?_⟩
  change 16 * t = 124358513 * q at hq
  change t = 124358513 * (116586106 * q - 15 * t)
  omega

private lemma old_avoid {a b c r : ℕ}
    (ha : IsLegacy a) (hb : IsLegacy b) (hc : IsLegacy c) (hr : IsLegacy r) :
    Avoid (oldIndex a) (oldIndex b) (oldIndex c) (oldIndex r) ↔ Avoid a b c r := by
  simp only [Avoid,ne_eq,oldIndex_eq hr ha,oldIndex_eq hr hb,oldIndex_eq hr hc]

def LegacyRootChecks : Prop := ∀ i ∈ TLS09.I, TLS09.rootTest i = true

lemma legacy_residues (rootChecks : LegacyRootChecks)
    {a b c r : ℕ} (ha : IsLegacy a) (hb : IsLegacy b)
    (hc : IsLegacy c) (hr : IsLegacy r) (hne : r ≠ 4)
    (hab : par a < par b) (hbc : par b < par c)
    (ab : ¬Disjoint (TLS09.R (oldIndex a)) (TLS09.R (oldIndex b)))
    (bc : ¬Disjoint (TLS09.R (oldIndex b)) (TLS09.R (oldIndex c)))
    (ac : ¬Disjoint (TLS09.R (oldIndex a)) (TLS09.R (oldIndex c)))
    {u v w : Bool} (hu : u = true → 140 ≤ a)
    (hv : v = true → 140 ≤ b) (hw : w = true → 140 ≤ c) :
    Residues a b c r u v w := by
  have ha' := oldIndex_mem ha
  have hb' := oldIndex_mem hb
  have hc' := oldIndex_mem hc
  have hr' := oldIndex_mem hr
  have ht := TLS09.tested ha' hb' hc'
    (by simpa only [old_parent ha,old_parent hb] using hab)
    (by simpa only [old_parent hb,old_parent hc] using hbc) ab bc ac
    (rootChecks _ ha')
  have high {i : ℕ} {b : Bool} (h : b = true → 140 ≤ i) (hb : b = true) :
      140 ≤ oldIndex i := by
    exact Nat.le_of_not_gt fun hn => (h hb).not_gt ((oldIndex_lt (k := 140) le_rfl).mp hn)
  have tested := TLS09.checked_words ht (high hu) (high hv) (high hw)
  obtain ⟨x,y,z⟩ := TLS09.residues tested hr' (fun h => hne ((oldIndex_small (by decide)).mp h))
  let n := normal (bv a u) (bv b v) (bv c w)
  let m := normal (TLS09.bv (oldIndex a) u) (TLS09.bv (oldIndex b) v)
    (TLS09.bv (oldIndex c) w)
  have ex : X n (coefficient r) = 16 * X m (TLS09.vec (oldIndex r)) := by
    simp only [n,m,TLS09.first_xy,old_normal ha hb hc,old_coefficient hr]
    ring
  have ey : Y n (coefficient r) = 16 * Y m (TLS09.vec (oldIndex r)) := by
    simp only [n,m,TLS09.last_xy,old_normal ha hb hc,old_coefficient hr]
    ring
  change ((r < 3 → Avoid a b c r) → (r = 3 → Avoid a b c 4) →
    ¬modulus ∣ X n (coefficient r)) ∧ (3 ≤ r → ¬modulus ∣ Y n (coefficient r)) ∧
    (Avoid a b c r → ¬modulus ∣ X n (coefficient r) + Y n (coefficient r))
  refine ⟨?_,?_,?_⟩
  · intro h1 h2
    rw [ex]
    apply no_dvd_sixteen
    apply x
    · intro h
      exact (old_avoid ha hb hc hr).mpr (h1 ((oldIndex_lt (by decide)).mp h))
    · intro h
      have h4 : IsLegacy 4 := by decide
      simpa [oldIndex] using
        (old_avoid ha hb hc h4).mpr (h2 ((oldIndex_small (by decide)).mp h))
  · intro h
    rw [ey]
    exact no_dvd_sixteen (y (Nat.le_of_not_gt fun hn => h.not_gt ((oldIndex_lt (by decide)).mp hn)))
  · intro h
    rw [ex,ey,← mul_add]
    exact no_dvd_sixteen (z ((old_avoid ha hb hc hr).mpr h))

end JR13
