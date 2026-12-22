import Conjectures.Goldbach.ZwsAllSpectral.Reflect03

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

section
namespace SignedReflection.Reciprocal.Micro.Joint.Fold
theorem tri21 (P : ℕ → Prop)
    (a0 : ∀ i : Fin 3, P i.val)
    (a1 : ∀ i : Fin 3, P (i.val+3))
    (a2 : ∀ i : Fin 3, P (i.val+6))
    (a3 : ∀ i : Fin 3, P (i.val+9))
    (a4 : ∀ i : Fin 3, P (i.val+12))
    (a5 : ∀ i : Fin 3, P (i.val+15))
    (a6 : ∀ i : Fin 3, P (i.val+18))
    (i : Fin 21) : P i.val := by
  by_cases h0 : i.val < 3
  · exact a0 ⟨i.val,h0⟩
  by_cases h1 : i.val < 6
  · have h := a1 ⟨i.val-3,by omega⟩
    change P (i.val-3+3) at h
    rwa [Nat.sub_add_cancel (by omega : 3 ≤ i.val)] at h
  by_cases h2 : i.val < 9
  · have h := a2 ⟨i.val-6,by omega⟩
    change P (i.val-6+6) at h
    rwa [Nat.sub_add_cancel (by omega : 6 ≤ i.val)] at h
  by_cases h3 : i.val < 12
  · have h := a3 ⟨i.val-9,by omega⟩
    change P (i.val-9+9) at h
    rwa [Nat.sub_add_cancel (by omega : 9 ≤ i.val)] at h
  by_cases h4 : i.val < 15
  · have h := a4 ⟨i.val-12,by omega⟩
    change P (i.val-12+12) at h
    rwa [Nat.sub_add_cancel (by omega : 12 ≤ i.val)] at h
  by_cases h5 : i.val < 18
  · have h := a5 ⟨i.val-15,by omega⟩
    change P (i.val-15+15) at h
    rwa [Nat.sub_add_cancel (by omega : 15 ≤ i.val)] at h
  have h := a6 ⟨i.val-18,by omega⟩
  change P (i.val-18+18) at h
  rwa [Nat.sub_add_cancel (by omega : 18 ≤ i.val)] at h
end SignedReflection.Reciprocal.Micro.Joint.Fold
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Fold.Domain
def seed (j : ℕ) := if j % 2 = 0 then j+105 else j
def code (p : ℕ) := p + 4194304 * estimate p
def entry (j p : ℕ) : Bool :=
  let k := Seq.binOf (code p)
  decide (Seq.primeOf (code p) = p ∧ 2048 < p ∧ Nat.gcd p (Nat.factorial 2048) = 1 ∧
    cls p = j ∧ k < 975 ∧ edge k ≤ p ∧ p < edge (k+1) ∧
    S*S < p * Seq.low k ∧ p * Seq.high (k+1) ≤ S*S)
def scan (j bits p : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => (decide (bits % 2=0) || entry j p) && scan j (bits >>> 1) (p+210) n
def sheet (j : ℕ) : Prop :=
  ∀ w : Fin 77, scan j (hiBits j >>> (256*w.val)) (seed j+210*(256*w.val)) 256 = true
def Signed : Prop := ∀ j : Fin 105, hiBits j.val ≠ 0 → sheet j.val
set_option maxHeartbeats 12000000 in
lemma increasing : ∀ i : Fin 975, edge i.val ≤ edge (i.val+1) := by decide +kernel
lemma mono {i k : ℕ} (h : i ≤ k) (hk : k ≤ 975) : edge i ≤ edge k := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k h ih =>
    exact (ih (by omega)).trans (increasing ⟨k,by omega⟩)
lemma scan_spec {j bits p i n : ℕ} (h : scan j bits p n = true) (hi : i < n)
    (hb : (bits >>> i) % 2 ≠ 0) : entry j (p+210*i) = true := by
  induction n generalizing bits p i with
  | zero => omega
  | succ n ih =>
    rw [scan,Bool.and_eq_true] at h
    rcases i with _|i
    · rw [Nat.shiftRight_zero] at hb
      simpa [hb] using h.1
    have hx : ((bits >>> 1) >>> i) % 2 ≠ 0 := by
      rw [←Nat.shiftRight_add,Nat.add_comm 1]
      exact hb
    rw [show p+210*(i+1)=p+210+210*i by omega]
    exact ih h.2 (by omega) hx
lemma sheet_spec {j i : ℕ} (h : sheet j) (hi : i < 77*256)
    (hb : (hiBits j >>> i) % 2 ≠ 0) : entry j (seed j+210*i) = true := by
  have hw := h ⟨i/256,by omega⟩
  dsimp only at hw
  have ht : ((hiBits j >>> (256*(i/256))) >>> (i % 256)) % 2 ≠ 0 := by
    rw [←Nat.shiftRight_add,Nat.div_add_mod]
    exact hb
  rw [show seed j+210*i=seed j+210*(256*(i/256))+210*(i % 256) by omega]
  exact scan_spec hw (Nat.mod_lt _ (by decide)) ht
lemma valid_entry {a : Seq.Book} {u j i : ℕ}
    (hv : entry j i = true) (hm : i  %  a.q = u+1)
    (hl : edge a.y ≤ i) (hu : i < edge a.top ∨ 975 ≤ a.top) (hy : a.y ≤ 975) :
    Seq.primeOf (code i) = i ∧ Seq.valid a u j (code i) = true := by
  simp only [entry,decide_eq_true_eq] at hv
  obtain ⟨he,h1,hg,hj,hk,h2,h3,hd,hh⟩ := hv
  have hc : a.y ≤ Seq.binOf (code i) := by
    by_contra! hn
    exact (not_lt.mpr ((mono hn hy).trans hl)) h3
  have ht : Seq.binOf (code i) < a.top := by
    by_contra! hn
    rcases hu with hu|hu
    · exact (not_lt.mpr ((mono hn hk.le).trans h2)) hu
    omega
  refine ⟨he,?_⟩
  simp only [Seq.valid,he,decide_eq_true_eq]
  exact ⟨h1,hg,hj,hm,hc,ht,by omega,hd,hh⟩
def endIndex (h j : ℕ) := (edge h+209-seed j)/210
def startIndex (l q u j : ℕ) :=
  let r := if q = 143 then u % 10+1+11*((u/10+26-u % 10)*6 % 13) else u+1
  let i := endIndex l j
  i+((r+q-(seed j+210*i) % q)*invWheel q) % q
def stageCheck (l h q u j : ℕ) : Bool :=
  let i := startIndex l q u j
  let z := endIndex h j
  decide (edge l ≤ seed j+210*i ∧ (seed j+210*i) % q=u+1 ∧
          z ≤ 77*256 ∧ seed j+210*z < edge h + 210)
def Group (l h q : ℕ) : Prop :=
  ∀ u : Fin (q-1), ∀ j : Fin 105, stageCheck l h q u.val j.val = true
lemma steps {q z i k : ℕ} (hq : 0 < q)
    (hk : k < (z-i+q-1)/q) : i+q*k < z := by
  have ht := (Nat.le_div_iff_mul_le hq).mp (show k+1 ≤ (z-i+q-1)/q from hk)
  rw [Nat.succ_mul,Nat.mul_comm k] at ht
  omega
set_option maxHeartbeats 3000000 in
lemma walk {a : Seq.Book} {j u z n h i lo : ℕ}
    (hs : sheet j) (hq : 0 < a.q)
    (hz : z ≤ 77*256) (hw : seed j+210*z < edge h+210)
    (ha : h ≤ a.top) (hy : a.y ≤ 975)
    (hl : edge a.y ≤ seed j+210*i) (hm : (seed j+210*i) % a.q = u+1)
    (hp : lo < seed j+210*i)
    (bound : ∀ k < n, i+a.q*k < z) :
    Seq.check a u j lo (collect (210*a.q) a.q 4194304 (hiBits j >>> i)
      (seed j+210*i) n) = true := by
  induction n generalizing i lo with
  | zero => rfl
  | succ n ih =>
    have h0 := bound 0 (by omega)
    rw [Nat.mul_zero,Nat.add_zero] at h0
    have hx : seed j+210*(i+a.q) = seed j+210*i+210*a.q := by ring
    have ht : (seed j+210*(i+a.q)) % a.q=u+1 := by
      rw [hx,Nat.add_mul_mod_self_right,hm]
    have htail (v : ℕ) (hv : v < seed j+210*(i+a.q)) :
        Seq.check a u j v (collect (210*a.q) a.q 4194304 ((hiBits j >>> i) >>> a.q)
          (seed j+210*i+210*a.q) n) = true := by
      rw [←Nat.shiftRight_add,←hx]
      refine ih (by omega) ht hv ?_
      intro k hk
      have hh := bound (k+1) (by omega)
      rw [Nat.mul_succ] at hh
      omega
    rw [collect]
    split
    · exact htail _ (by omega)
    rename_i hb
    have hu : seed j+210*i < edge h := by omega
    have he : seed j+210*i < edge a.top ∨ 975 ≤ a.top := by
      by_cases ht' : a.top ≤ 975
      · exact Or.inl (hu.trans_le (mono ha ht'))
      exact Or.inr (by omega)
    obtain ⟨hv,hw'⟩ := valid_entry (sheet_spec hs (by omega : i < 77*256) hb) hm hl he hy
    rw [Seq.check,Bool.and_eq_true,Bool.and_eq_true]
    refine ⟨⟨decide_eq_true (show lo < Seq.primeOf (code (seed j+210*i)) by rw [hv]; exact hp),hw'⟩,?_⟩
    exact htail _ (show Seq.primeOf (code (seed j+210*i)) < _ by rw [hv]; omega)
set_option maxHeartbeats 1800000 in
theorem restore (H : Signed) {a : Seq.Book} {l h : ℕ}
    (hb : a.extra = stage l h a.q)
    (hq : 0 < a.q) (hl : a.y ≤ l) (lh : l ≤ h) (hd : h ≤ 975) (ha : h ≤ a.top)
    (hg : Group l h a.q) : Seq.Checked a := by
  intro u j
  rw [hb]
  by_cases hn : hiBits j.val = 0
  · simp [stage,traceRow,hn,Seq.check]
  have hi := hg u j
  simp only [stageCheck,decide_eq_true_eq] at hi
  obtain ⟨h1,h2,h3,h4⟩ := hi
  rw [stage,traceRow,ite_eq_right hn]
  have hp : 0 < edge l := lt_of_lt_of_le (by decide : 0 < edge 0) (mono (Nat.zero_le l) (by omega))
  exact walk (H j hn) hq h3 h4 ha (by omega) ((mono hl (by omega)).trans h1)
    h2 (hp.trans_le h1) (fun _ hk => steps hq hk)
end SignedReflection.Reciprocal.Micro.Joint.Fold.Domain
end
