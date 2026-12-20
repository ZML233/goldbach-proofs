import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.Target
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.Reflection
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.Factors
import Mathlib.Data.List.Range
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
Two-center tables for GN06. Each source has a prescribed least prime
factor on both sides. The first command uses factor 3. The two resulting
offsets 2 and 4 feed the first ordered row; subsequent rows use four
sources. No outgoing labels are needed for the last row.
-/

namespace GN06.Centers

/-- Both coordinates have the prescribed least prime factor. -/
def Label (n y p : ℕ) : Prop := y.minFac = p ∧ (n - y).minFac = p

/-- Ordered centers. Numerical order and separation are not assumed. -/
structure Row where
  first : ℕ
  second : ℕ
  deriving DecidableEq

def Around (c a : ℕ) : Prop := a = c - 1 ∨ a = c + 1

/-- Offset a belongs to the row reached after j+1 commands. -/
def Layer (T : ℕ → Row) (j a : ℕ) : Prop :=
  if j = 0 then a = 2 ∨ a = 4
  else Around (T j).first a ∨ Around (T j).second a

/-- P a p tests the source at offset a with label p. The four rows
of the transition table use the prescribed crossing pattern. -/
def Transition (P : ℕ → ℕ → Prop) (A B : Row) : Prop :=
  P (A.first - 1) (B.first - (A.first - 1)) ∧
  P (A.second + 1) (B.first - (A.second + 1)) ∧
  P (A.first + 1) (B.second - (A.first + 1)) ∧
  P (A.second - 1) (B.second - (A.second - 1))

/-- Only T 1 through T b are inspected. At b=0 the condition is empty. -/
def Program (P : ℕ → ℕ → Prop) (b : ℕ) (T : ℕ → Row) : Prop :=
  (0 < b → P 2 ((T 1).first - 2) ∧ P 4 ((T 1).second - 4)) ∧
  ∀ j, 1 ≤ j → j < b → Transition P (T j) (T (j + 1))

def Table (n x b : ℕ) (T : ℕ → Row) : Prop :=
  Program (fun a p => Label n (x + a) p) b T

variable {n x y p d a b j k : ℕ} {T S R L : ℕ → Row} {P Q F G : ℕ → ℕ → Prop}

theorem Program.mono (h : Program P b T) (himp : ∀ a p, P a p → Q a p) :
    Program Q b T := by
  constructor
  · intro hb
    exact ⟨himp _ _ (h.1 hb).1, himp _ _ (h.1 hb).2⟩
  · intro j hj hj'
    obtain ⟨h1, h2, h3, h4⟩ := h.2 j hj hj'
    exact ⟨himp _ _ h1, himp _ _ h2, himp _ _ h3, himp _ _ h4⟩

theorem Program.congr (he : ∀ a p, P a p ↔ Q a p) :
    Program P b T ↔ Program Q b T :=
  ⟨fun h => h.mono (fun a p => (he a p).mp), fun h => h.mono (fun a p => (he a p).mpr)⟩

/-- Each source points to one center of the next row. -/
theorem Program.next (h : Program P b T) (hj : j < b) (ha : Layer T j a) :
    ∃ c, P a (c - a) ∧ ∀ t, Around c t → Layer T (j + 1) t := by
  have left (hp : P a ((T (j + 1)).first - a)) :
      ∃ c, P a (c - a) ∧ ∀ t, Around c t → Layer T (j + 1) t := by
    refine ⟨_, hp, ?_⟩
    intro t ht
    rw [Layer, ite_eq_right (by omega : ¬ j + 1 = 0)]
    exact .inl ht
  have right (hp : P a ((T (j + 1)).second - a)) :
      ∃ c, P a (c - a) ∧ ∀ t, Around c t → Layer T (j + 1) t := by
    refine ⟨_, hp, ?_⟩
    intro t ht
    rw [Layer, ite_eq_right (by omega : ¬ j + 1 = 0)]
    exact .inr ht
  by_cases h0 : j = 0
  · subst j
    rw [Layer, ite_eq_left rfl] at ha
    rcases ha with rfl | rfl
    · exact left (h.1 hj).1
    · exact right (h.1 hj).2
  · rw [Layer, ite_eq_right h0] at ha
    obtain ⟨h1, h2, h3, h4⟩ := h.2 j (by omega) hj
    rcases ha with (rfl | rfl) | (rfl | rfl)
    · exact left h1
    · exact right h3
    · exact right h4
    · exact left h2

/-- The offsets of a layer may be given by any predicate F j. This
form also accommodates parallel copies of rows and connecting layers
with more than two centers. -/
def Cover (P : ℕ → ℕ → Prop) (b : ℕ) (F : ℕ → ℕ → Prop) : Prop :=
  F 0 2 ∧ F 0 4 ∧ ∀ j < b, ∀ a, F j a →
    ∃ c, P a (c - a) ∧ ∀ t, Around c t → F (j + 1) t

def Labeled (n x b : ℕ) (F : ℕ → ℕ → Prop) : Prop :=
  Cover (fun a p => Label n (x + a) p) b F

theorem Program.cover (h : Program P b T) : Cover P b (Layer T) :=
  ⟨by simp [Layer], by simp [Layer], fun _ hj _ ha => h.next hj ha⟩

theorem Cover.mono (h : Cover P b F) (himp : ∀ a p, P a p → Q a p) : Cover Q b F := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro j hj a ha
  obtain ⟨c, hc, ht⟩ := h.2.2 j hj a ha
  exact ⟨c, himp _ _ hc, ht⟩

theorem Table.labeled (h : Table n x b T) : Labeled n x b (Layer T) := Program.cover h

theorem Label.reflect (h : Label n y p) (hy : Valid n y) : Label n (n - y) p := by
  rw [Label, Nat.sub_sub_self hy.le_n]
  exact ⟨h.2, h.1⟩

theorem Label.dvd (h : Label n y p) (hy : Valid n y) : p ∣ n := by
  have h1 : p ∣ y := h.1 ▸ Nat.minFac_dvd y
  have h2 : p ∣ n - y := h.2 ▸ Nat.minFac_dvd (n - y)
  exact (Nat.dvd_sub_iff_left hy.le_n h1).mp h2

/-- A pair of equal prime coordinates would equal (3,3). Therefore no
extra compositeness hypotheses on the labels are needed. -/
theorem Label.not_good (h : Label n y p) (hn : 6 < n) (ht : 3 ∣ n) (hy : Valid n y) :
    ¬ Good n y := by
  intro hg
  have h1 := hg.1.minFac_eq
  have h2 := hg.2.minFac_eq
  have hp := h.1
  have hq := h.2
  have hu := hy.le_n
  have h3 : 3 ∣ y := by omega
  have := hg.1.eq_one_or_self_of_dvd _ h3
  omega

theorem Label.right_jump {i : ℕ} (h : Label n y p) (ht : y < jump n y i) :
    jump n y i = y + (p - 1) ∨ jump n y i = y + (p + 1) := by
  let u := if i < 4 then y else n - y
  let v := if i % 2 = 0 then u.minFac - 1 else u.minFac + 1
  let z := if i % 4 < 2 then y - v else y + v
  have hu : u.minFac = p := by unfold u; split; exact h.1; exact h.2
  have he : jump n y i = if u.Prime ∨ ¬ Valid n z then y else z := rfl
  rw [he] at ht ⊢
  split at ht
  · exact (Nat.lt_irrefl _ ht).elim
  · rename_i hg
    rw [ite_eq_right hg]
    unfold z v at ht ⊢
    rw [hu] at ht ⊢
    split_ifs at * <;> omega

/-- Natural subtraction in the label does not allow a backwards center:
the least prime factor is always positive. -/
theorem Label.to_center {c i : ℕ} (h : Label n (x + a) (c - a))
    (ht : x + a < jump n (x + a) i) :
    ∃ t, Around c t ∧ jump n (x + a) i = x + t := by
  have hp := Nat.minFac_pos (x + a)
  have he := h.1
  rcases h.right_jump ht with hj | hj
  · exact ⟨c - 1, .inl rfl, by omega⟩
  · exact ⟨c + 1, .inr rfl, by omega⟩

theorem Labeled.next (h : Labeled n x b F) (hj : j < b) (ha : F j a)
    {i : ℕ} (ht : x + a < jump n (x + a) i) :
    ∃ t, F (j + 1) t ∧ jump n (x + a) i = x + t := by
  obtain ⟨c, hc, hdest⟩ := h.2.2 j hj a ha
  obtain ⟨t, ht', he⟩ := Label.to_center hc ht
  exact ⟨t, hdest t ht', he⟩

theorem Labeled.no_goal (h : Labeled n x b F) (hn : 6 < n) (h3 : 3 ∣ n)
    (hj : j < b) (ha : F j a) (hv : Valid n (x + a)) : ¬ Good n (x + a) := by
  obtain ⟨_, hc, _⟩ := h.2.2 j hj a ha
  exact Label.not_good hc hn h3 hv

/-- Track a strict initial segment, including the optional first landing beyond
the budget. In particular the point after b commands is in layer b-1. -/
theorem Labeled.trace_right {f : ℕ → ℕ} (h : Labeled n x b F) (h0 : Label n x 3)
    (hj : j ≤ b) (hf : f 0 = x) (hm : ∀ k < j + 1, ∃ i < 8, f (k + 1) = jump n (f k) i)
    (hd : ∀ k < j + 1, f k < f (k + 1)) : ∃ a, F j a ∧ f (j + 1) = x + a := by
  induction j with
  | zero =>
    obtain ⟨i, _, hi⟩ := hm 0 (by omega)
    have hlt := hd 0 (by omega)
    rw [hi, hf] at hlt ⊢
    rcases h0.right_jump hlt with he | he
    · exact ⟨2, h.1, he⟩
    · exact ⟨4, h.2.1, he⟩
  | succ j ih =>
    obtain ⟨a, ha, he⟩ := ih (by omega) (fun k hk => hm k (by omega))
      (fun k hk => hd k (by omega))
    obtain ⟨i, _, hi⟩ := hm (j+1) (by omega)
    have hlt := hd (j+1) (by omega)
    rw [hi, he] at hlt ⊢
    exact h.next (by omega) ha hlt

theorem Labeled.trace_left {f : ℕ → ℕ} (h : Labeled n (n-x) b F)
    (he : Even n) (hx : Valid n x) (h0 : Label n x 3) (hj : j ≤ b)
    (hf : f 0 = x) (hm : ∀ k < j + 1, ∃ i < 8, f (k + 1) = jump n (f k) i)
    (hd : ∀ k < j + 1, f (k + 1) < f k) : ∃ a, F j a ∧ f (j + 1) + a = x := by
  have hv (k : ℕ) (hk : k ≤ j + 1) : Valid n (f k) :=
    (path_displacement (b := k) (f := f) (by rwa [hf])
      (fun t ht => hm t (by omega))).1
  let g (k : ℕ) := n - f k
  have hm' (k : ℕ) (hk : k < j + 1) : ∃ i < 8, g (k + 1) = jump n (g k) i := by
    obtain ⟨i, hi, heq⟩ := hm k hk
    refine ⟨reflectCmd i, (reflectCmd_spec hi).1, ?_⟩
    unfold g
    rw [heq, jump_reflect he (hv k hk.le) hi]
  have hd' (k : ℕ) (hk : k < j + 1) : g k < g (k + 1) := by
    have hu := (hv k hk.le).le_n
    have hl := hd k hk
    unfold g
    omega
  obtain ⟨a, ha, heq⟩ := h.trace_right (h0.reflect hx) hj
    (show g 0 = n - x by unfold g; rw [hf]) hm' hd'
  have hu := (hv (j+1) le_rfl).le_n
  have hl := hx.le_n
  unfold g at heq
  exact ⟨a, ha, by omega⟩

/-- A source in layer j has already spent j+1 commands. -/
theorem Labeled.no_tail (h : Labeled n x b F) (hn : 6 < n) (h3 : 3 ∣ n)
    (ha : F j a) (hv : Valid n (x + a)) (hb : j + k < b) :
    ¬ Can n true k (x + a) := by
  induction k generalizing j a with
  | zero => exact h.no_goal hn h3 (by omega) ha hv
  | succ k ih =>
    rw [Can]
    rintro (hg | ⟨i, _, ht, hc⟩)
    · exact h.no_goal hn h3 (by omega) ha hv hg
    · obtain ⟨t, ht', he⟩ := h.next (j := j) (by omega) ha (i := i) ht
      have hv' := hv.jump i
      rw [he] at hv' hc
      exact ih ht' hv' (by omega) hc

theorem Labeled.no_right (h : Labeled n x b F) (hn : 6 < n) (hx : Valid n x)
    (h0 : Label n x 3) : ¬ Can n true b x := by
  have h3 := h0.dvd hx
  cases b with
  | zero => exact h0.not_good hn h3 hx
  | succ b =>
    rw [Can]
    rintro (hg | ⟨i, _, ht, hc⟩)
    · exact h0.not_good hn h3 hx hg
    · have hv := hx.jump i
      rcases h0.right_jump (i := i) ht with he | he
      · rw [he] at hv hc
        exact h.no_tail hn h3 (j := 0) (a := 2) h.1 hv (by omega) hc
      · rw [he] at hv hc
        exact h.no_tail hn h3 (j := 0) (a := 4) h.2.1 hv (by omega) hc

theorem Table.no_right (h : Table n x b T) (hn : 6 < n) (hx : Valid n x)
    (h0 : Label n x 3) : ¬ Can n true b x :=
  h.labeled.no_right hn hx h0

theorem layers_fail (hn : 6 < n) (he : Even n) (hx : Valid n x) (h0 : Label n x 3)
    (hr : Labeled n x b F) (hl : Labeled n (n - x) b G) :
    ¬ Can n true b x ∧ ¬ Can n false b x :=
  ⟨hr.no_right hn hx h0, fun hc => hl.no_right hn (hx.reflect he) (h0.reflect hx)
    (hc.reflect he hx)⟩

/-- The decreasing table is read as an increasing one from n-x. -/
theorem both_fail (hn : 6 < n) (he : Even n) (hx : Valid n x) (h0 : Label n x 3)
    (hr : Table n x b R) (hl : Table n (n - x) b L) :
    ¬ Can n true b x ∧ ¬ Can n false b x :=
  layers_fail hn he hx h0 hr.labeled hl.labeled

theorem not_works (hn : 6 < n) (he : Even n) (hx : Valid n x) (h0 : Label n x 3)
    (hr : Table n x b R) (hl : Table n (n - x) b L) : ¬ Works n b := by
  have h := both_fail hn he hx h0 hr hl
  exact fun hw => (hw x hx).elim h.1 h.2

theorem refute_of_tables (hn : 16384 ≤ n) (he : Even n) (hx : Valid n x)
    (h0 : Label n x 3) (hr : Table n x b R) (hl : Table n (n - x) b L)
    (hb : Nat.log 2 n ≤ b) : ¬ Frozen := by
  have h := both_fail (by omega) he hx h0 hr hl
  exact refute hn he hx (fun hc => h.1 (hc.mono hb)) (fun hc => h.2 (hc.mono hb))

/-! Different ordered row records cannot describe the same n and x. -/

private theorem row_eq {A B : Row} (h1 : A.first = B.first) (h2 : A.second = B.second) :
    A = B := by
  cases A
  cases B
  simp_all

private theorem determines {c c' : ℕ} (h : Label n (x + a) (c - a))
    (h' : Label n (x + a) (c' - a)) : c = c' := by
  have h1 := h.1
  have h2 := h'.1
  have hp := Nat.minFac_pos (x + a)
  omega

/-- Only the first center of the preceding row is needed for decoding. -/
theorem Table.unique (h : Table n x b T) (h' : Table n x b S)
    (hl : 1 ≤ j) (hu : j ≤ b) : T j = S j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hj : j = 0
    · subst j
      obtain ⟨ha, hb⟩ := h.1 hu
      obtain ⟨ha', hb'⟩ := h'.1 hu
      exact row_eq (determines ha ha') (determines hb hb')
    have he := ih (by omega) (by omega)
    have ht := h.2 j (by omega) (by omega)
    have hs := h'.2 j (by omega) (by omega)
    rw [he] at ht
    exact row_eq (determines ht.1 hs.1) (determines ht.2.2.1 hs.2.2.1)

/-! Arithmetic certificates for a compressed modulus. -/

variable {M r q : ℕ}

private theorem least_iff (hy : 2 ≤ y) :
    y.minFac = p ↔ p.Prime ∧ p ∣ y ∧ ∀ q : ℕ, q.Prime → q < p → ¬ q ∣ y := by
  constructor
  · rintro rfl
    refine ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _, ?_⟩
    exact fun _ hq hlt hd => (Nat.not_le_of_lt hlt) (Nat.minFac_le_of_dvd hq.two_le hd)
  · rintro ⟨hp, hd, h⟩
    apply Nat.le_antisymm (Nat.minFac_le_of_dvd hp.two_le hd)
    exact le_of_not_gt (fun hlt => h _ (Nat.minFac_prime (by omega)) hlt (Nat.minFac_dvd _))

theorem label_iff (hy : Valid n y) :
    Label n y p ↔ p.Prime ∧ p ∣ n ∧ p ∣ y ∧
      ∀ q : ℕ, q.Prime → q < p → ¬ q ∣ y ∧ ¬ q ∣ n - y := by
  have hl : 2 ≤ y := by unfold Valid at hy; omega
  have hu : 2 ≤ n - y := by unfold Valid at hy; omega
  constructor
  · intro h
    obtain ⟨hp, hd, h1⟩ := (least_iff hl).mp h.1
    have h2 := ((least_iff hu).mp h.2).2.2
    exact ⟨hp, h.dvd hy, hd, fun q hq hlt => ⟨h1 q hq hlt, h2 q hq hlt⟩⟩
  · rintro ⟨hp, hn, hd, h⟩
    have hd' := (Nat.dvd_sub_iff_right hy.le_n hn).mpr hd
    exact ⟨(least_iff hl).mpr ⟨hp, hd, fun q hq hlt => (h q hq hlt).1⟩,
      (least_iff hu).mpr ⟨hp, hd', fun q hq hlt => (h q hq hlt).2⟩⟩

theorem label_three_iff (he : Even n) (hx : Valid n x) :
    Label n x 3 ↔ 3 ∣ n ∧ 3 ∣ x := by
  rw [label_iff hx]
  constructor
  · exact fun h => ⟨h.2.1, h.2.2.1⟩
  · rintro ⟨hn, ht⟩
    refine ⟨Nat.prime_three, hn, ht, ?_⟩
    intro q hq hlt
    have h2 := hq.two_le
    have hq2 : q = 2 := by omega
    subst q
    have ho := hx.2.2
    have ho' := (hx.reflect he).2.2
    omega

/-- r represents the source y modulo M. For primes in M one residue
test suffices. Primes outside M require two separate exclusions. -/
def Sift (M n r y p : ℕ) : Prop :=
  p.Prime ∧ p ∣ M ∧ p ∣ r ∧
  (∀ q : ℕ, q.Prime → q < p → q ∣ M → ¬ q ∣ r) ∧
  (∀ q : ℕ, q.Prime → q < p → ¬ q ∣ M → ¬ q ∣ y ∧ ¬ q ∣ n - y)

theorem dvd_of_residue (hr : y % M = r % M) (hq : q ∣ M) : q ∣ y ↔ q ∣ r := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
    ← Nat.mod_mod_of_dvd y hq, ← Nat.mod_mod_of_dvd r hq, hr]

theorem sift_iff (hM : M ∣ n) (hy : Valid n y) (hr : y % M = r % M) :
    Sift M n r y p ↔ p ∣ M ∧ Label n y p := by
  rw [label_iff hy]
  constructor
  · rintro ⟨hp, hpm, hpr, hsmall, hrest⟩
    refine ⟨hpm, hp, hpm.trans hM, (dvd_of_residue hr hpm).mpr hpr, ?_⟩
    intro q hq hlt
    by_cases hm : q ∣ M
    · have hqy : ¬ q ∣ y := fun hd => hsmall q hq hlt hm ((dvd_of_residue hr hm).mp hd)
      exact ⟨hqy, fun hd => hqy ((Nat.dvd_sub_iff_right hy.le_n (hm.trans hM)).mp hd)⟩
    · exact hrest q hq hlt hm
  · rintro ⟨hpm, hp, _, hpy, h⟩
    refine ⟨hp, hpm, (dvd_of_residue hr hpm).mp hpy, ?_, fun q hq hlt _ => h q hq hlt⟩
    exact fun q hq hlt hqm hdr => (h q hq hlt).1 ((dvd_of_residue hr hqm).mpr hdr)

/-- No separate sieve is needed for a label if all smaller primes divide M. -/
theorem full_modulus_iff (hM : M ∣ n) (hy : Valid n y) (hr : y % M = r % M)
    (hpm : p ∣ M) (hfull : ∀ q : ℕ, q.Prime → q < p → q ∣ M) :
    Label n y p ↔ p.Prime ∧ p ∣ r ∧ ∀ q : ℕ, q.Prime → q < p → ¬ q ∣ r := by
  have hs := sift_iff (p := p) hM hy hr
  rw [and_iff_right hpm] at hs
  rw [← hs]
  constructor
  · rintro ⟨hp, _, hd, h, _⟩
    exact ⟨hp, hd, fun q hq hlt => h q hq hlt (hfull q hq hlt)⟩
  · rintro ⟨hp, hd, h⟩
    exact ⟨hp, hpm, hd, fun q hq hlt _ => h q hq hlt,
      fun q hq hlt hne => (hne (hfull q hq hlt)).elim⟩

/-- Require the residue certificate at the exact source offsets in the table. -/
def Sifted (M n r x b : ℕ) (T : ℕ → Row) : Prop :=
  Program (fun a p => Valid n (x + a) ∧ Sift M n (r + a) (x + a) p) b T

theorem sifted_iff (hM : M ∣ n) (hr : x % M = r % M) :
    Sifted M n r x b T ↔
    Program (fun a p => Valid n (x + a) ∧ p ∣ M ∧ Label n (x + a) p) b T := by
  apply Program.congr
  intro a p
  apply and_congr_right
  exact fun hv => sift_iff hM hv (Nat.add_mod_eq_add_mod_right a hr)

theorem Sifted.table (h : Sifted M n r x b T) (hM : M ∣ n) (hr : x % M = r % M) :
    Table n x b T :=
  ((sifted_iff hM hr).mp h).mono (fun _ _ h' => h'.2.2)

theorem labeled_of_sifted_cover
    (h : Cover (fun a p => Valid n (x + a) ∧ Sift M n (r + a) (x + a) p) b F)
    (hM : M ∣ n) (hr : x % M = r % M) : Labeled n x b F :=
  h.mono (fun a _ h' =>
    ((sift_iff hM h'.1 (Nat.add_mod_eq_add_mod_right a hr)).mp h'.2).2)

theorem mirror_residue (hM : M ∣ n) (hx : x ≤ n)
    (hr : x % M = r % M) (hu : r ≤ M) : (n - x) % M = (M - r) % M := by
  have hz : (n - x + r) % M = 0 := by
    rw [Nat.add_mod_eq_add_mod_left _ hr.symm, Nat.sub_add_cancel hx]
    exact Nat.mod_eq_zero_of_dvd hM
  have h := Nat.add_mod_eq_add_mod_right (M-r) (hz.trans (Nat.zero_mod M).symm)
  rwa [Nat.zero_add, Nat.add_assoc, Nat.add_sub_of_le hu, Nat.add_mod_right] at h

theorem sifted_both_fail (hn : 6 < n) (he : Even n) (hx : Valid n x)
    (hM : M ∣ n) (hr : x % M = r % M) (hu : r ≤ M) (h0 : Sift M n r x 3)
    (hR : Sifted M n r x b R) (hL : Sifted M n (M-r) (n-x) b L) :
    ¬ Can n true b x ∧ ¬ Can n false b x :=
  both_fail hn he hx ((sift_iff hM hx hr).mp h0).2 (hR.table hM hr)
    (hL.table hM (mirror_residue hM hx.le_n hr hu))

theorem compressed_both_fail {ell u : ℕ} (hn : n = 4 * M * ell) (hx : x = r + M * u)
    (hM : 2 ∣ M) (hr : r < M) (hsize : 3 ≤ M * ell) (hu : ell ≤ u) (hu' : u < 3 * ell)
    (h0 : Sift M n r x 3) (hR : Sifted M n r x b R) (hL : Sifted M n (M-r) (n-x) b L) :
    Valid n x ∧ M * ell ≤ x ∧ x < 3 * (M * ell) ∧
    ¬ Can n true b x ∧ ¬ Can n false b x := by
  have hmul : M ∣ n := by
    rw [hn]
    exact dvd_mul_of_dvd_left (Nat.dvd_mul_left M 4) ell
  have hres : x % M = r % M := by rw [hx, Nat.add_mul_mod_self_left]
  have hodd : ¬ 2 ∣ x := fun h =>
    h0.2.2.2.1 2 Nat.prime_two (by decide) hM ((dvd_of_residue hres hM).mp h)
  have hn' : n = 4 * (M * ell) := by rw [hn, Nat.mul_assoc]
  have ha := Nat.mul_le_mul_left M hu
  have hb := Nat.mul_le_mul_left M (show u + 1 ≤ 3 * ell by omega)
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm M 3] at hb
  have hv : Valid n x := by unfold Valid; omega
  exact ⟨hv, by omega, by omega, sifted_both_fail (by omega) (by rw [Nat.even_iff]; omega)
    hv hmul hres hr.le h0 hR hL⟩

/-! A finite CRT construction when all smaller primes are included. -/

def modulus (s : Finset ℕ) : ℕ := ∏ q ∈ s, q

/-- v(q) is the chosen residue of the starting point modulo q. -/
def Prescribed (s : Finset ℕ) (v : ℕ → ℕ) (a p : ℕ) : Prop :=
  p ∈ s ∧ p ∣ v p + a ∧
  ∀ q : ℕ, q.Prime → q < p → q ∈ s ∧ ¬ q ∣ v q + a

def opposite (v : ℕ → ℕ) (q : ℕ) : ℕ := q - v q % q

/-- Conditions on offsets and residues only, before choosing x.
The modulus includes 2, so n will be twice the modulus. -/
def Plan (s : Finset ℕ) (v : ℕ → ℕ) (b : ℕ) (T : ℕ → Row) : Prop :=
  Program (fun a p => a % 2 = 0 ∧ 2 * (a + 3) ≤ modulus s ∧ Prescribed s v a p) b T

variable {s : Finset ℕ} {v : ℕ → ℕ}

theorem crt_residue (hs : ∀ q ∈ s, Nat.Prime q) (v : ℕ → ℕ) :
    ∃ r < modulus s, ∀ q ∈ s, r % q = v q % q := by
  have nz : ∀ q ∈ s, q ≠ 0 := fun q hq => (hs q hq).ne_zero
  have co : Set.Pairwise (s : Set ℕ) Nat.Coprime :=
    fun _ hp _ hq hne => (Nat.coprime_primes (hs _ hp) (hs _ hq)).mpr hne
  let t := Nat.chineseRemainderOfFinset v (fun q => q) s nz co
  exact ⟨t.val, Nat.chineseRemainderOfFinset_lt_prod v (fun q => q) nz co, t.property⟩

theorem Prescribed.label (h : Prescribed s v a p) (hs : ∀ q ∈ s, Nat.Prime q)
    (hm : ∀ q ∈ s, q ∣ n) (hr : ∀ q ∈ s, x % q = v q % q)
    (hy : Valid n (x + a)) : Label n (x + a) p := by
  have transport (q : ℕ) (hq : q ∈ s) : q ∣ x + a ↔ q ∣ v q + a :=
    dvd_of_residue (Nat.add_mod_eq_add_mod_right a (hr q hq)) (dvd_refl q)
  refine (label_iff hy).mpr ⟨hs p h.1, hm p h.1, (transport p h.1).mpr h.2.1, ?_⟩
  intro q hq hlt
  obtain ⟨hq', hnq⟩ := h.2.2 q hq hlt
  have hyq : ¬ q ∣ x + a := fun h' => hnq ((transport q hq').mp h')
  exact ⟨hyq, fun h' => hyq ((Nat.dvd_sub_iff_right hy.le_n (hm q hq')).mp h')⟩

theorem Plan.table (h : Plan s v b T) (hs : ∀ q ∈ s, Nat.Prime q)
    (hm : ∀ q ∈ s, q ∣ n) (hr : ∀ q ∈ s, x % q = v q % q)
    (hx : Valid n x) (hsize : 2 * x + modulus s ≤ 2 * n) : Table n x b T := by
  apply Program.mono h
  rintro a p ⟨ha, hb, hp⟩
  exact hp.label hs hm hr (by unfold Valid at *; omega)

/-- Convert two compatible residue plans into a single natural number
in the middle half of [0,n), with n = 2 * product of all listed primes. -/
theorem crt_realizes (hs : ∀ q ∈ s, Nat.Prime q) (hsize : 6 ≤ modulus s)
    (h0 : Prescribed s v 0 3) (hR : Plan s v b R) (hL : Plan s (opposite v) b L) :
    ∃ x, Valid (2 * modulus s) x ∧ modulus s ≤ 2 * x ∧ 2 * x < 3 * modulus s ∧
      (∀ q ∈ s, x % q = v q % q) ∧ Label (2 * modulus s) x 3 ∧
      Table (2 * modulus s) x b R ∧ Table (2 * modulus s) (2 * modulus s - x) b L := by
  obtain ⟨r, hr, hres⟩ := crt_residue hs v
  have hm (q : ℕ) (hq : q ∈ s) : q ∣ modulus s :=
    Finset.dvd_prod_of_mem (fun i => i) hq
  have hm' (q : ℕ) (hq : q ∈ s) : q ∣ 2 * modulus s :=
    (hm q hq).trans (Nat.dvd_mul_left _ 2)
  let x := if 2 * r < modulus s then r + modulus s else r
  have hlo : modulus s ≤ 2 * x := by unfold x; split <;> omega
  have hhi : 2 * x < 3 * modulus s := by unfold x; split <;> omega
  have hxres (q : ℕ) (hq : q ∈ s) : x % q = v q % q := by
    unfold x
    split
    · rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (hm q hq), Nat.add_zero, Nat.mod_mod]
      exact hres q hq
    · exact hres q hq
  obtain ⟨h2, hodd⟩ := h0.2.2 2 Nat.prime_two (by decide)
  have hx2 := hxres 2 h2
  have hv : Valid (2 * modulus s) x := by unfold Valid; omega
  have he : Even (2 * modulus s) := by rw [Nat.even_iff]; omega
  have hmirror (q : ℕ) (hq : q ∈ s) :
      (2 * modulus s - x) % q = opposite v q % q := by
    have hxq : x % q = v q % q % q := by rw [Nat.mod_mod, hxres q hq]
    exact mirror_residue (hm' q hq) hv.le_n hxq (Nat.mod_lt _ (hs _ hq).pos).le
  refine ⟨x, hv, hlo, hhi, hxres, ?_, hR.table hs hm' hxres hv (by omega),
    hL.table hs hm' hmirror (hv.reflect he) (by omega)⟩
  exact h0.label hs hm' hxres hv

theorem crt_both_fail (hs : ∀ q ∈ s, Nat.Prime q) (hsize : 6 ≤ modulus s)
    (h0 : Prescribed s v 0 3) (hR : Plan s v b R) (hL : Plan s (opposite v) b L) :
    ∃ x, Valid (2 * modulus s) x ∧ modulus s ≤ 2 * x ∧ 2 * x < 3 * modulus s ∧
      ¬ Can (2 * modulus s) true b x ∧ ¬ Can (2 * modulus s) false b x := by
  obtain ⟨x, hx, hlo, hhi, _, hstart, hr, hl⟩ := crt_realizes hs hsize h0 hR hL
  exact ⟨x, hx, hlo, hhi, both_fail (by omega) (by rw [Nat.even_iff]; omega) hx hstart hr hl⟩

/-! Finite counting: disjoint ordered records give distinct starts. -/

def DistinctOn {ι : Type*} (I : Finset ι) (b : ℕ) (X : ι → ℕ)
    (U V : ι → ℕ → Row) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, X i = X j →
    (∀ k, 1 ≤ k → k ≤ b → U i k = U j k) →
    (∀ k, 1 ≤ k → k ≤ b → V i k = V j k) → i = j

/-- Once collisions with identical row data have been excluded, the
remaining putative collisions are ruled out by the table decoder. -/
theorem tables_injective {ι : Type*} {I : Finset ι} {X : ι → ℕ} {U V : ι → ℕ → Row}
    (hR : ∀ i ∈ I, Table n (X i) b (U i)) (hL : ∀ i ∈ I, Table n (n - X i) b (V i))
    (hd : DistinctOn I b X U V) : Set.InjOn X I := by
  intro i hi j hj h
  have hr := hR i hi
  have hl := hL i hi
  rw [h] at hr hl
  exact hd i hi j hj h (fun _ hk hk' => hr.unique (hR j hj) hk hk')
    (fun _ hk hk' => hl.unique (hL j hj) hk hk')

/-- Distinct residue records, different row records, or both can be
used to count starting points for the same n. -/
theorem crt_many {ι : Type*} (I : Finset ι) (w : ι → ℕ → ℕ) (U V : ι → ℕ → Row)
    (hs : ∀ q ∈ s, Nat.Prime q) (hsize : 6 ≤ modulus s)
    (h0 : ∀ i, Prescribed s (w i) 0 3)
    (hR : ∀ i, Plan s (w i) b (U i)) (hL : ∀ i, Plan s (opposite (w i)) b (V i))
    (hsep : ∀ i ∈ I, ∀ j ∈ I, (∀ q ∈ s, w i q % q = w j q % q) →
      (∀ k, 1 ≤ k → k ≤ b → U i k = U j k) →
      (∀ k, 1 ≤ k → k ≤ b → V i k = V j k) → i = j) :
    ∃ W : Finset ℕ, W.card = I.card ∧ ∀ x ∈ W,
      Valid (2 * modulus s) x ∧ modulus s ≤ 2 * x ∧ 2 * x < 3 * modulus s ∧
      ¬ Can (2 * modulus s) true b x ∧ ¬ Can (2 * modulus s) false b x := by
  let sol (i : ι) := crt_realizes hs hsize (h0 i) (hR i) (hL i)
  let X (i : ι) := (sol i).choose
  have spec (i : ι) := (sol i).choose_spec
  have hd : DistinctOn I b X U V := by
    intro i hi j hj hij
    apply hsep i hi j hj
    intro q hq
    have hq1 : X i % q = w i q % q := (spec i).2.2.2.1 q hq
    have hq2 : X j % q = w j q % q := (spec j).2.2.2.1 q hq
    rw [← hq1, ← hq2, hij]
  have hinj := tables_injective (n := 2 * modulus s)
      (fun i _ => (spec i).2.2.2.2.2.1) (fun i _ => (spec i).2.2.2.2.2.2) hd
  refine ⟨I.image X, Finset.card_image_of_injOn hinj, ?_⟩
  intro x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hv, hlo, hhi, _, hstart, hr, hl⟩ := spec i
  exact ⟨hv, hlo, hhi, both_fail (by omega) (by rw [Nat.even_iff]; omega) hv hstart hr hl⟩

/-- For a fixed compressed modulus it suffices to distinguish the
multiple u and the two ordered row records. This includes many choices
of u for the same tables. -/
theorem compressed_many {ι : Type*} {ell : ℕ} (I : Finset ι) (r₀ u : ι → ℕ)
    (U V : ι → ℕ → Row) (hn : n = 4 * M * ell) (hM : 2 ∣ M) (hsize : 3 ≤ M * ell)
    (hr : ∀ i ∈ I, r₀ i < M) (hu : ∀ i ∈ I, ell ≤ u i ∧ u i < 3 * ell)
    (h0 : ∀ i ∈ I, Sift M n (r₀ i) (r₀ i + M * u i) 3)
    (hR : ∀ i ∈ I, Sifted M n (r₀ i) (r₀ i + M * u i) b (U i))
    (hL : ∀ i ∈ I, Sifted M n (M - r₀ i) (n - (r₀ i + M * u i)) b (V i))
    (hsep : DistinctOn I b u U V) :
    ∃ W : Finset ℕ, W.card = I.card ∧ ∀ x ∈ W,
      Valid n x ∧ M * ell ≤ x ∧ x < 3 * (M * ell) ∧
      ¬ Can n true b x ∧ ¬ Can n false b x := by
  let X (i : ι) := r₀ i + M * u i
  have spec (i : ι) (hi : i ∈ I) :=
    compressed_both_fail hn rfl hM (hr i hi) hsize (hu i hi).1 (hu i hi).2
      (h0 i hi) (hR i hi) (hL i hi)
  have hmul : M ∣ n := by
    rw [hn]
    exact dvd_mul_of_dvd_left (Nat.dvd_mul_left M 4) ell
  have hres (i : ι) : X i % M = r₀ i % M := Nat.add_mul_mod_self_left _ _ _
  have hq (i : ι) (hi : i ∈ I) : X i / M = u i := by
    have hlt := hr i hi
    rw [show X i = r₀ i + M * u i from rfl, Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt hlt, Nat.zero_add]
  have hd : DistinctOn I b X U V := by
    intro i hi j hj hij
    apply hsep i hi j hj
    rw [← hq i hi, ← hq j hj, hij]
  have hinj := tables_injective (n := n)
    (fun i hi => (hR i hi).table hmul (hres i))
    (fun i hi => (hL i hi).table hmul
      (mirror_residue hmul (spec i hi).1.le_n (hres i) (hr i hi).le)) hd
  refine ⟨I.image X, Finset.card_image_of_injOn hinj, ?_⟩
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  exact spec i hi

/-! Kernel-checkable input tables. The search bound is on the labels,
not on the (potentially very large) coordinates. -/

def checkProgram (test : ℕ → ℕ → Bool) (b : ℕ) (T : ℕ → Row) : Bool :=
  (decide (b = 0) || (test 2 ((T 1).first - 2) && test 4 ((T 1).second - 4))) &&
  (List.range b).all fun j =>
    decide (j = 0) ||
    (let A := T j
     let B := T (j + 1)
     test (A.first - 1) (B.first - (A.first - 1)) &&
     test (A.second + 1) (B.first - (A.second + 1)) &&
     test (A.first + 1) (B.second - (A.first + 1)) &&
     test (A.second - 1) (B.second - (A.second - 1)))

theorem checkProgram_iff {test : ℕ → ℕ → Bool} :
    checkProgram test b T = true ↔ Program (fun a p => test a p = true) b T := by
  simp only [checkProgram, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, Program, Transition, and_assoc]
  constructor
  · rintro ⟨h0, h⟩
    exact ⟨fun hb => h0.resolve_left (by omega), fun j hj hj' =>
      (h j hj').resolve_left (by omega)⟩
  · rintro ⟨h0, h⟩
    constructor
    · by_cases hb : b = 0
      · exact .inl hb
      · exact .inr (h0 (by omega))
    · intro j hj
      by_cases hj' : j = 0
      · exact .inl hj'
      · exact .inr (h j (by omega) hj)

/-- A missing factor is reported as 0, and never accepted as a label. -/
def checkLabel (h n y p : ℕ) : Bool :=
  decide (Valid n y ∧ 0 < p ∧ Fast.search y 2 h 0 = p ∧ Fast.search (n-y) 2 h 0 = p)

theorem checkLabel_iff {h : ℕ} :
    checkLabel h n y p = true ↔ Valid n y ∧ Label n y p ∧ p < 2 + 2 ^ h := by
  rw [checkLabel, decide_eq_true_eq]
  apply and_congr_right
  intro hv
  have hy := (Nat.minFac_prime (n := y) (by unfold Valid at hv; omega)).two_le
  have hy' := (Nat.minFac_prime (n := n-y) (by unfold Valid at hv; omega)).two_le
  rw [Fast.search_spec (by decide : 2 ≤ 2) hy,
    Fast.search_spec (by decide : 2 ≤ 2) hy', Label]
  split_ifs <;> omega

def checkTable (h n x b : ℕ) (T : ℕ → Row) : Bool :=
  checkProgram (fun a p => checkLabel h n (x + a) p) b T

theorem checkTable_iff {h : ℕ} :
    checkTable h n x b T = true ↔
    Program (fun a p => Valid n (x+a) ∧ Label n (x+a) p ∧ p < 2 + 2 ^ h) b T := by
  rw [checkTable, checkProgram_iff]
  exact Program.congr (fun _ _ => checkLabel_iff)

theorem table_of_check {h : ℕ} (hc : checkTable h n x b T = true) : Table n x b T :=
  (checkTable_iff.mp hc).mono (fun _ _ h' => h'.2.1)

theorem both_fail_of_check {h : ℕ} (hn : 6 < n) (he : Even n) (hx : Valid n x)
    (h0 : 3 ∣ n ∧ 3 ∣ x) (hr : checkTable h n x b R = true)
    (hl : checkTable h n (n-x) b L = true) :
    ¬ Can n true b x ∧ ¬ Can n false b x :=
  both_fail hn he hx ((label_three_iff he hx).mpr h0) (table_of_check hr) (table_of_check hl)

/-! One additional step only requires a non-goal at the final landings. -/

theorem Labeled.no_right_more (h : Labeled n x b F) (hn : 6 < n) (hx : Valid n x)
    (h0 : Label n x 3) (hlast : ∀ a, F b a → ¬ Good n (x+a)) :
    ¬ Can n true (b+1) x := by
  intro hc
  obtain ⟨t, ht, f, hf, hg, hm, hd⟩ := hc.path
  by_cases hu : t ≤ b
  · have hpath : Path n true b x := ⟨t, hu, f, hf, hg, hm, hd⟩
    exact h.no_right hn hx h0 hpath.can
  have he : t = b+1 := by omega
  subst t
  obtain ⟨a, ha, he⟩ := h.trace_right h0 le_rfl hf hm hd
  rw [he] at hg
  exact hlast a ha hg

theorem both_fail_more (hn : 6 < n) (he : Even n) (hx : Valid n x) (h0 : Label n x 3)
    (hr : Table n x b R) (hl : Table n (n - x) b L)
    (hr' : ∀ a, Layer R b a → ¬ Good n (x+a))
    (hl' : ∀ a, Layer L b a → ¬ Good n (n-x+a)) :
    ¬ Can n true (b+1) x ∧ ¬ Can n false (b+1) x :=
  ⟨hr.labeled.no_right_more hn hx h0 hr', fun hc =>
    hl.labeled.no_right_more hn (hx.reflect he) (h0.reflect hx) hl' (hc.reflect he hx)⟩

/-- Search for a positive proper divisor. A failed search never certifies a source. -/
def hasProper (h y : ℕ) : Bool :=
  let p := Fast.search y 2 h 0
  decide (0 < p ∧ p < y)

theorem not_prime_of_hasProper {h : ℕ} (hc : hasProper h y = true) : ¬ y.Prime := by
  intro hp
  have hmin : 2 ≤ y.minFac := hp.minFac_eq.symm ▸ hp.two_le
  unfold hasProper at hc
  dsimp only at hc
  rw [decide_eq_true_eq, Fast.search_spec (by decide : 2 ≤ 2) hmin, hp.minFac_eq] at hc
  split at hc <;> omega

def lastOffsets (b : ℕ) (T : ℕ → Row) : List ℕ :=
  if b = 0 then [2, 4] else
    [(T b).first - 1, (T b).first + 1, (T b).second - 1, (T b).second + 1]

theorem mem_lastOffsets : a ∈ lastOffsets b T ↔ Layer T b a := by
  by_cases hb : b = 0 <;> simp [lastOffsets, Layer, hb, Around, or_assoc]

def checkLast (h n x b : ℕ) (T : ℕ → Row) : Bool :=
  (lastOffsets b T).all fun a => hasProper h (x + a) || hasProper h (n - (x + a))

theorem not_good_of_checkLast {h : ℕ} (hc : checkLast h n x b T = true)
    (a : ℕ) (ha : Layer T b a) : ¬ Good n (x + a) := by
  intro hg
  have hp := List.all_eq_true.mp hc a (mem_lastOffsets.mpr ha)
  rw [Bool.or_eq_true] at hp
  rcases hp with hp | hp
  · exact not_prime_of_hasProper hp hg.1
  · exact not_prime_of_hasProper hp hg.2

theorem both_fail_more_of_check {h : ℕ} (hn : 6 < n) (he : Even n) (hx : Valid n x)
    (h0 : 3 ∣ n ∧ 3 ∣ x) (hr : checkTable h n x b R = true)
    (hl : checkTable h n (n-x) b L = true) (hr' : checkLast h n x b R = true)
    (hl' : checkLast h n (n-x) b L = true) :
    ¬ Can n true (b+1) x ∧ ¬ Can n false (b+1) x :=
  both_fail_more hn he hx ((label_three_iff he hx).mpr h0) (table_of_check hr)
    (table_of_check hl) (not_good_of_checkLast hr') (not_good_of_checkLast hl')

/-! A necessary condition for reaching the binary logarithm budget. -/

/-- Valid sources give odd prime divisors of n. -/
def Used (n p : ℕ) : Prop := ∃ y, Valid n y ∧ Label n y p

theorem Used.spec (h : Used n p) : p.Prime ∧ 3 ≤ p ∧ p ∣ n := by
  obtain ⟨y, hy, h⟩ := h
  obtain ⟨hp, hd, hd', _⟩ := (label_iff hy).mp h
  refine ⟨hp, ?_, hd⟩
  have h2 := hp.two_le
  by_cases he : p = 2
  · subst p
    have ho := hy.2.2
    omega
  · omega

/-- Two different actual odd sources bearing the same label are at
least 2p apart, even if they occur in opposite directions. -/
theorem Label.spacing (hy : Valid n y) (hx : Valid n x) (hq : Label n y p)
    (hp : Label n x p) (hxy : x < y) : 2 * p ∣ y - x ∧ 2 * p ≤ y - x := by
  have hu : Used n p := ⟨x, hx, hp⟩
  have hc := (Nat.coprime_primes Nat.prime_two hu.spec.1).mpr
    (show 2 ≠ p by have := hu.spec.2.1; omega)
  have h2 : 2 ∣ y - x := by have := hy.2.2; have := hx.2.2; omega
  have hd := hc.mul_dvd_of_dvd_of_dvd h2
    (Nat.dvd_sub ((label_iff hy).mp hq).2.2.1 ((label_iff hx).mp hp).2.2.1)
  exact ⟨hd, Nat.le_of_dvd (by omega) hd⟩

/-- Unordered labels are counted once each. -/
theorem label_cost (hn : 0 < n) (he : Even n) (hu : ∀ p ∈ s, Used n p) :
    2 * modulus s ∣ n ∧ 1 + (∑ p ∈ s, Nat.log 2 p) ≤ Nat.log 2 n := by
  have aux : 2 * modulus s ∣ n ∧ 2 ^ (∑ p ∈ s, Nat.log 2 p) ≤ modulus s := by
    induction s using Finset.induction_on with
    | empty => simp [modulus, he.two_dvd]
    | @insert p t hpt ih =>
      obtain ⟨hp, hlo, hd⟩ := (hu p (by simp)).spec
      have ht (q : ℕ) (hq : q ∈ t) : Used n q := hu q (Finset.mem_insert_of_mem hq)
      obtain ⟨hi, hw⟩ := ih ht
      have hc : p.Coprime (modulus t) := by
        apply Nat.Coprime.prod_right
        intro q hq
        exact (Nat.coprime_primes hp (ht q hq).spec.1).mpr (by rintro rfl; exact hpt hq)
      have hc' : p.Coprime 2 := (Nat.coprime_primes hp Nat.prime_two).mpr (by omega)
      rw [show modulus (insert p t) = p * modulus t from Finset.prod_insert hpt,
        Finset.sum_insert hpt, pow_add, Nat.mul_left_comm 2 p]
      exact ⟨(hc'.mul_right hc).mul_dvd_of_dvd_of_dvd hd hi,
        Nat.mul_le_mul (Nat.pow_log_le_self 2 hp.ne_zero) hw⟩
  refine ⟨aux.1, Nat.le_log_of_pow_le (by decide) ?_⟩
  rw [pow_add, pow_one]
  exact (Nat.mul_le_mul_left 2 aux.2).trans (Nat.le_of_dvd hn aux.1)

/-- For labels above 3 the initial divisor 3 is an additional cost. -/
theorem large_label_cost (hn : 0 < n) (he : Even n) (h0 : Used n 3)
    (hu : ∀ p ∈ s, Used n p ∧ 3 < p) :
    6 * modulus s ∣ n ∧ 2 + 2 * s.card ≤ 2 + (∑ p ∈ s, Nat.log 2 p) ∧
      2 + (∑ p ∈ s, Nat.log 2 p) ≤ Nat.log 2 n := by
  have h3 : 3 ∉ s := fun h => (Nat.lt_irrefl _) (hu 3 h).2
  have hU : ∀ p ∈ insert 3 s, Used n p := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hm
    · exact h0
    · exact (hu p hm).1
  obtain ⟨hd, hw⟩ := label_cost hn he hU
  rw [show modulus (insert 3 s) = 3 * modulus s from Finset.prod_insert h3,
    ← Nat.mul_assoc] at hd
  rw [Finset.sum_insert h3, show Nat.log 2 3 = 1 by decide] at hw
  refine ⟨hd, ?_, by omega⟩
  clear hd hw hU h3
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p t hpt ih =>
    have hp := (hu p (by simp)).2
    have hlog : 2 ≤ Nat.log 2 p := Nat.le_log_of_pow_le (by decide) (by omega)
    have ht (q : ℕ) (hq : q ∈ t) := hu q (Finset.mem_insert_of_mem hq)
    have hi := ih ht
    rw [Finset.sum_insert hpt, Finset.card_insert_of_notMem hpt]
    omega

/-- Number the labels in one direction, starting with the sources 2
and 4 and continuing in the listed crossing order. -/
def entry (T : ℕ → Row) (k : ℕ) : ℕ × ℕ :=
  if k < 2 then
    if k = 0 then (2, (T 1).first - 2) else (4, (T 1).second - 4)
  else
    let j := (k - 2) / 4 + 1
    let A := T j
    let B := T (j+1)
    let i := (k - 2) % 4
    if i = 0 then (A.first - 1, B.first - (A.first - 1)) else
    if i = 1 then (A.second + 1, B.first - (A.second + 1)) else
    if i = 2 then (A.first + 1, B.second - (A.first + 1)) else
      (A.second - 1, B.second - (A.second - 1))

theorem Program.entry_spec (h : Program P b T) (hk : k < 4 * b - 2) :
    P (entry T k).1 (entry T k).2 := by
  unfold entry
  split
  · obtain ⟨ha, hb⟩ := h.1 (by omega)
    split
    · exact ha
    · exact hb
  · obtain ⟨ha, hb, hc, hd⟩ := h.2 ((k-2)/4+1) (by omega) (by omega)
    dsimp only
    split
    · exact ha
    · split
      · exact hb
      · split
        · exact hc
        · exact hd

/-- The first 4b-2 entries, if present, are from the rightward table. -/
def slots (b : ℕ) (R L : ℕ → Row) (k : ℕ) : ℕ :=
  if k < 4 * b - 2 then (entry R k).2 else (entry L (k - (4*b-2))).2

def Interior (n x b : ℕ) (T : ℕ → Row) : Prop :=
  Program (fun a p => Valid n (x + a) ∧ Label n (x + a) p) b T

theorem Interior.table (ht : Interior n x b T) : Table n x b T :=
  Program.mono ht (fun _ _ h => h.2)

theorem Sifted.interior {M r : ℕ} (ht : Sifted M n r x b T)
    (hm : M ∣ n) (hr : x % M = r % M) : Interior n x b T :=
  ((sifted_iff hm hr).mp ht).mono (fun _ _ h => ⟨h.1, h.2.2⟩)

theorem interior_of_check {h : ℕ} (hc : checkTable h n x b T = true) :
    Interior n x b T := (checkTable_iff.mp hc).mono (fun _ _ h' => ⟨h'.1, h'.2.1⟩)

theorem slots_used (hr : Interior n x b R) (hl : Interior n (n-x) b L)
    (hk : k < 8 * b - 4) : Used n (slots b R L k) := by
  unfold slots
  split
  · rename_i hi
    exact ⟨_, Program.entry_spec hr hi⟩
  · exact ⟨_, Program.entry_spec hl (k := k - (4*b-2)) (by omega)⟩

theorem distinct_cost (hn : 0 < n) (he : Even n) (hx : Valid n x) (h0 : Label n x 3)
    (hr : Interior n x b R) (hl : Interior n (n-x) b L)
    (hgt : ∀ k < 8 * b - 4, 3 < slots b R L k)
    (hi : Set.InjOn (slots b R L) (Finset.range (8 * b - 4))) :
    16 * b - 6 ≤ Nat.log 2 n := by
  let s := (Finset.range (8 * b - 4)).image (slots b R L)
  have hu (p : ℕ) (hp : p ∈ s) : Used n p ∧ 3 < p := by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨slots_used hr hl (Finset.mem_range.mp hk), hgt _ (Finset.mem_range.mp hk)⟩
  have hc := (large_label_cost hn he ⟨x, hx, h0⟩ hu).2
  have hcard : s.card = 8 * b - 4 :=
    (Finset.card_image_of_injOn hi).trans (Finset.card_range _)
  omega

/-- A budget-length table needs one label more than 8⌊log₂ p⌋
times. This counts slots and does not assert that all sources differ. -/
theorem reuse_required (hn : 0 < n) (he : Even n) (hb : Nat.log 2 n ≤ b)
    (hr : Interior n x b R) (hl : Interior n (n-x) b L) :
    ∃ p ∈ (Finset.range (8*b-4)).image (slots b R L), Used n p ∧ 8 * Nat.log 2 p <
      ((Finset.range (8*b-4)).filter (fun k => slots b R L k = p)).card := by
  let I := Finset.range (8*b-4)
  let s := I.image (slots b R L)
  let c (p : ℕ) := (I.filter (fun k => slots b R L k = p)).card
  have hu (p : ℕ) (hp : p ∈ s) : Used n p := by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hp
    exact slots_used hr hl (Finset.mem_range.mp hk)
  have hc := (label_cost hn he hu).2
  have hslots : I.card = ∑ p ∈ s, c p := Finset.card_eq_sum_card_fiberwise
    (f := slots b R L) (fun _ hk => Finset.mem_image_of_mem _ hk)
  have hI : I.card = 8*b-4 := Finset.card_range _
  by_contra hneg
  have hsum (t : Finset ℕ) (ht : t ⊆ s) : (∑ p ∈ t, c p) ≤ 8 * ∑ p ∈ t, Nat.log 2 p := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert p t hpt ih =>
      have hi := ih (fun _ h => ht (Finset.mem_insert_of_mem h))
      have hps := ht (Finset.mem_insert_self p t)
      have hp : c p ≤ 8 * Nat.log 2 p :=
        le_of_not_gt (fun h => hneg ⟨p, hps, hu p hps, h⟩)
      rw [Finset.sum_insert hpt, Finset.sum_insert hpt]
      omega
  have hw := hsum s (by exact fun _ h => h)
  omega

theorem reuse_large (hn : 0 < n) (he : Even n) (hb : Nat.log 2 n ≤ b)
    (hr : Interior n x b R) (hl : Interior n (n-x) b L)
    (hgt : ∀ k < 8 * b - 4, 3 < slots b R L k) :
    ∃ p, Used n p ∧ 3 < p ∧ 17 ≤
      ((Finset.range (8*b-4)).filter (fun k => slots b R L k = p)).card := by
  obtain ⟨p, hp, hu, hw⟩ := reuse_required hn he hb hr hl
  obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp hp
  have hlo := hgt k (Finset.mem_range.mp hk)
  rw [heq] at hlo
  have hlog : 2 ≤ Nat.log 2 p := Nat.le_log_of_pow_le (by decide) (by omega)
  exact ⟨p, hu, hlo, by omega⟩

/-! A label cannot immediately recur in the same direction when all
centers are multiples of three. -/

def Aligned (A : Row) : Prop :=
  0 < A.first ∧ 0 < A.second ∧ 3 ∣ A.first ∧ 3 ∣ A.second

def Uses (T : ℕ → Row) (j p : ℕ) : Prop :=
  let B := T (j+1)
  if j = 0 then p = B.first - 2 ∨ p = B.second - 4 else
    let A := T j
    (p = B.first - (A.first - 1) ∨ p = B.second - (A.first + 1)) ∨
    (p = B.second - (A.second - 1) ∨ p = B.first - (A.second + 1))

private def Edge (n x a c : ℕ) : Prop :=
  Valid n (x+a) ∧ Label n (x+a) (c-a)

private theorem Edge.bound {c : ℕ} (h : Edge n x a c) : a + 3 ≤ c := by
  have hh : Used n (c-a) := ⟨_, h⟩
  have := hh.spec.2.1
  omega

private theorem Edge.gap {c a' c' : ℕ} (h : Edge n x a c) (h' : Edge n x a' c')
    (ha : a < a') (he : c - a = c' - a') : 2 * (c - a) ≤ a' - a := by
  have hp := h'.2
  rw [← he] at hp
  have hg := (Label.spacing h'.1 h.1 hp h.2 (by omega)).2
  omega

/-- From a single center a, edges from a-1 and a+1 go to u and v.
At the next layer u-1 and v+1 meet at w, while u+1 and v-1 meet
at z. A repeated label at the other center would force the other
label to repeat as well. Their two separation bounds are incompatible. -/
private theorem no_next {u v w z : ℕ}
    (ha : 0 < a) (ha3 : 3 ∣ a) (hu3 : 3 ∣ u) (hv3 : 3 ∣ v) (hw3 : 3 ∣ w) (hz3 : 3 ∣ z)
    (ha₁ : Edge n x (a - 1) u) (ha₂ : Edge n x (a + 1) v)
    (hu₁ : Edge n x (u - 1) w) (hv₂ : Edge n x (v + 1) w)
    (hu₂ : Edge n x (u + 1) z) (hv₁ : Edge n x (v - 1) z)
    (hp : p = u - (a - 1) ∨ p = v - (a + 1)) :
    ¬ ((p = w - (u - 1) ∨ p = z - (u + 1)) ∨
      (p = z - (v - 1) ∨ p = w - (v + 1))) := by
  have hau := ha₁.bound
  have hav := ha₂.bound
  have huw := hu₁.bound
  have hvw := hv₂.bound
  have huz := hu₂.bound
  have hvz := hv₁.bound
  have h1 := ha₁.gap hu₁ (by omega)
  have h2 := ha₂.gap hv₂ (by omega)
  have h3 : z + a ≠ u + v := by
    intro he
    have hl := ha₁.gap hv₁ (by omega) (by omega)
    have hr := ha₂.gap hu₂ (by omega) (by omega)
    omega
  omega

theorem Interior.no_adjacent (h : Interior n x b T) (hj : j + 1 < b)
    (hal : ∀ i, 1 ≤ i → i ≤ b → Aligned (T i)) (hp : Uses T j p) :
    ¬ Uses T (j+1) p := by
  obtain ⟨_, _, hb₁, hb₂⟩ := hal (j+1) (by omega) (by omega)
  obtain ⟨_, _, hc₁, hc₂⟩ := hal (j+1+1) (by omega) (by omega)
  obtain ⟨h1, h2, h3, h4⟩ := h.2 (j+1) (by omega) hj
  simp only [Uses, Nat.succ_ne_zero, ite_false]
  by_cases hj' : j = 0
  · subst j
    simp only [Uses, ite_true] at hp
    obtain ⟨ha, hb⟩ := h.1 (by omega)
    exact no_next (a := 3) (by decide) (by decide) hb₁ hb₂ hc₁ hc₂ ha hb h1 h2 h3 h4 hp
  obtain ⟨ha₁, ha₂, ha₃, ha₄⟩ := hal j (by omega) (by omega)
  obtain ⟨e1, e2, e3, e4⟩ := h.2 j (by omega) (by omega)
  simp only [Uses, hj', ite_false] at hp
  rcases hp with hp | hp
  · exact no_next ha₁ ha₃ hb₁ hb₂ hc₁ hc₂ e1 e3 h1 h2 h3 h4 hp
  · intro h'
    exact no_next ha₂ ha₄ hb₂ hb₁ hc₂ hc₁ e4 e2 h4 h3 h2 h1 hp h'.symm


/-- Entries in the order used in the crossing table. -/
def rowLabels (T : ℕ → Row) (j : ℕ) : List ℕ :=
  let A := T j
  let B := T (j+1)
  if j = 0 then [B.first - 2, B.second - 4] else
    [B.first - (A.first - 1), B.first - (A.second + 1),
      B.second - (A.first + 1), B.second - (A.second - 1)]

theorem mem_rowLabels : p ∈ rowLabels T j ↔ Uses T j p := by
  by_cases hj : j = 0 <;> simp [rowLabels, Uses, hj]
  tauto

private theorem same_row {A B : Row} (ha : Aligned A) (hb : Aligned B)
    (hne : A.first ≠ A.second)
    (h1 : Edge n x (A.first - 1) B.first)
    (h2 : Edge n x (A.second + 1) B.first)
    (h3 : Edge n x (A.first + 1) B.second)
    (h4 : Edge n x (A.second - 1) B.second) :
    [B.first - (A.first - 1), B.first - (A.second + 1),
      B.second - (A.first + 1), B.second - (A.second - 1)].Nodup := by
  obtain ⟨_, _, _, _⟩ := ha
  obtain ⟨_, _, _, _⟩ := hb
  have b1 := h1.bound
  have b2 := h2.bound
  have b3 := h3.bound
  have b4 := h4.bound
  have d14 : B.first - (A.first - 1) ≠ B.second - (A.second - 1) := by
    intro he
    rcases Nat.lt_or_gt_of_ne hne with hh | hh
    · have := h1.gap h4 (by omega) he
      omega
    · have := h4.gap h1 (by omega) he.symm
      omega
  have d23 : B.first - (A.second + 1) ≠ B.second - (A.first + 1) := by
    intro he
    rcases Nat.lt_or_gt_of_ne hne with hh | hh
    · have := h3.gap h2 (by omega) he.symm
      omega
    · have := h2.gap h3 (by omega) he
      omega
  simp [List.nodup_cons, d14, d23]
  omega

theorem Interior.row_nodup (h : Interior n x b T) (hj : j < b)
    (hal : ∀ i, 1 ≤ i → i ≤ b → Aligned (T i))
    (hne : ∀ i, 1 ≤ i → i < b → (T i).first ≠ (T i).second) :
    (rowLabels T j).Nodup := by
  have hb := hal (j+1) (by omega) (by omega)
  by_cases hj' : j = 0
  · subst j
    obtain ⟨h1, h2⟩ := h.1 hj
    have h1' : 2 + 3 ≤ (T 1).first := Edge.bound h1
    have h2' : 4 + 3 ≤ (T 1).second := Edge.bound h2
    change Aligned (T 1) at hb
    obtain ⟨_, _, _, _⟩ := hb
    simp [rowLabels, List.nodup_cons]
    omega
  · obtain ⟨e1, e2, e3, e4⟩ := h.2 j (by omega) hj
    simp only [rowLabels, hj', ite_false]
    exact same_row (hal j (by omega) hj.le) hb (hne j (by omega) hj) e1 e2 e3 e4

theorem Interior.two_rows_nodup (h : Interior n x b T) (hj : j + 1 < b)
    (hal : ∀ i, 1 ≤ i → i ≤ b → Aligned (T i))
    (hne : ∀ i, 1 ≤ i → i < b → (T i).first ≠ (T i).second) :
    (rowLabels T j ++ rowLabels T (j+1)).Nodup := by
  refine List.nodup_append.mpr ⟨h.row_nodup (by omega) hal hne, h.row_nodup hj hal hne, ?_⟩
  rintro p hp _ hq rfl
  exact h.no_adjacent hj hal (mem_rowLabels.mp hp) (mem_rowLabels.mp hq)

/-- In one direction, two actual sources pointing by the same label to
centers congruent modulo 3 must differ by a multiple of 6p if p ≠ 3. -/
theorem Label.spacing_three (hy : Valid n y) (hx : Valid n x) (hq : Label n y p)
    (hp : Label n x p) (hxy : x < y) (hne : p ≠ 3) (he : (y+p) % 3 = (x+p) % 3) :
    6 * p ∣ y - x ∧ 6 * p ≤ y - x := by
  have hu : Used n p := ⟨x, hx, hp⟩
  have hc : Nat.Coprime 3 (2 * p) := (by decide : Nat.Coprime 3 2).mul_right
    ((Nat.coprime_primes Nat.prime_three hu.spec.1).mpr (Ne.symm hne))
  have hd : 6 * p ∣ y - x := by
    rw [show 6 * p = 3 * (2 * p) by omega]
    exact hc.mul_dvd_of_dvd_of_dvd (by omega) (Label.spacing hy hx hq hp hxy).1
  exact ⟨hd, Nat.le_of_dvd (by omega) hd⟩

end GN06.Centers
