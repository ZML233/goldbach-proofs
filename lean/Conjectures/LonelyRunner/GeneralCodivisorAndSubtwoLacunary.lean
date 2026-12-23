import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Intervals

namespace ShiftAndBlock

private noncomputable def gap (x : ℝ) : ℝ :=
  min (Int.fract x) (1 - Int.fract x)

private theorem from_band {d x : ℝ} (hd : 0 < d) (z : ℤ)
    (lo : (z : ℝ) + d ≤ x) (hi : x ≤ (z : ℝ) + 1 - d) : d ≤ gap x := by
  have hf : ⌊x⌋ = z := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  unfold gap Int.fract
  rw [hf]
  exact le_min (by linarith) (by linarith)

private theorem near_int {d x : ℝ} (hd : 0 < d) (h : ¬d ≤ gap x) :
    ∃ z : ℤ, (z : ℝ) - d < x ∧ x < (z : ℝ) + d := by
  by_cases a : x < (⌊x⌋ : ℝ) + d
  · exact ⟨⌊x⌋, by linarith [Int.floor_le x], a⟩
  · refine ⟨⌊x⌋ + 1, ?_, ?_⟩
    · push_cast
      exact lt_of_not_ge (fun b => h (from_band hd ⌊x⌋ (le_of_not_gt a) b))
    · push_cast
      linarith [Int.lt_floor_add_one x]

private theorem gap_move {d e x y : ℝ} (hd : 0 < d) (hx : e ≤ gap x)
    (ha : x - (e - d) ≤ y) (hb : y ≤ x + (e - d)) : d ≤ gap y := by
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp hx
  unfold Int.fract at h₁ h₂
  exact from_band hd ⌊x⌋ (by linarith) (by linarith)

private theorem gap_period (x : ℝ) (z : ℤ) : gap (x + z) = gap x := by
  unfold gap
  rw [Int.fract_add_intCast]


private noncomputable def margin (m : ℕ) : ℝ := 1 / ((m+1 : ℕ) : ℝ)

private def Below (n : ℕ) : Prop :=
  ∀ M : ℕ, 2 ≤ M → M ≤ n →
    ∀ v : Fin (M-1) → ℕ, StrictMono v → (∀ j, 0 < v j) →
      Finset.univ.gcd v = 1 →
      ∃ t : ℝ, 0 < t ∧ ∀ j, 1 / (M:ℝ) ≤ gap ((v j : ℝ) * t)

private theorem margin_pos (m : ℕ) : 0 < margin m := by
  unfold margin
  positivity

private theorem margin_half {n : ℕ} (hn : 2 ≤ n) : 2 * margin n < 1 := by
  unfold margin
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < ((n+1 : ℕ) : ℝ))]
  have hl : (2:ℝ) < ((n+1 : ℕ) : ℝ) := by exact_mod_cast (show 2 < n+1 by omega)
  simpa using hl

private theorem margin_le {m n : ℕ} (h : m ≤ n) : margin n ≤ margin m := by
  unfold margin
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (by exact_mod_cast Nat.add_le_add_right h 1)

-- Remove a common divisor before invoking the smaller primitive case.
private theorem small_block {n k : ℕ} (ih : Below n) (hk : 0 < k) (hkn : k < n)
    (v : Fin k → ℕ) (hs : StrictMono v) (hp : ∀ i, 0 < v i) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, margin k ≤ gap ((v i : ℝ) * t) := by
  let g := Finset.univ.gcd v
  let w := fun i => v i / g
  let i₀ : Fin k := ⟨0,hk⟩
  have hg : 0 < g := Nat.pos_of_ne_zero (Finset.gcd_ne_zero_iff.mpr
    ⟨i₀, Finset.mem_univ _, (hp i₀).ne'⟩)
  have he (i) : w i * g = v i :=
    Nat.div_mul_cancel (Finset.gcd_dvd (Finset.mem_univ i))
  have hw : StrictMono w := by
    intro i j hij
    by_contra! h
    have nm := Nat.mul_le_mul_right g h
    rw [he, he] at nm
    exact (not_le_of_gt (hs hij)) nm
  have hpos (i) : 0 < w i := by
    by_contra! hz
    have ha := he i
    rw [Nat.eq_zero_of_le_zero hz, zero_mul] at ha
    exact (hp i).ne ha
  have prim : Finset.univ.gcd w = 1 :=
    Finset.gcd_div_eq_one (Finset.mem_univ i₀) (hp i₀).ne'
  obtain ⟨t, ht, ht'⟩ := ih (k+1) (by omega) hkn w hw hpos prim
  refine ⟨t / (g:ℝ), div_pos ht (by exact_mod_cast hg), ?_⟩
  intro i
  have hr : (v i : ℝ) = (w i : ℝ) * (g:ℝ) := by exact_mod_cast (he i).symm
  have hn : (g:ℝ) ≠ 0 := by positivity
  rw [hr, mul_assoc, mul_div_cancel₀ _ hn]
  exact ht' i



private def bound (n g v : ℕ) : ℕ :=
  Nat.gcd g v * ((2 * (g / Nat.gcd g v) + n) / (n+1))

private theorem width (n q : ℕ) :
    2 * (q:ℝ) * margin n ≤ (((2*q+n)/(n+1) : ℕ) : ℝ) := by
  let c := (2*q+n)/(n+1)
  have hc : 2*q ≤ c*(n+1) := by
    have h : 2*q+n < (n+1)*(c+1) := Nat.lt_mul_div_succ _ (Nat.succ_pos n)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (n+1) c] at h
    omega
  unfold margin
  rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity : 0 < ((n+1:ℕ):ℝ))]
  exact_mod_cast hc

-- Record one bad shift by a nearby lattice point and its period number.
set_option maxHeartbeats 1300000 in
private theorem count_shifts {n g v : ℕ} (hn : 2 ≤ n) (hg : 2 ≤ g) (t : ℝ) :
    let A := (Finset.range g).filter (fun a : ℕ =>
      ¬ margin n ≤ gap ((v:ℝ) * (t + (a:ℝ)/g)))
    A.card ≤ bound n g v := by
  intro A
  let d := Nat.gcd g v
  let q := g/d
  let p := v/d
  let c := (2*q+n)/(n+1)
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
  have hq : q*d = g := Nat.div_mul_cancel (Nat.gcd_dvd_left g v)
  have hp : p*d = v := Nat.div_mul_cancel (Nat.gcd_dvd_right g v)
  have hqp : 0 < q := Nat.pos_of_ne_zero (fun e => by rw [e, zero_mul] at hq; omega)
  have hqr : (0:ℝ) < q := by exact_mod_cast hqp
  have cop : q.Coprime p := Nat.coprime_div_gcd_div_gcd hd
  let x := fun a : ℕ => (v:ℝ) * (t + (a:ℝ)/g)
  let m := fun a : ℕ => ⌊x a + margin n⌋
  let z := fun a : ℕ => (q:ℤ)*m a - (p:ℤ)*a
  let L : ℝ := q * ((v:ℝ)*t - margin n)
  let T := Finset.range d ×ˢ Finset.Ioc ⌊L⌋ (⌊L⌋ + (c:ℤ))
  have inT (a : ℕ) (ha : a ∈ A) : (a/q,z a) ∈ T := by
    obtain ⟨ar, ab⟩ := Finset.mem_filter.mp ha
    refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr
      ((Nat.div_lt_iff_lt_mul hqp).mpr ?_), Finset.mem_Ioc.mpr ?_⟩
    · rw [Nat.mul_comm, hq]
      exact Finset.mem_range.mp ar
    obtain ⟨k, kl, ku⟩ := near_int (x := x a) (margin_pos n) ab
    have km : m a = k := Int.floor_eq_iff.mpr ⟨by linarith, by linarith [margin_half hn]⟩
    have rel : (q:ℝ) * x a = q*((v:ℝ)*t) + p*(a:ℝ) := by
      have eq : (q:ℝ) * v = (p:ℝ) * g := by
        exact_mod_cast (show q * v = p * g by rw [← hp, ← hq]; ring)
      have gr : (g:ℝ) ≠ 0 := by positivity
      unfold x
      rw [mul_add, mul_add, ← mul_assoc (q:ℝ) (v:ℝ) ((a:ℝ)/g), eq,
          mul_assoc (p:ℝ) (g:ℝ), mul_div_cancel₀ _ gr]
    have zr : (z a:ℝ) = (q:ℝ)*(k:ℝ) - p*(a:ℝ) := by
      unfold z
      rw [km]
      push_cast
      rfl
    have lo : L < (z a:ℝ) := by
      unfold L
      linarith [mul_lt_mul_of_pos_left ku hqr]
    have hi : (z a:ℝ) < L + c := by
      have len : 2 * (q:ℝ) * margin n ≤ c := width n q
      unfold L
      linarith [mul_lt_mul_of_pos_left kl hqr]
    constructor
    · exact_mod_cast lt_of_le_of_lt (Int.floor_le L) lo
    · have h : (z a:ℝ) < (⌊L⌋:ℝ) + (c:ℝ) + 1 := by linarith [Int.lt_floor_add_one L]
      have h' : z a < ⌊L⌋ + (c:ℤ) + 1 := by exact_mod_cast h
      omega
  have inj : Set.InjOn (fun a => (a/q, z a)) (↑A : Set ℕ) := by
    intro a _ b _ he
    have ⟨l,r⟩ := Prod.mk.inj he
    have hm : p*a ≡ p*b [MOD q] := by
      apply Nat.modEq_iff_dvd.mpr
      refine ⟨m b - m a, ?_⟩
      push_cast
      unfold z at r
      linarith
    have eq : a % q = b % q := Nat.ModEq.cancel_left_of_coprime cop hm
    have h := Nat.div_add_mod a q
    rw [l, eq, Nat.div_add_mod] at h
    exact h.symm
  have hcard : T.card = d*c := by
    simp [T, Finset.card_product, Int.card_Ioc]
  exact (Finset.card_le_card_of_injOn (fun a => (a/q, z a)) inT inj).trans hcard.le


private def Solved {n : ℕ} (w : Fin n → ℕ) : Prop :=
  ∃ t : ℝ, 0 < t ∧ ∀ j, margin n ≤ gap ((w j:ℝ)*t)

private theorem shift_family {n : ℕ} (hn : 2 ≤ n) (ih : Below n)
    (w : Fin n → ℕ) (hs : StrictMono w) (hp : ∀ i, 0 < w i)
    (S : Finset (Fin n)) (g : ℕ) (hne : S.Nonempty) (hproper : S ≠ Finset.univ)
    (hg : 2 ≤ g) (hd : ∀ j, j ∉ S → g ∣ w j)
    (small : (∑ i ∈ S, bound n g (w i)) < g) : Solved w := by
  let T := Sᶜ
  have hc : T.card = n - S.card := by simp [T, Finset.card_compl]
  have lt : S.card < n := by
    simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hproper)
  have he := Finset.card_pos.mpr hne
  have h₁ : 0 < T.card := by omega
  have h₂ : T.card < n := by omega
  let f := T.orderEmbOfFin rfl
  obtain ⟨t, ht, ok⟩ := small_block ih h₁ h₂ (w ∘ f) (hs.comp f.strictMono) (fun _ => hp _)
  let A := fun i : Fin n => (Finset.range g).filter (fun a : ℕ =>
    ¬ margin n ≤ gap ((w i:ℝ) * (t + (a:ℝ)/g)))
  have ub : (S.biUnion A).card < (Finset.range g).card := by
    rw [Finset.card_range]
    refine lt_of_le_of_lt (Finset.card_biUnion_le.trans (Finset.sum_le_sum ?_)) small
    intro i _
    exact count_shifts hn hg t
  obtain ⟨a, mem, free⟩ := Finset.exists_mem_notMem_of_card_lt_card ub
  refine ⟨t + (a:ℝ)/g, by positivity, ?_⟩
  intro i
  by_cases hi : i ∈ S
  · by_contra hb
    exact free (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨mem,hb⟩⟩)
  have mem : i ∈ Set.range f := by
    rw [show Set.range f = (↑T : Set (Fin n)) from T.range_orderEmbOfFin rfl]
    exact Finset.mem_compl.mpr hi
  obtain ⟨j, rfl⟩ := mem
  obtain ⟨k, hk⟩ := hd _ hi
  have eq : (w (f j):ℝ) * ((a:ℝ)/g) = ((↑(k*a) : ℤ):ℝ) := by
    rw [hk]
    push_cast
    field_simp
  rw [mul_add, eq, gap_period]
  exact (margin_le h₂.le).trans (ok j)

private theorem quotient {g v : ℕ} (hg : 2 ≤ g) (h : ¬g ∣ v) :
    2 ≤ g / Nat.gcd g v := by
  have hd := Nat.div_mul_cancel (Nat.gcd_dvd_left g v)
  have ne : Nat.gcd g v ≠ g := mt Nat.gcd_eq_left_iff_dvd.mp h
  by_contra! hlt
  have e : g / Nat.gcd g v = 0 ∨ g / Nat.gcd g v = 1 :=
    (show ∀ x : ℕ, x < 2 → x = 0 ∨ x = 1 by omega) _ hlt
  rcases e with e | e <;> rw [e] at hd <;> simp at hd <;> omega

private theorem single {n : ℕ} (hn : 3 ≤ n) (ih : Below n)
    (w : Fin n → ℕ) (hs : StrictMono w) (hp : ∀ i, 0 < w i)
    (pr : Finset.univ.gcd w = 1) (i : Fin n) (g : ℕ) (hg : 2 ≤ g)
    (hd : ∀ j, j ≠ i → g ∣ w j) : Solved w := by
  have hi : ¬g ∣ w i := by
    intro h
    have u : g ∣ Finset.univ.gcd w := Finset.dvd_gcd fun j _ => by
      by_cases hj : j = i
      · rw [hj]; exact h
      · exact hd j hj
    rw [pr] at u
    have := Nat.le_of_dvd Nat.one_pos u
    omega
  have hu : ({i} : Finset (Fin n)) ≠ Finset.univ := by
    intro e
    have h := congrArg Finset.card e
    simp at h
    omega
  refine shift_family (by omega) ih w hs hp {i} g (Finset.singleton_nonempty _) hu hg
    (fun j hj => hd j (by simpa using hj)) ?_
  rw [Finset.sum_singleton]
  let d := Nat.gcd g (w i)
  let q := g/d
  have hq : 2 ≤ q := quotient hg hi
  have hd' : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
  have e : d*q = g := by rw [Nat.mul_comm]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have h : (2*q+n)/(n+1) < q := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    nlinarith [Nat.mul_le_mul (show 2 ≤ q from hq) (show 3 ≤ n from hn),
      Nat.mul_le_mul_left q hn, Nat.mul_le_mul_right n hq]
  exact lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left h hd') e


private theorem half_count {n g v : ℕ} (hn : 7 ≤ n) (hg : 3 ≤ g) (h : ¬g ∣ v) :
    2 * bound n g v ≤ g ∧ (2 * bound n g v = g → 2 * Nat.gcd g v = g) := by
  let d := Nat.gcd g v
  let q := g/d
  let c := (2*q+n)/(n+1)
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
  have hq : 2 ≤ q := quotient (by omega) h
  have eq : q*d = g := Nat.div_mul_cancel (Nat.gcd_dvd_left g v)
  have hc : c*(n+1) ≤ 2*q+n := Nat.div_mul_le_self _ _
  have small : 8*c ≤ 2*q+7 := by
    by_cases hz : c = 0
    · simp [hz]
    have cp : 1 ≤ c := Nat.one_le_iff_ne_zero.mpr hz
    nlinarith [Nat.mul_le_mul hn cp]
  have aux : ∀ a b : ℕ, 2 ≤ a → 8*b ≤ 2*a+7 →
      2*b ≤ a ∧ (2*b = a → a = 2) := by omega
  obtain ⟨le, strict⟩ := aux q c hq small
  change 2 * (d*c) ≤ g ∧ (2 * (d*c) = g → 2*d = g)
  rw [Nat.mul_comm d c, ← Nat.mul_assoc]
  refine ⟨(Nat.mul_le_mul_right d le).trans_eq eq, ?_⟩
  intro e
  have htwo := strict (Nat.eq_of_mul_eq_mul_right hd (e.trans eq.symm))
  rw [← htwo, eq]

private theorem pair {n : ℕ} (hn : 7 ≤ n) (ih : Below n)
    (w : Fin n → ℕ) (hs : StrictMono w) (hp : ∀ i, 0 < w i)
    (pr : Finset.univ.gcd w = 1) (i j : Fin n) (g : ℕ) (ne : i ≠ j) (hg : 3 ≤ g)
    (hd : ∀ k, k ≠ i → k ≠ j → g ∣ w k) : Solved w := by
  by_cases hi : g ∣ w i
  · apply single (by omega) ih w hs hp pr j g (by omega)
    intro k hj
    by_cases h : k = i
    · rwa [h]
    · exact hd k h hj
  by_cases hj : g ∣ w j
  · apply single (by omega) ih w hs hp pr i g (by omega)
    intro k hk
    by_cases h : k = j
    · rwa [h]
    · exact hd k hk h
  have hu : ({i,j} : Finset (Fin n)) ≠ Finset.univ := by
    intro e
    have h := congrArg Finset.card e
    simp [ne] at h
    omega
  refine shift_family (by omega) ih w hs hp {i,j} g (by simp) hu (by omega) ?_ ?_
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    exact hd k (fun e => hk (Or.inl e)) (fun e => hk (Or.inr e))
  rw [Finset.sum_insert (by simpa using ne : i ∉ ({j} : Finset (Fin n))),
    Finset.sum_singleton]
  obtain ⟨li,ei⟩ := half_count hn hg hi
  obtain ⟨lj,ej⟩ := half_count hn hg hj
  by_contra! h
  have a := ei (by omega)
  have b := ej (by omega)
  have d : Nat.gcd g (w i) ∣ Finset.univ.gcd w := by
    apply Finset.dvd_gcd
    intro k _
    by_cases e : k = i
    · rw [e]; exact Nat.gcd_dvd_right _ _
    by_cases f : k = j
    · rw [f, show Nat.gcd g (w i) = Nat.gcd g (w j) by omega]
      exact Nat.gcd_dvd_right _ _
    exact dvd_trans (Nat.gcd_dvd_left _ _) (hd k e f)
  rw [pr] at d
  have := Nat.le_of_dvd Nat.one_pos d
  omega

-- A clipped running total of the lengths of forbidden intervals.
private noncomputable def count (d x : ℝ) : ℝ :=
  2*d*(⌊x+d⌋ : ℝ) + min (2*d) (Int.fract (x+d))

private theorem count_mono {d : ℝ} (hd : 0 < d) : Monotone (count d) := by
  intro x y h
  have hf : ⌊x+d⌋ ≤ ⌊y+d⌋ := Int.floor_mono (by linarith)
  unfold count
  rcases hf.eq_or_lt with he | hl
  · unfold Int.fract
    rw [he]
    exact add_le_add le_rfl (min_le_min le_rfl (by linarith))
  · have hs : (⌊x+d⌋ : ℝ) + 1 ≤ (⌊y+d⌋ : ℝ) := by
      exact_mod_cast Int.add_one_le_of_lt hl
    have hu := min_le_left (2*d) (Int.fract (x+d))
    have hz : 0 ≤ min (2*d) (Int.fract (y+d)) :=
      le_min (by positivity) (Int.fract_nonneg _)
    linarith [mul_le_mul_of_nonneg_left hs hd.le]

private theorem count_bounds {d : ℝ} (hd : 0 < d) (hh : 2*d < 1) (x : ℝ) :
    2*d*(x+d) ≤ count d x ∧ count d x ≤ 2*d*(x+d) + 2*d := by
  have hu := Int.fract_lt_one (x+d)
  have hn := Int.fract_nonneg (x+d)
  have he := Int.floor_add_fract (x+d)
  have lo : 2*d * Int.fract (x+d) ≤ min (2*d) (Int.fract (x+d)) := by
    exact le_min (by nlinarith) (by nlinarith)
  have hi := min_le_left (2*d) (Int.fract (x+d))
  unfold count
  constructor <;> nlinarith [congrArg (fun z : ℝ => d*z) he]

private theorem count_on_band {d x : ℝ} (hh : 2*d < 1) (z : ℤ)
    (hl : (z:ℝ)-d ≤ x) (hr : x ≤ (z:ℝ)+d) :
    count d x = 2*d*(z:ℝ) + (x+d-(z:ℝ)) := by
  have he : ⌊x+d⌋ = z := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  unfold count Int.fract
  rw [he, min_eq_right (by linarith)]

-- At a bad time the count for a single runner increases at unit rate
-- until the right edge of that bad interval.
private theorem advance {d a b v : ℝ} (hd : 0 < d) (hh : 2*d < 1)
    (hv : 0 < v) (hab : a < b) (bad : ¬d ≤ gap (v*a)) :
    ∃ t : ℝ, a < t ∧ t ≤ b ∧ count d (v*t) / v - count d (v*a) / v = t-a := by
  obtain ⟨z, hl, hr⟩ := near_int hd bad
  let t := min b (((z:ℝ)+d)/v)
  have ht : a < t := lt_min hab ((lt_div_iff₀ hv).mpr (by linarith))
  have hut : v*t ≤ (z:ℝ)+d := by
    rw [mul_comm]
    exact (le_div_iff₀ hv).mp (min_le_right _ _)
  have hlt : (z:ℝ)-d ≤ v*t := hl.le.trans (mul_le_mul_of_nonneg_left ht.le hv.le)
  refine ⟨t, ht, min_le_left _ _, ?_⟩
  rw [count_on_band hh z hlt hut, count_on_band hh z hl.le hr.le,
    ← sub_div, div_eq_iff hv.ne']
  ring

-- A monotone function which gains at least the elapsed time on some
-- right interval at each point must do so over the whole interval.
private theorem total_gain {a b : ℝ} (hab : a ≤ b) (F : ℝ → ℝ) (hm : Monotone F)
    (step : ∀ s, a ≤ s → s < b → ∃ t, s < t ∧ t ≤ b ∧ t-s ≤ F t - F s) :
    b-a ≤ F b - F a := by
  let S := {t : ℝ | t ≤ b ∧ t-a ≤ F t - F a}
  have ha : a ∈ S := ⟨hab, by simp⟩
  have hne : S.Nonempty := ⟨a, ha⟩
  have hb : ∀ t ∈ S, t ≤ b := fun _ h => h.1
  have bd : BddAbove S := ⟨b, hb⟩
  let s := sSup S
  have hs : s ≤ b := csSup_le hne hb
  have gs : s-a ≤ F s - F a := by
    apply sub_le_iff_le_add.mpr
    apply csSup_le hne
    intro t ht
    have le : t ≤ s := le_csSup bd ht
    linarith [ht.2, hm le]
  rcases hs.eq_or_lt with he | hl
  · rwa [← he]
  obtain ⟨t, ht, htb, gt⟩ := step s (le_csSup bd ha) hl
  have hmem : t ∈ S := ⟨htb, by linarith⟩
  exact False.elim ((not_lt_of_ge (le_csSup bd hmem)) ht)


private theorem find_gap {ι : Type} (S : Finset ι) (v d : ι → ℝ)
    {a b : ℝ} (hab : a ≤ b) (hd : ∀ i, 0 < d i)
    (hv : ∀ i, 0 < v i)
    (budget : (∑ i ∈ S, (2*d i*(b-a) + 2*d i*(1/v i))) < b-a) :
    ∃ t : ℝ, a ≤ t ∧ t ≤ b ∧ ∀ i ∈ S, d i ≤ gap (v i*t) := by
  have hh (i : ι) (hi : i ∈ S) : 2*d i < 1 := by
    have le : 2*d i*(b-a) + 2*d i*(1/v i) < b-a := by
      refine lt_of_le_of_lt (Finset.single_le_sum
        (f := fun j => 2*d j*(b-a) + 2*d j*(1/v j)) (fun j _ => ?_) hi) budget
      have := hd j
      have := hv j
      have := sub_nonneg.mpr hab
      positivity
    by_contra! h
    linarith [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hab),
      mul_pos (show 0 < 2 * d i from mul_pos (by norm_num) (hd i)) (one_div_pos.mpr (hv i))]
  let f := fun (i : ι) (t : ℝ) => count (d i) (v i*t) / v i
  let F := fun t => ∑ i ∈ S, f i t
  have mono (i : ι) : Monotone (f i) := by
    intro x y le
    exact div_le_div_of_nonneg_right
      (count_mono (hd i) (mul_le_mul_of_nonneg_left le (hv i).le)) (hv i).le
  have fm : Monotone F := fun _ _ le => Finset.sum_le_sum (fun i _ => mono i le)
  have bound (i : ι) (his : i ∈ S) : f i b - f i a ≤ 2*d i*(b-a) + 2*d i*(1 / v i) := by
    unfold f
    rw [← sub_div, div_le_iff₀ (hv i)]
    have hi := (count_bounds (hd i) (hh i his) (v i*b)).2
    have lo := (count_bounds (hd i) (hh i his) (v i*a)).1
    rw [add_mul, mul_assoc (2*d i) (1 / v i), div_mul_cancel₀ _ (hv i).ne']
    linarith
  have small : F b - F a < b-a := by
    unfold F
    rw [← Finset.sum_sub_distrib]
    refine lt_of_le_of_lt (Finset.sum_le_sum (fun i hi => bound i hi)) ?_
    exact budget
  by_contra hn
  apply (not_le_of_gt small)
  apply total_gain hab F fm
  intro s hsa hsb
  have bad : ¬∀ i ∈ S, d i ≤ gap (v i*s) := fun h => hn ⟨s,hsa,hsb.le,h⟩
  obtain ⟨i, hi⟩ := not_forall.mp bad
  obtain ⟨his, hb⟩ := not_imp.mp hi
  obtain ⟨t, ht, htb, he⟩ := advance (hd i) (hh i his) (hv i) hsb hb
  refine ⟨t, ht, htb, ?_⟩
  change f i t - f i s = t-s at he
  unfold F
  rw [← Finset.sum_sub_distrib, ← he]
  exact Finset.single_le_sum (f := fun j => f j t - f j s)
    (fun j _ => sub_nonneg.mpr (mono j ht.le)) his


private theorem decay {V : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
    (step : ∀ i, V i ≤ a * V (i+1)) (j k : ℕ) :
    V j ≤ a^k * V (j+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine ih.trans ?_
    rw [pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (step (j+k)) (pow_nonneg ha.le k)

-- A length L window shrinks to length R. A runner of speed v then
-- needs an additional clearance v*R/2 at the chosen midpoint.
private theorem cost {d c v L R x y z : ℝ}
    (hd : 0 < d) (hc : 0 < c) (hv : 0 < v) (hL : 0 < L) (hR : 0 < R)
    (hx : c / v ≤ x * L) (hy : v * R ≤ c * y) (hz : R ≤ z * L) :
    2*(d + v*(R/2))*(L-R) + 2*(d + v*(R/2))*(1/v) ≤
      (2*d + (2*d/c)*x + c*y + z)*L := by
  have u : 2*d*(1/v) ≤ (2*d/c)*x*L := by
    calc
      _ = (2*d/c)*(c/v) := by field_simp
      _ ≤ (2*d/c)*(x*L) := mul_le_mul_of_nonneg_left hx (by positivity)
      _ = _ := by ring
  have vR : v*R*(1/v) = R := by field_simp
  have w := mul_le_mul_of_nonneg_right hy hL.le
  have loss : 0 ≤ (2*d + v*R)*R := by positivity
  linarith only [u,vR,w,hz,loss]


private def Fits (B : ℕ) (d c a : ℝ) : Prop :=
  2*d*B + (2*d/c)*(∑ r ∈ Finset.range B, a^(r+1)) +
  c*(∑ r ∈ Finset.range B, a^r) + ((B:ℝ)+1)*a^B < 1

private theorem scale {c v w y : ℝ} (hc : 0 < c) (hv : 0 < v) (hw : 0 < w)
    (h : v ≤ y*w) : c/w ≤ y*(c/v) := by
  rw [← mul_div_assoc, div_le_div_iff₀ hw hv]
  linarith only [mul_le_mul_of_nonneg_left h hc.le]

set_option maxHeartbeats 850000 in
private theorem block_budget {B : ℕ} {d c a : ℝ} (hd : 0 < d) (hc : 0 < c)
    (ha : 0 < a) (fits : Fits B d c a)
    (V : ℕ → ℝ) (hv : ∀ i, 0 < V i)
    (step : ∀ i, V i ≤ a*V (i+1)) (j : ℕ) :
    let L := c / V j
    let R := c / V (j+B)
    let v := fun i : ℕ => V (j+(i+1))
    let δ := fun i : ℕ => d + v i * (R/2)
    R < L ∧ (∑ i ∈ Finset.range B, (2*δ i*(L-R) + 2*δ i*(1/v i))) < L-R := by
  intro L R v δ
  have pl : 0 < L := div_pos hc (hv j)
  have pr : 0 < R := div_pos hc (hv _)
  have end_le : R ≤ a^B*L := scale hc (hv j) (hv _) (decay ha step j B)
  let f := fun i : ℕ => 2*d + (2*d/c)*a^(i+1) + c*a^(B-1-i) + a^B
  have small : (∑ i ∈ Finset.range B, f i)*L + R < L := by
    have e : (∑ i ∈ Finset.range B, f i) + a^B < 1 := by
      unfold f
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.card_range, ← Finset.mul_sum]
      rw [Finset.sum_range_reflect (fun r => a^r) B]
      unfold Fits at fits
      linarith only [fits]
    linarith only [mul_lt_mul_of_pos_right e pl, end_le]
  have hl : R < L := by
    have nn : 0 ≤ ∑ i ∈ Finset.range B, f i := by
      apply Finset.sum_nonneg
      intro i _
      unfold f
      positivity
    linarith only [small, mul_nonneg nn pl.le]
  refine ⟨hl, lt_of_le_of_lt ?_ (lt_sub_iff_add_lt.mpr small)⟩
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have ib : i < B := Finset.mem_range.mp hi
  have hx : c / v i ≤ a^(i+1)*L := scale hc (hv j) (hv _) (decay ha step j (i+1))
  have hy : v i * R ≤ c * a^(B-1-i) := by
    have h := decay ha step (j+(i+1)) (B-1-i)
    rw [show j+(i+1)+(B-1-i) = j+B by omega] at h
    change v i ≤ a^(B-1-i) * V (j+B) at h
    unfold R
    rw [← mul_div_assoc, div_le_iff₀ (hv _)]
    linarith only [mul_le_mul_of_nonneg_left h hc.le]
  exact cost hd hc (hv _) pl pr hx hy end_le


private def Window (V : ℕ → ℝ) (d c : ℝ) (j : ℕ) : Prop :=
  ∃ x : ℝ, 0 < x ∧ ∀ t, x ≤ t → t ≤ x + c/V j →
    ∀ i, i ≤ j → d ≤ gap (V i*t)

private theorem start_window {d c : ℝ} (hd : 0 < d) (hc : c ≤ 1 - 2*d)
    (V : ℕ → ℝ) (hv : ∀ i, 0 < V i) : Window V d c 0 := by
  refine ⟨d/V 0, div_pos hd (hv 0), ?_⟩
  intro t lo hi i hi0
  rw [Nat.eq_zero_of_le_zero hi0]
  have low := (div_le_iff₀ (hv 0)).mp lo
  rw [← add_div] at hi
  have high := (le_div_iff₀ (hv 0)).mp hi
  apply from_band hd 0 <;> push_cast <;> linarith

set_option maxHeartbeats 800000 in
private theorem next_window {B j : ℕ} {d c a : ℝ} (hd : 0 < d) (hc : 0 < c)
    (ha : 0 < a) (fits : Fits B d c a)
    (V : ℕ → ℝ) (hv : ∀ i, 0 < V i)
    (step : ∀ i, V i ≤ a*V (i+1)) (h : Window V d c j) :
    Window V d c (j+B) := by
  obtain ⟨x, xp, good⟩ := h
  let L := c / V j
  let R := c / V (j+B)
  let v := fun i : ℕ => V (j+(i+1))
  let δ := fun i : ℕ => d + v i * (R/2)
  have pr : 0 < R := div_pos hc (hv _)
  have pv (i : ℕ) : 0 < v i := hv _
  have pd (i : ℕ) : 0 < δ i := by
    have := pv i
    unfold δ
    positivity
  obtain ⟨hl, budget⟩ := block_budget hd hc ha fits V hv step j
  let l := x + R/2
  let r := x + L - R/2
  have len : r-l = L-R := by unfold l r; ring
  change R < L at hl
  have hab : l ≤ r := by linarith only [len, hl]
  obtain ⟨s, slo, shi, safe⟩ := find_gap (Finset.range B) v δ hab pd pv (by rw [len]; exact budget)
  unfold l at slo
  unfold r at shi
  refine ⟨s-R/2, by linarith, ?_⟩
  intro t tl th k hk
  change t ≤ s-R/2 + R at th
  by_cases old : k ≤ j
  · exact good t (by linarith) (show t ≤ x+L by linarith) k old
  let i := k-(j+1)
  have inB : i ∈ Finset.range B := Finset.mem_range.mpr (by unfold i; omega)
  have he : v i = V k := by unfold v; rw [show j+(i+1) = k by unfold i; omega]
  rw [← he]
  apply gap_move hd (safe i inB)
  · unfold δ
    linarith only [mul_le_mul_of_nonneg_left tl (pv i).le]
  · unfold δ
    linarith only [mul_le_mul_of_nonneg_left th (pv i).le]

-- Continue the finite family by a geometric tail so that the last
-- (possibly incomplete) block can be treated by the same estimate.
private theorem extend {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (ha : 1 < α)
    (w : Fin n → ℝ) (hp : ∀ j, 0 < w j)
    (grow : ∀ i j : Fin n, i.val + 1 = j.val → α * w i ≤ w j) :
    ∃ V : ℕ → ℝ, (∀ i, 0 < V i) ∧ (∀ i, V i ≤ α⁻¹*V (i+1)) ∧
      ∀ i : Fin n, V i.val = w i := by
  let last : Fin n := ⟨n-1, by omega⟩
  let V := fun i : ℕ => if h : i < n then w ⟨i,h⟩ else α^(i-(n-1))*w last
  have pa : 0 < α := by linarith
  refine ⟨V, ?_, ?_, ?_⟩
  · intro i
    unfold V
    split
    · exact hp _
    · exact mul_pos (pow_pos pa _) (hp _)
  · intro i
    rw [le_inv_mul_iff₀ pa]
    by_cases h : i+1 < n
    · have h' : i < n := by omega
      unfold V
      rw [dite_eq_left h', dite_eq_left h]
      exact grow _ _ rfl
    by_cases h' : i < n
    · unfold V
      rw [dite_eq_left h', dite_eq_right h, show i+1-(n-1) = 1 by omega, pow_one]
      have he : (⟨i,h'⟩ : Fin n) = last := Fin.ext (by unfold last; simp; omega)
      rw [he]
    · unfold V
      rw [dite_eq_right h', dite_eq_right h, show i+1-(n-1) = i-(n-1)+1 by omega, pow_succ]
      exact le_of_eq (by ring)
  · intro i
    unfold V
    rw [dite_eq_left i.isLt]


private theorem sparse {n B : ℕ} {α c : ℝ} (hn : 2 ≤ n) (hb : 1 ≤ B) (ha : 1 < α)
    (hc : 0 < c) (hc' : c ≤ 1 - 2*margin n) (fits : Fits B (margin n) c α⁻¹)
    (w : Fin n → ℝ) (hp : ∀ j, 0 < w j)
    (grow : ∀ i j : Fin n, i.val + 1 = j.val → α * w i ≤ w j) :
    ∃ t : ℝ, 0 < t ∧ ∀ j, margin n ≤ gap (w j * t) := by
  obtain ⟨V, hv, step, matchV⟩ := extend hn ha w hp grow
  have blocks (k : ℕ) : Window V (margin n) c (k*B) := by
    induction k with
    | zero =>
      rw [zero_mul]
      exact start_window (margin_pos n) hc' V hv
    | succ k ih =>
      rw [Nat.succ_mul]
      exact next_window (margin_pos n) hc (inv_pos.mpr (by linarith)) fits V hv step ih
  obtain ⟨x, xp, good⟩ := blocks n
  refine ⟨x, xp, ?_⟩
  intro i
  rw [← matchV i]
  exact good x le_rfl (le_add_of_nonneg_right (div_pos hc (hv _)).le)
    i.val (i.isLt.le.trans (Nat.le_mul_of_pos_right _ hb))

set_option maxHeartbeats 1300000 in
private theorem seven {n : ℕ} (hn : 47 ≤ n) :
    Fits 7 (margin n) (1/7) (19/10)⁻¹ := by
  have h : margin n ≤ 1/48 := (margin_le hn).trans (by norm_num [margin])
  unfold Fits
  norm_num [Finset.sum_range_succ]
  linarith

end ShiftAndBlock

open ShiftAndBlock

set_option maxHeartbeats 1800000 in
theorem Conjectures.LonelyRunner.GeneralCodivisorAndSubtwoLacunary : (by
  classical
  let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
  let PrimIntLRC : ℕ → Prop := fun M =>
    ∀ w : Fin (M - 1) → ℕ, StrictMono w → (∀ k : Fin (M - 1), 0 < w k) →
      Finset.univ.gcd w = 1 →
      ∃ t : ℝ, 0 < t ∧ ∀ k : Fin (M - 1), 1 / (M : ℝ) ≤ ρ ((w k : ℝ) * t)
  exact
    (∀ (n : ℕ), 2 ≤ n →
      let N : ℕ := n + 1
      (∀ M : ℕ, 2 ≤ M → M ≤ n → PrimIntLRC M) →
      ∀ w : Fin n → ℕ, StrictMono w → (∀ j : Fin n, 0 < w j) →
        ∀ (S : Finset (Fin n)) (g : ℕ), S.Nonempty → S ≠ Finset.univ → 2 ≤ g →
          (∀ j : Fin n, j ∉ S → g ∣ w j) →
          (∑ i ∈ S, Nat.gcd g (w i) * ((2 * (g / Nat.gcd g (w i)) + n) / N)) < g →
          ∃ t : ℝ, 0 < t ∧ ∀ j : Fin n, 1 / (N : ℝ) ≤ ρ ((w j : ℝ) * t)) ∧
    (∀ (n : ℕ), 3 ≤ n →
      let N : ℕ := n + 1
      (∀ M : ℕ, 2 ≤ M → M ≤ n → PrimIntLRC M) →
      ∀ w : Fin n → ℕ, StrictMono w → (∀ j : Fin n, 0 < w j) →
        Finset.univ.gcd w = 1 →
        (∃ (i : Fin n) (g : ℕ), 2 ≤ g ∧ ∀ j : Fin n, j ≠ i → g ∣ w j) →
        ∃ t : ℝ, 0 < t ∧ ∀ j : Fin n, 1 / (N : ℝ) ≤ ρ ((w j : ℝ) * t)) ∧
    (∀ (n : ℕ), 7 ≤ n →
      let N : ℕ := n + 1
      (∀ M : ℕ, 2 ≤ M → M ≤ n → PrimIntLRC M) →
      ∀ w : Fin n → ℕ, StrictMono w → (∀ j : Fin n, 0 < w j) →
        Finset.univ.gcd w = 1 →
        (∃ (i₁ i₂ : Fin n) (g : ℕ), i₁ ≠ i₂ ∧ 3 ≤ g ∧
          ∀ j : Fin n, j ≠ i₁ → j ≠ i₂ → g ∣ w j) →
        ∃ t : ℝ, 0 < t ∧ ∀ j : Fin n, 1 / (N : ℝ) ≤ ρ ((w j : ℝ) * t)) ∧
    (∀ (n B : ℕ) (α c : ℝ), 2 ≤ n → 1 ≤ B → 1 < α →
      let N : ℕ := n + 1
      0 < c → c ≤ 1 - 2 / (N : ℝ) →
      (2 * (B : ℝ) / (N : ℝ) +
        (2 / ((N : ℝ) * c)) * (∑ r ∈ Finset.range B, (α⁻¹) ^ (r + 1)) +
        c * (∑ u ∈ Finset.range B, (α⁻¹) ^ u) +
        ((B : ℝ) + 1) * (α⁻¹) ^ B) < 1 →
      ∀ w : Fin n → ℝ, (∀ j : Fin n, 0 < w j) →
        (∀ i j : Fin n, i.val + 1 = j.val → α * w i ≤ w j) →
        ∃ t : ℝ, 0 < t ∧ ∀ j : Fin n, 1 / (N : ℝ) ≤ ρ (w j * t)) ∧
    (∀ (n : ℕ), 47 ≤ n →
      let N : ℕ := n + 1
      ∀ w : Fin n → ℝ, (∀ j : Fin n, 0 < w j) →
        (∀ i j : Fin n, i.val + 1 = j.val → 19 * w i ≤ 10 * w j) →
        ∃ t : ℝ, 0 < t ∧ ∀ j : Fin n, 1 / (N : ℝ) ≤ ρ (w j * t))) := by
  classical
  intro ρ PrimIntLRC
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n hn N ih w hs hp S g hne hu hg hd hb
    exact shift_family hn ih w hs hp S g hne hu hg hd hb
  · intro n hn N ih w hs hp pr hex
    obtain ⟨i,g,hg,hd⟩ := hex
    exact single hn ih w hs hp pr i g hg hd
  · intro n hn N ih w hs hp pr hex
    obtain ⟨i,j,g,ne,hg,hd⟩ := hex
    exact pair hn ih w hs hp pr i j g ne hg hd
  · intro n B α c hn hb ha N hc hc' hfit w hp grow
    have e : 2*margin n = 2/(N:ℝ) := by unfold margin N; ring
    refine sparse hn hb ha hc (by rw [e]; exact hc') ?_ w hp grow
    unfold Fits
    rw [e, show 2/(N:ℝ) * B = 2*(B:ℝ)/N by ring,
      show 2/(N:ℝ) / c = 2 / ((N:ℝ)*c) by ring]
    exact hfit
  · intro n hn N w hp grow
    refine sparse (α := 19/10) (c := 1/7) (B := 7) (by omega) (by decide)
      (by norm_num) (by norm_num) ?_ (seven hn) w hp ?_
    · have h : margin n ≤ 1/48 := (margin_le hn).trans (by norm_num [margin])
      linarith
    · intro i j h
      linarith only [grow i j h]
