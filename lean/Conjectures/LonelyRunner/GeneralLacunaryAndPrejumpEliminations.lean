import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace QixiRun

def safe (r x : ℝ) : Prop := r ≤ min (Int.fract x) (1 - Int.fract x)

lemma cell {r x : ℝ} (hr : 0 < r) (k : ℤ)
    (ha : k + r ≤ x) (hb : x ≤ (k : ℝ) + 1 - r) : safe r x := by
  have h : Int.fract x = x - (k : ℝ) :=
    Int.fract_eq_iff.mpr ⟨by linarith, by linarith, k, by ring⟩
  unfold safe
  rw [h]
  exact le_min (by linarith) (by linarith)

lemma place (r v t : ℝ) (hr : 0 < r) (hv : 0 < v) :
    ∃ u : ℝ, t ≤ u ∧ v * u ≤ v * t + 1 ∧
      ∀ s, u ≤ s → v * (s - u) ≤ 1 - 2*r → safe r (v*s) := by
  let k := ⌈v*t-r⌉
  have ha : v*t-r ≤ (k:ℝ) := Int.le_ceil _
  have hb : (k:ℝ) < v*t-r+1 := Int.ceil_lt_add_one _
  let u := ((k:ℝ) + r) / v
  have he : v*u = (k:ℝ) + r := by unfold u; field_simp
  refine ⟨u, (mul_le_mul_iff_right₀ hv).mp (by linarith), by linarith, ?_⟩
  intro s hu hs
  exact cell hr k (by linarith [mul_le_mul_of_nonneg_left hu hv.le]) (by linarith)

lemma lac {n : ℕ} (w : Fin n → ℕ) (hp : ∀ i, (0:ℝ) < w i)
    (r : ℝ) (hr : 0 < r) (hd : 0 ≤ 1 - 2*r)
    (h : ∀ i j : Fin n, i.val + 1 = j.val →
      (w i : ℝ) * (2 - 2*r) ≤ w j * (1 - 2*r)) :
    ∀ k : ℕ, ∀ hk : k < n, ∃ t : ℝ, 0 < t ∧ ∀ s, t ≤ s →
      (w ⟨k,hk⟩ : ℝ) * (s-t) ≤ 1 - 2*r →
      ∀ j : Fin n, j.val ≤ k → safe r (w j * s) := by
  intro k
  induction k with
  | zero =>
    intro hk
    obtain ⟨t, ht, _, H⟩ := place r (w ⟨0,hk⟩) 1 hr (hp _)
    refine ⟨t, by linarith, ?_⟩
    intro s hs hst j hj
    have he : j = ⟨0,hk⟩ := Fin.ext (by simp; omega)
    rw [he]
    exact H s hs hst
  | succ k ih =>
    intro hk
    let i : Fin n := ⟨k, by omega⟩
    let j : Fin n := ⟨k+1,hk⟩
    obtain ⟨t, ht, H⟩ := ih i.isLt
    obtain ⟨u, hu, huv, U⟩ := place r (w j) t hr (hp j)
    refine ⟨u, ht.trans_le hu, ?_⟩
    intro s hs hsu a ha
    by_cases he : a.val = k+1
    · rw [show a = j from Fin.ext he]
      exact U s hs hsu
    have b : (w j:ℝ)*(s-t) ≤ 2 - 2*r := by
      change (w j:ℝ)*(s-u) ≤ _ at hsu
      linarith
    refine H s (hu.trans hs) ?_ a (by omega)
    apply (mul_le_mul_iff_right₀ (hp j)).mp
    calc
      _ = (w i:ℝ) * ((w j:ℝ) * (s-t)) := by change (w j:ℝ)*((w i:ℝ)*(s-t)) = _; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left b (hp i).le).trans (h i j rfl)

lemma fracDiv (a d : ℕ) (hd : 0 < d) :
    Int.fract ((a:ℝ)/d) = (↑(a % d):ℝ) / d := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have he : (↑(a % d):ℝ) + d * (↑(a/d):ℝ) = a := by exact_mod_cast Nat.mod_add_div a d
  refine Int.fract_eq_iff.mpr ⟨by positivity, (div_lt_one hd').mpr ?_, ((a / d : ℕ):ℤ), ?_⟩
  · exact_mod_cast Nat.mod_lt a hd
  · rw [Int.cast_natCast]
    rw [← sub_div, div_eq_iff hd'.ne']
    linarith

end QixiRun
open QixiRun

theorem Conjectures.LonelyRunner.GeneralLacunaryAndPrejumpEliminations : (by
  classical
  let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
  exact
    ∀ (n : ℕ), 2 ≤ n →
    let N : ℕ := n + 1
    ∀ w : Fin n → ℕ, StrictMono w → (∀ j : Fin n, 0 < w j) →
      ((∀ i j : Fin n, i.val + 1 = j.val → 2 * (N - 1) * w i ≤ (N - 2) * w j) →
        ∃ t : ℝ, 0 < t ∧ ∀ j : Fin n, 1 / (N : ℝ) ≤ ρ ((w j : ℝ) * t)) ∧
      ((∃ d : ℕ, 2 ≤ d ∧ d ≤ N ∧ ∀ j : Fin n, w j % d ≠ 0) →
        ∃ t : ℝ, 0 < t ∧ ∀ j : Fin n, 1 / (N : ℝ) ≤ ρ ((w j : ℝ) * t)) ∧
      (∀ (D a : ℕ) (last : Fin n),
        (∀ j : Fin n, j ≤ last) →
        N < D → D < 2 * N →
        (∀ j : Fin n, w j % D ≠ 0) →
        (a * w last) % D = 1 →
        let m : ℕ := if 2 * D ≤ 3 * N then 2 else 3
        (∀ j : Fin n, j ≠ last → (m : ℝ) / (D : ℝ) ≤ ρ ((a : ℝ) * (w j : ℝ) / (D : ℝ))) →
        ∃ t : ℝ, 0 < t ∧ ∀ j : Fin n, 1 / (N : ℝ) ≤ ρ ((w j : ℝ) * t))) := by
  intro ρ n hn N w hw pos
  let r : ℝ := 1 / (N:ℝ)
  have hN : 3 ≤ N := by unfold N; omega
  have hNr : (3:ℝ) ≤ N := by exact_mod_cast hN
  have np : (0:ℝ) < N := by linarith
  have hp : ∀ i, (0:ℝ) < w i := fun i => by exact_mod_cast pos i
  have hr : 0 < r := by unfold r; positivity
  have hd : 0 ≤ 1 - 2*r := by unfold r; field_simp; linarith
  refine ⟨?_,?_,?_⟩
  · intro hg
    have ratio : ∀ i j : Fin n, i.val + 1 = j.val →
        (w i : ℝ) * (2 - 2*r) ≤ w j * (1 - 2*r) := by
      intro i j he
      have h : (2:ℝ) * (↑(N-1:ℕ):ℝ) * w i ≤ (↑(N-2:ℕ):ℝ) * w j := by
        exact_mod_cast hg i j he
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_sub (by omega : 2 ≤ N)] at h
      push_cast at h
      unfold r
      field_simp
      linarith
    obtain ⟨t,ht,H⟩ := lac w hp r hr hd ratio (n-1) (by omega)
    exact ⟨t,ht,fun j => H t le_rfl (by simpa using hd) j (by omega)⟩
  · rintro ⟨d,hd2,hdN,hm⟩
    have dp : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    refine ⟨1/(d:ℝ),by positivity,?_⟩
    intro j
    unfold ρ
    rw [← mul_div_assoc, mul_one, fracDiv (w j) d (by omega)]
    refine le_trans (one_div_le_one_div_of_le dp (by exact_mod_cast hdN)) (le_min ?_ ?_)
    · exact (div_le_div_iff_of_pos_right dp).mpr (by exact_mod_cast (show 1 ≤ w j % d from Nat.one_le_iff_ne_zero.mpr (hm j)))
    · have b : (↑(w j % d):ℝ) + 1 ≤ d := by exact_mod_cast (show w j % d + 1 ≤ d from Nat.mod_lt (w j) (by omega : 0 < d))
      field_simp
      linarith
  · intro D a last hlast hD h2D hmod ha m h
    have dp : (0:ℝ) < D := by exact_mod_cast (by omega : 0 < D)
    have hgap : 0 < r - 1/(D:ℝ) := by
      unfold r
      exact sub_pos.mpr (one_div_lt_one_div_of_lt np (by exact_mod_cast hD))
    have hbudget : 2*r - 1/(D:ℝ) ≤ (m:ℝ)/D := by
      unfold r m
      split
      · have z : (2:ℝ)*D ≤ 3*N := by exact_mod_cast (by omega : 2*D ≤ 3*N)
        push_cast
        field_simp
        linarith
      · have z : (D:ℝ) < 2*N := by exact_mod_cast h2D
        push_cast
        field_simp
        linarith
    let δ := (r - 1/(D:ℝ))/(w last:ℝ)
    have δp : 0 < δ := div_pos hgap (hp _)
    have δeq : (w last:ℝ) * δ = r - 1/(D:ℝ) := by
      exact mul_div_cancel₀ _ (hp last).ne'
    refine ⟨(a:ℝ)/D+δ, by positivity, ?_⟩
    intro j
    let x := (a:ℝ)*w j/D
    have he : (w j:ℝ)*((a:ℝ)/D+δ) = x + w j * δ := by unfold x; ring
    rw [he]
    change safe r _
    have hf : x - Int.fract x = (⌊x⌋:ℝ) := Int.self_sub_fract x
    apply cell hr ⌊x⌋
    · by_cases je : j = last
      · have hff : Int.fract x = 1/(D:ℝ) := by
          unfold x
          rw [je, ← Nat.cast_mul, fracDiv _ _ (by omega), ha, Nat.cast_one]
        rw [je]
        linarith
      · have h0 : (m:ℝ)/D ≤ Int.fract x := (le_min_iff.mp (h j je)).1
        linarith [mul_pos (hp j) δp]
    · by_cases je : j = last
      · have hff : Int.fract x = 1/(D:ℝ) := by
          unfold x
          rw [je, ← Nat.cast_mul, fracDiv _ _ (by omega), ha, Nat.cast_one]
        rw [je]
        linarith
      · have h0 : (m:ℝ)/D ≤ 1 - Int.fract x := (le_min_iff.mp (h j je)).2
        have bd : (w j:ℝ) ≤ w last := by exact_mod_cast hw.monotone (hlast j)
        linarith [mul_le_mul_of_nonneg_right bd δp.le]
