import Mathlib
import Conjectures.LonelyRunner.ReducedDenominatorTest

namespace FastRace
noncomputable def sep (x : ℝ) := min (Int.fract x) (1 - Int.fract x)

theorem sep_bound {x d : ℝ} {z : ℤ} (hd : 0 < d)
    (lo : (z : ℝ) + d ≤ x) (hi : x ≤ (z : ℝ) + 1 - d) : d ≤ sep x := by
  have e : Int.fract x = x - z :=
    Int.fract_eq_iff.mpr ⟨by linarith,by linarith,z,by ring⟩
  unfold sep
  rw [e]
  exact le_min (by linarith) (by linarith)

variable {n : ℕ}
theorem segment {x y d r : ℝ} (hd : 0 < d) (hr : 0 ≤ r)
    (ub : r + 2*d ≤ 1) (hlen : 2*(r+d) ≤ y - x) :
    ∃ a, x ≤ a ∧ a+r ≤ y ∧ ∀ z : ℝ, a ≤ z → z ≤ a+r → d ≤ sep z := by
  let k := ⌊x-d⌋
  have l : (k : ℝ) ≤ x-d := Int.floor_le _
  have u : x-d < (k : ℝ)+1 := Int.lt_floor_add_one _
  by_cases h : x+r ≤ (k : ℝ)+1-d
  · refine ⟨x,le_rfl,by linarith,fun z hz hz' => sep_bound (z:=k) hd ?_ ?_⟩ <;> linarith
  · refine ⟨(k : ℝ)+1+d,by linarith,by linarith,fun z hz hz' => sep_bound (z:=k+1) hd ?_ ?_⟩ <;>
      push_cast <;> linarith

theorem extend {u v d a b r : ℝ} (hd : 0 < d) (hr : 0 ≤ r)
    (ub : r+2*d ≤ 1) (hu : 0 < u) (hv : 2*u ≤ v)
    (hlen : r+d = u*(b-a)) :
    ∃ c e, a ≤ c ∧ c ≤ e ∧ e ≤ b ∧ r = v*(e-c) ∧
    ∀ t : ℝ, c ≤ t → t ≤ e → d ≤ sep (v*t) := by
  have vp : 0 < v := by linarith
  have ab : 0 < b-a := pos_of_mul_pos_right (by linarith : 0 < u*(b-a)) hu.le
  have key : 2*(r+d) ≤ v*b - v*a := by
    linarith [mul_le_mul_of_nonneg_right hv ab.le]
  obtain ⟨s,hs,he,g⟩ := segment hd hr ub key
  refine ⟨s/v,(s+r)/v,(le_div_iff₀' vp).mpr hs,div_le_div_of_nonneg_right (by linarith) vp.le,
    (div_le_iff₀' vp).mpr he,?_,?_⟩
  · rw [mul_sub,mul_div_cancel₀ _ vp.ne',mul_div_cancel₀ _ vp.ne']
    ring
  · exact fun t l r => g _ ((div_le_iff₀' vp).mp l) ((le_div_iff₀' vp).mp r)
end FastRace

namespace FastRace
variable {n : ℕ}
theorem doubling (hn : 1 ≤ n) (w : Fin n → ℝ) (hw : ∀ j, 0 < w j)
    (h : ∀ i j : Fin n, i.val + 1 = j.val → 2*w i ≤ w j) :
    ∃ t : ℝ, 0 < t ∧ ∀ j, 1 / ((n+1 : ℕ) : ℝ) ≤ sep (w j*t) := by
  let d : ℝ := 1 / ((n+1 : ℕ) : ℝ)
  have hd : 0 < d := by unfold d; positivity
  have id : ((n : ℝ)+1)*d = 1 := by
    unfold d; push_cast; field_simp
  have enough (i : ℕ) (hi : i < n) :
      0 ≤ 1 - (i+2 : ℝ)*d := by
    have l : (i : ℝ) + 2 ≤ (n : ℝ) + 1 := by exact_mod_cast (show i + 2 ≤ n+1 by omega)
    linarith [mul_le_mul_of_nonneg_right l hd.le]
  have run (i : ℕ) (hi : i < n) :
      ∃ a b, 0 < a ∧ a ≤ b ∧ 1 - ((i : ℝ)+2)*d = w ⟨i,hi⟩ * (b-a) ∧
      ∀ j : Fin n, j.val ≤ i → ∀ t : ℝ, a ≤ t → t ≤ b → d ≤ sep (w j * t) := by
    induction i with
    | zero =>
      let v := w ⟨0,hi⟩
      have hv : 0 < v := hw _
      have h2 : 0 ≤ 1 - (0+2 : ℝ)*d := by simpa using enough 0 hi
      refine ⟨d/v,(1-d)/v,div_pos hd hv,div_le_div_of_nonneg_right (by linarith) hv.le,?_,?_⟩
      · change _ = v * _
        rw [mul_sub,mul_div_cancel₀ _ hv.ne',mul_div_cancel₀ _ hv.ne']
        push_cast; ring
      · intro j hj t l u
        have ej : j = ⟨0,hi⟩ := Fin.ext (by simp; omega)
        rw [ej]
        apply sep_bound (z:=0) hd
        · simpa [v] using (div_le_iff₀' hv).mp l
        · simpa [v] using (le_div_iff₀' hv).mp u
    | succ i ih =>
      have hi' : i < n := by omega
      obtain ⟨a,b,ha,_,e,g⟩ := ih hi'
      have ub : 1 - ((↑(i+1 : ℕ) : ℝ)+2)*d + 2*d ≤ 1 := by
        linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (i+1)) hd.le]
      obtain ⟨c,f,hc,cf,hf,he,G⟩ := extend (a:=a) (b:=b) hd (enough (i+1) hi) ub
        (hw ⟨i,hi'⟩) (h _ ⟨i+1,hi⟩ rfl) (by push_cast; linarith)
      refine ⟨c,f,ha.trans_le hc,cf,he,?_⟩
      intro j hj t hl hu
      rcases lt_or_eq_of_le hj with hj|hj
      · exact g j (by omega) t (hc.trans hl) (hu.trans hf)
      · rw [show j = ⟨i+1,hi⟩ from Fin.ext hj]
        exact G t hl hu
  obtain ⟨a,b,ha,l,_,g⟩ := run (n-1) (by omega)
  exact ⟨a,ha,fun j => g j (by omega) _ le_rfl l⟩
end FastRace

namespace FastRace
variable {n : ℕ}
theorem missing (w : Fin n → ℕ) :
    ∃ b : ℕ, 0 < b ∧ b ≤ n+1 ∧ (∀ i, w i ≠ b) ∧ (n+1 < 2*b → ∀ i, w i ≠ 2*b) := by
  by_contra h
  have cov (j : Fin (n+1)) :
      ∃ i, w i = j.val+1 ∨ (n+1 < 2*(j.val+1) ∧ w i = 2*(j.val+1)) := by
    by_contra! hh
    exact h ⟨j.val+1,by omega,by omega,fun i => (hh i).1,fun e i => (hh i).2 e⟩
  choose f g using cov
  have hf : Function.Injective f := by
    intro a b e
    have u := g a
    rw [e] at u
    have v := g b
    exact Fin.ext (by omega)
  have bound := Fintype.card_le_of_injective f hf
  simp at bound

theorem small (hn : 2 ≤ n) (p : ℕ) (hp : p.Prime) (hp' : p < 2 * (n+1))
    (w : Fin n → ℕ) (hw : ∀ j, 0 < w j)
    (hmax : ∀ i, w i < p - (n+1)/2) :
    ∃ t : ℝ, 0 < t ∧ ∀ j, 1 / ((n+1 : ℕ) : ℝ) ≤ sep ((w j : ℝ)*t) := by
  have solve (D : ℕ) (hD : 2 ≤ D) (hd : D ≤ 2*(n+1))
      (h0 : ∀ i, w i % D ≠ 0)
      (h : D ≤ n+1 ∨ ∃ b, 0 < b ∧ b < D ∧ Nat.Coprime b D ∧
        ∀ i, w i % D ≠ b ∧ w i % D ≠ D-b) :
      ∃ t : ℝ, 0 < t ∧ ∀ j, 1 / ((n+1 : ℕ) : ℝ) ≤ sep ((w j : ℝ)*t) := by
    obtain ⟨a,ha,_,_,g⟩ := (Conjectures.LonelyRunner.ReducedDenominatorTest
      (n+1) D (by omega) hD hd w hw).mpr ⟨h0,h⟩
    refine ⟨a / (D : ℝ),by positivity,fun j => ?_⟩
    rw [← mul_div_assoc]
    exact g j
  have l (i) : w i < p := by have := hmax i; omega
  obtain ⟨b,hb,le,h1,h2⟩ := missing w
  by_cases he : n+1 < 2*b
  · apply solve b (by omega) (by omega) _ (.inl le)
    intro i hi
    obtain ⟨c,hc⟩ := Nat.dvd_of_mod_eq_zero hi
    have cl : c < 3 := by
      apply (Nat.mul_lt_mul_left hb).mp
      have := hmax i
      omega
    have u := hw i
    have v := h1 i
    have r := h2 he i
    interval_cases c <;> simp [mul_two] at hc <;> omega
  · refine solve p hp.two_le hp'.le ?_ ?_
    · intro i
      rw [Nat.mod_eq_of_lt (l i)]
      exact (hw i).ne'
    have bp : b < p := by have := hmax ⟨0,by omega⟩; omega
    refine Or.inr ⟨b,hb,bp,(hp.coprime_iff_not_dvd.mpr (fun e =>
      bp.not_ge (Nat.le_of_dvd hb e))).symm,?_⟩
    intro i
    rw [Nat.mod_eq_of_lt (l i)]
    exact ⟨h1 i,by have := hmax i; omega⟩
end FastRace

open FastRace
theorem Conjectures.LonelyRunner.ExactRatioTwoLacunaryAndSmallSpeed : (by
  classical
  let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
  exact
    (∀ (n : ℕ), 1 ≤ n →
      let N : ℕ := n + 1
      ∀ w : Fin n → ℝ, (∀ j : Fin n, 0 < w j) →
        (∀ i j : Fin n, i.val + 1 = j.val → 2 * w i ≤ w j) →
        ∃ t : ℝ, 0 < t ∧ ∀ j : Fin n, 1 / (N : ℝ) ≤ ρ (w j * t)) ∧
    (∀ (n : ℕ), 2 ≤ n →
      let N : ℕ := n + 1
      ∀ (p : ℕ) (last : Fin n),
        p.Prime → p < 2 * N → (∀ j : Fin n, j ≤ last) →
        ∀ w : Fin n → ℕ, StrictMono w → (∀ j : Fin n, 0 < w j) →
          w last < p - N / 2 →
          ∃ t : ℝ, 0 < t ∧ ∀ j : Fin n, 1 / (N : ℝ) ≤ ρ ((w j : ℝ) * t)) ∧
    (∀ (n : ℕ), 2 ≤ n →
      let N : ℕ := n + 1
      ∀ (first last : Fin n),
        (∀ j : Fin n, first ≤ j) → (∀ j : Fin n, j ≤ last) →
        ∀ w : Fin n → ℕ, StrictMono w → 2 ≤ w first → w last ≤ 2 * N - 2 →
          ∀ j : Fin n, 1 / (N : ℝ) ≤ ρ ((w j : ℝ) * (1 / (2 * (N : ℝ)))))) := by
  classical
  refine ⟨fun n hn => doubling hn,?_,?_⟩
  · intro n hn
    dsimp only
    intro p last hp hp' hl w h hw hmax
    exact small hn p hp hp' w hw (fun i => (h.monotone (hl i)).trans_lt hmax)
  · intro n hn
    dsimp only
    intro first last hf hl w h hmin hmax j
    let N : ℝ := ((n+1 : ℕ) : ℝ)
    have hp : 0 < N := by unfold N; positivity
    have lo : (2 : ℝ) ≤ w j := by exact_mod_cast hmin.trans (h.monotone (hf j))
    have hi : (w j : ℝ) + 2 ≤ 2*N := by
      unfold N
      exact_mod_cast (show w j + 2 ≤ 2 * (n+1) by have := h.monotone (hl j); omega)
    change 1/N ≤ sep ((w j : ℝ) * (1/(2*N)))
    refine sep_bound (z:=0) (by positivity) ?_ ?_ <;> push_cast <;> field_simp <;> linarith
