import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.MxBase

noncomputable section
open Finset Filter
open scoped Classical

namespace Mx

theorem scales {k i j : ℕ} (hk : 20 ≤ k) (hi : i < k) (hj : j < k) :
    Scale (8^k) (ax k i) (bx k j) (px k i) (qx k j) := by
  have h8 : 0 < (8 : ℕ) := by decide
  constructor
  · exact le_trans (by decide : (10 : ℕ)^10 ≤ 8^20) (Nat.pow_le_pow_right h8 hk)
  · unfold ax
    rw [← pow_mul]
    exact Nat.pow_le_pow_right h8 (by omega)
  · unfold ax
    rw [← pow_mul]
    exact Nat.pow_le_pow_right h8 (by omega)
  · unfold bx
    rw [← pow_mul]
    exact Nat.pow_le_pow_right h8 (by omega)
  · unfold bx
    rw [← pow_mul]
    exact Nat.pow_le_pow_right h8 (by omega)
  · unfold px
    rw [← pow_mul]
    exact Nat.pow_le_pow_right h8 (by omega)
  · unfold px
    rw [← pow_mul]
    exact Nat.pow_le_pow_right h8 (by omega)
  · unfold qx
    rw [← pow_mul]
    exact Nat.pow_le_pow_right h8 (by omega)
  · unfold qx
    rw [← pow_mul]
    exact Nat.pow_le_pow_right h8 (by omega)
  · unfold ax px
    rw [← pow_add, ← pow_mul]
    exact congrArg (fun m : ℕ => (8 : ℕ)^m) (by omega)
  · unfold bx qx
    rw [← pow_add, ← pow_mul]
    exact congrArg (fun m : ℕ => (8 : ℕ)^m) (by omega)

private theorem index_le {c i r a : ℕ}
    (ha : 8^(c+i) < a) (hb : a ≤ 4*8^(c+r)) : i ≤ r := by
  by_contra! h
  have hpow : 8^(c+r+1) ≤ (8 : ℕ)^(c+i) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ] at hpow
  omega

theorem disjointSlice {k i j r s : ℕ} (h : (i,j) ≠ (r,s)) :
    Disjoint (edges (ax k i) (bx k j) (px k i) (qx k j))
      (edges (ax k r) (bx k s) (px k r) (qx k s)) := by
  refine Finset.disjoint_left.mpr ?_
  intro e he hf
  simp only [edges, box, pr, mem_filter, mem_product, mem_Ioc, ax, bx] at he hf
  obtain ⟨⟨⟨⟨ai, ia⟩, ⟨⟨bj, jb⟩, _⟩⟩, _⟩, _⟩ := he
  obtain ⟨⟨⟨⟨ar, ra⟩, ⟨⟨bs, sb⟩, _⟩⟩, _⟩, _⟩ := hf
  exact h (Prod.ext (le_antisymm (index_le ai ra) (index_le ar ia))
    (le_antisymm (index_le bj sb) (index_le bs jb)))

private theorem image_bound {Y n : ℕ} (hY : 165 ≤ Y) {F : Finset E} (f : E → V)
    (hf : ∀ e ∈ F, (f e).1 ≤ 32*Y^4800 ∧ (f e).2 ≤ 4*Y^n) :
    (F.image f).card ≤ Y^(4800+n+1) := by
  have hy : 0 < Y := by omega
  have ht : 0 < Y^4800 := by positivity
  have hu : 0 < Y^n := by positivity
  calc
    (F.image f).card ≤ (range (32*Y^4800+1) ×ˢ range (4*Y^n+1)).card := by
      apply card_le_card
      intro v hv
      obtain ⟨e, he, rfl⟩ := mem_image.mp hv
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hf e he).1),
        mem_range.mpr (Nat.lt_succ_of_le (hf e he).2)⟩
    _ = (32*Y^4800+1) * (4*Y^n+1) := by rw [card_product, card_range, card_range]
    _ ≤ (33*Y^4800) * (5*Y^n) := Nat.mul_le_mul (by omega) (by omega)
    _ = Y^(4800+n) * 165 := by
      rw [pow_add, mul_mul_mul_comm, mul_comm (33 * 5), show (33 : ℕ) * 5 = 165 by decide]
    _ ≤ Y^(4800+n+1) := by
      rw [pow_succ Y (4800+n)]
      exact Nat.mul_le_mul_left _ hY

private theorem product_bound {a p A P Y : ℕ} (ha : a ≤ 4*A) (hp : p ≤ 4*P)
    (hap : A*P = Y^4800) : a*p ≤ 16*Y^4800 := by
  calc
    a*p ≤ 4*A * (4*P) := Nat.mul_le_mul ha hp
    _ = 16*Y^4800 := by rw [mul_mul_mul_comm, hap, show (4 : ℕ) * 4 = 16 by decide]

private theorem log_bound {Y p n : ℕ} (hY : 0 < Y) (hn : 1 ≤ n) (hp : Y^n ≤ p) :
    logN Y ≤ Real.log (p : ℝ) := by
  have h : Y ≤ p := calc
    Y = Y^1 := (pow_one _).symm
    _ ≤ Y^n := Nat.pow_le_pow_right hY hn
    _ ≤ p := hp
  exact Real.log_le_log (by exact_mod_cast hY) (by exact_mod_cast h)

theorem sizeEdges {Y A B P Q : ℕ} (h : Scale Y A B P Q) :
    ((edges A B P Q).image row).card ≤ Y^8005 ∧
    ((edges A B P Q).image col).card ≤ Y^8003 ∧
    ∀ e ∈ edges A B P Q, e.2.1 ≤ Y^3205 ∧ Y^4800 ≤ total e ∧
      total e ≤ 32*Y^4800 ∧ (logN Y)^2 ≤ mass e := by
  have hY : 165 ≤ Y := le_trans (by decide : 165 ≤ (10 : ℕ)^10) h.big
  have hy : 0 < Y := by omega
  have hlog : 0 ≤ logN Y := Real.log_nonneg (by exact_mod_cast (show 1 ≤ Y by omega))
  have bounds : ∀ e ∈ edges A B P Q,
      e.2.1 ≤ 4*Y^3204 ∧ e.2.2 ≤ 4*Y^3202 ∧ Y^4800 ≤ total e ∧
      total e ≤ 32*Y^4800 ∧ (logN Y)^2 ≤ mass e := by
    intro e he
    simp only [edges, box, pr, mem_filter, mem_product, mem_Ioc] at he
    obtain ⟨⟨⟨⟨ha, ha'⟩, ⟨⟨_, hb'⟩, _⟩⟩, ⟨⟨⟨hp, hp'⟩, _⟩, ⟨⟨hq, hq'⟩, _⟩⟩⟩, _⟩ := he
    refine ⟨hp'.trans (Nat.mul_le_mul_left _ h.ph), hq'.trans (Nat.mul_le_mul_left _ h.qh),
      ?_, ?_, ?_⟩
    · calc
        Y^4800 = A*P := h.ap.symm
        _ ≤ e.1.1 * e.2.1 := Nat.mul_le_mul ha.le hp.le
        _ ≤ total e := Nat.le_add_right _ _
    · have hap := product_bound ha' hp' h.ap
      have hbq := product_bound hb' hq' h.bq
      unfold total
      omega
    · have lp := log_bound hy (by decide : 1 ≤ 3203) (h.pl.trans hp.le)
      have lq := log_bound hy (by decide : 1 ≤ 3201) (h.ql.trans hq.le)
      rw [pow_two]
      exact mul_le_mul lp lq hlog (hlog.trans lp)
  rw [show 8005 = 4800+3204+1 by decide, show 8003 = 4800+3202+1 by decide]
  refine ⟨image_bound (n := 3204) hY row ?_, image_bound (n := 3202) hY col ?_, ?_⟩
  · intro e he
    obtain ⟨hp, _, _, ht, _⟩ := bounds e he
    exact ⟨ht, hp⟩
  · intro e he
    obtain ⟨_, hq, _, ht, _⟩ := bounds e he
    exact ⟨ht, hq⟩
  · intro e he
    obtain ⟨hp, _, rest⟩ := bounds e he
    refine ⟨hp.trans ?_, rest⟩
    rw [show 3205 = 3204 + 1 by decide, pow_succ Y 3204, mul_comm (Y^3204)]
    exact Nat.mul_le_mul_right _ (by omega)

end Mx
