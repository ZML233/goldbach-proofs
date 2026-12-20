import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.MxCounting

noncomputable section
open Finset Filter
open scoped Classical

namespace Mx

private abbrev CapsIndex := ℕ × ℕ × ℕ × ℕ × ℕ

private abbrev CapsFiber := Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ

private def capsFiber (Y A B b c e f h : ℕ) : Finset CapsFiber :=
  if h ≠ f then
    (validD B b c e f h).sigma fun d =>
      (smallA A).sigma fun g =>
        (subD Y b c e f h d).sigma fun p =>
          possibilities Y A b c e f h d g p
  else ∅

private theorem card_capsFiber (Y A B b c e f h : ℕ) :
    (capsFiber Y A B b c e f h).card = caps Y A B b c e f h := by
  by_cases hhf : h ≠ f <;> simp [capsFiber, caps, hhf, card_sigma, pieces]

private def capsCode (z : Path4) : Σ _ : CapsIndex, CapsFiber :=
  ⟨param z, z.1.2.1.2, z.2.2.1.1, z.1.1.2.1, z.1.1.1.1⟩

private def capsCodes (Y A B : ℕ) : Finset (Σ _ : CapsIndex, CapsFiber) :=
  (parSet A B).sigma fun t =>
    capsFiber Y A B t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2

private theorem caps_bounds {A B P Q : ℕ} {z : Path4}
    (hz : z ∈ regulars (edges A B P Q)) :
    param z ∈ parSet A B ∧ z.2.2.1.1 ∈ smallA A ∧ walk z := by
  have hw := mem_filter.mp (mem_filter.mp hz).1
  obtain ⟨hedges, hwalk⟩ := hw
  simp only [mem_product, edges, mem_filter, box] at hedges
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hedges
  refine ⟨?_, h₄.1.1.1, hwalk⟩
  simp only [param, parSet, mem_product]
  exact ⟨h₁.1.1.2, h₂.1.1.1, h₃.1.1.1, h₃.1.1.2, h₄.1.1.2⟩

private theorem mem_capsFiber {Y A B b c e f h d g p a : ℕ}
    (hhf : h ≠ f) (hd : d ∈ validD B b c e f h) (hg : g ∈ smallA A)
    (hp : p ∈ subD Y b c e f h d) (ha : a ∈ possibilities Y A b c e f h d g p) :
    (⟨d, g, p, a⟩ : CapsFiber) ∈ capsFiber Y A B b c e f h := by
  simp [capsFiber, hhf, hd, hg, hp, ha]

private theorem capsCode_mem (hi : identity4Goal) {Y A B P Q : ℕ}
    (s : Scale Y A B P Q) {z : Path4} (hz : z ∈ regulars (edges A B P Q)) :
    capsCode z ∈ capsCodes Y A B := by
  obtain ⟨ht, hg, _⟩ := caps_bounds hz
  obtain ⟨hhf, hd, hp, ha, _⟩ := hi s hz
  exact mem_sigma.mpr ⟨ht, mem_capsFiber hhf hd hg hp ha⟩

private theorem caps_row_eq {u v : E} (hb : 0 < u.1.2)
    (hab : u.1 = v.1) (hr : row u = row v) : u = v := by
  have hp : u.2.1 = v.2.1 := congrArg Prod.snd hr
  have ht : total u = total v := congrArg Prod.fst hr
  unfold total at ht
  rw [← hab, ← hp] at ht
  exact Prod.ext hab (Prod.ext hp (Nat.eq_of_mul_eq_mul_left hb (Nat.add_left_cancel ht)))

private theorem caps_col_eq {u v : E} (ha : 0 < u.1.1)
    (hab : u.1 = v.1) (hc : col u = col v) : u = v := by
  have hq := congrArg Prod.snd hc
  change u.2.2 = v.2.2 at hq
  have ht : total u = total v := congrArg Prod.fst hc
  unfold total at ht
  rw [← hab, ← hq] at ht
  exact Prod.ext hab (Prod.ext (Nat.eq_of_mul_eq_mul_left ha (Nat.add_right_cancel ht)) hq)

private def capsValues (k : Σ _ : CapsIndex, CapsFiber) :=
  (k.1.1, k.1.2.1, k.1.2.2.1, k.1.2.2.2.1, k.1.2.2.2.2,
    k.2.1, k.2.2.1, k.2.2.2.2, k.2.2.2.1)

private theorem capsCode_inj (hi : identity4Goal) {Y A B P Q : ℕ}
    (s : Scale Y A B P Q) :
    Set.InjOn capsCode (↑(regulars (edges A B P Q))) := by
  intro z hz w hw hcode
  have hv : vals z = vals w := congrArg capsValues hcode
  simp only [vals, Prod.mk.injEq] at hv
  obtain ⟨hb, hc, he, hf, hh, hd, hg, ha, hp⟩ := hv
  obtain ⟨_, hvalid, _, _, h₁⟩ := hi s hz
  obtain ⟨_, _, _, _, h₂⟩ := hi s hw
  have hne := (mem_filter.mp hvalid).2.2
  rw [← hb, ← hc, ← he, ← hf, ← hh, ← hd, ← hg, ← ha, ← hp] at h₂
  have ht : total z.1.1 = total w.1.1 := by
    exact_mod_cast mul_right_cancel₀ hne (add_right_cancel (h₁.trans h₂.symm))
  obtain ⟨hpar, hgA, hwalk⟩ := caps_bounds hz
  simp only [param, parSet, mem_product] at hpar
  obtain ⟨hbB, hcA, _, hfB, _⟩ := hpar
  obtain ⟨hcz, hrz, hcz', _⟩ := hwalk
  obtain ⟨hcw, hrw, hcw', _⟩ := (caps_bounds hw).2.2
  have h₁₁ : z.1.1 = w.1.1 := caps_row_eq
    (mem_filter.mp hbB).2.pos (Prod.ext ha hb) (Prod.ext ht hp)
  have h₁₂ : z.1.2 = w.1.2 := caps_col_eq
    (Nat.zero_lt_of_lt (mem_Ioc.mp hcA).1) (Prod.ext hc hd)
    (hcz.symm.trans ((congrArg col h₁₁).trans hcw))
  have h₂₁ : z.2.1 = w.2.1 := caps_row_eq
    (mem_filter.mp hfB).2.pos (Prod.ext he hf)
    (hrz.symm.trans ((congrArg row h₁₂).trans hrw))
  have h₂₂ : z.2.2 = w.2.2 := caps_col_eq
    (Nat.zero_lt_of_lt (mem_Ioc.mp hgA).1) (Prod.ext hg hh)
    (hcz'.symm.trans ((congrArg col h₂₁).trans hcw'))
  exact Prod.ext (Prod.ext h₁₁ h₁₂) (Prod.ext h₂₁ h₂₂)

theorem toCaps (hi : identity4Goal) {Y A B P Q : ℕ} (s : Scale Y A B P Q) :
 (regulars (edges A B P Q)).card ≤ ∑ t ∈ parSet A B, caps Y A B t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 := by
  calc
    _ ≤ (capsCodes Y A B).card :=
      card_le_card_of_injOn capsCode (fun _ hz => capsCode_mem hi s hz) (capsCode_inj hi s)
    _ = _ := by simp only [capsCodes, card_sigma, card_capsFiber]

end Mx
