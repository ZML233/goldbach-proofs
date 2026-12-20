import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.BandsBase

/-!
Keep just the sources that survive the common sieve. One inward step from
the witness in layer one produces a surviving source in layer zero. Match
the labels on this restricted set, then keep only the activated sources.
The extra final layer absorbs the last outward steps.
-/

namespace Drift

open Finset Filter

namespace Ladder

variable {t y p z L M i : ℕ} {A S : Finset ℕ} {level : ℕ → ℕ}

private theorem positive_count (ht : 40 ≤ t) : 0 < 2^(t^2) / t^40 := by
  apply Nat.div_pos _ (Nat.pow_pos (by omega))
  calc
    t^40 ≤ (2^t)^40 := Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _
    _ = 2^(t*40) := (Nat.pow_mul _ _ _).symm
    _ ≤ 2^(t^2) := Nat.pow_le_pow_right (by decide) (by
      rw [pow_two]
      exact Nat.mul_le_mul_left t ht)

private theorem inward_nonempty (y p : ℕ) :
    (R y p).Nonempty ∧ (Lft y p).Nonempty := by
  constructor <;> apply Nonempty.image
  · exact ⟨10, by simp [Local.right]⟩
  · unfold Local.left
    split_ifs <;> simp

private theorem zero_exit (hL : 0 < L) (hs :
    (Land S level L i (R y p) ∧ Land S level L 0 (Lft y p)) ∨
    (Land S level L i (Lft y p) ∧ Land S level L 0 (R y p))) :
    ∃ z ∈ Out y p, z ∈ S ∧ level z = 0 := by
  obtain ⟨⟨r, hr⟩, ⟨l, hl⟩⟩ := inward_nonempty y p
  rcases hs with ⟨_, h⟩ | ⟨_, h⟩
  · exact ⟨l, mem_union_right _ hl, h l hl hL⟩
  · exact ⟨r, mem_union_left _ hr, h r hr hL⟩

private theorem out_bound (hy : y ≤ M^2) (hp : p ≤ M^2) (hz : z ∈ Out y p) :
    z ≤ M^2 + M^2 + 100 := by
  rcases mem_union.mp hz with h | h
  · obtain ⟨u, hu, rfl⟩ := mem_image.mp h
    have := (Local.limits_right hu).2.1
    omega
  · obtain ⟨u, hu, rfl⟩ := mem_image.mp h
    have := (Local.limits_left hu).2.1
    omega

private def layers (A : Finset ℕ) (level : ℕ → ℕ) (L M i : ℕ) :=
  if i < L then A.filter (fun y => level y = i) else Icc 0 (M^2 + M^2 + 100)

private theorem mem_layers (hi : i < L) :
    y ∈ layers A level L M i ↔ y ∈ A ∧ level y = i := by
  rw [layers, ite_eq_left hi, mem_filter]

private theorem union_layers (hh : ∀ y ∈ A, level y < L) :
    (range L).biUnion (layers A level L M) = A := by
  ext y
  rw [mem_biUnion]
  constructor
  · rintro ⟨i, hi, hy⟩
    exact ((mem_layers (mem_range.mp hi)).mp hy).1
  · intro hy
    exact ⟨_, mem_range.mpr (hh y hy), (mem_layers (hh y hy)).mpr ⟨hy, rfl⟩⟩

private theorem close {D : Finset ℕ}
    (hy : y ≤ M^2) (hp : p ≤ M^2) (hc : Out y p ∩ S ⊆ A)
    (hd : D ⊆ Out y p) (hl : Land S level L i D) :
    D ⊆ layers A level L M i := by
  intro z hz
  by_cases hi : i < L
  · obtain ⟨hs, he⟩ := hl z hz hi
    exact (mem_layers hi).mpr ⟨hc (mem_inter.mpr ⟨hd hz, hs⟩), he⟩
  · rw [layers, ite_eq_right hi]
    exact mem_Icc.mpr ⟨Nat.zero_le _, out_bound hy hp (hd hz)⟩

theorem build (ht : 40 ≤ t) (hb : Bands t) (he : Eligible t) (hs : Selectable t) :
    Ladder t := by
  classical
  let M := 2^(256*t^2)
  let L := 64*t^2
  obtain ⟨S, level, a, ⟨s, hsS, hs1⟩, hcard, ⟨B, hB, hcover⟩, hsrc, hw, hland⟩ := hb
  obtain ⟨v, C, hv, hC⟩ := he S a hcard (fun y hy => (hsrc y hy).1) hw
  have hL : 0 < L := Nat.lt_of_le_of_lt (Nat.zero_le _) (hsrc s hsS).2.2
  let T := S.filter (Safe t v)
  have hT : T ⊆ S := filter_subset _ _
  have initial : ∃ z ∈ T, level z = 0 := by
    have hn : (C s).Nonempty := card_pos.mp ((positive_count ht).trans_le (hC s hsS).1)
    obtain ⟨p, hp⟩ := hn
    obtain ⟨hi, hpr, hr, hsafe⟩ := (hC s hsS).2.2 p hp
    have h := hland s hsS p hi hpr hr
    rw [ite_eq_right (by omega : level s ≠ 0)] at h
    obtain ⟨z, hz, hzS, heq⟩ := zero_exit hL h
    exact ⟨z, mem_filter.mpr ⟨hzS, hsafe z hz⟩, heq⟩
  obtain ⟨z, hz, hz0⟩ := initial
  have params (y : ℕ) (hy : y ∈ S) (p : ℕ) (hp : p ∈ C y) :
      p.Prime ∧ M/2 ≤ p ∧ p+20 ≤ y := by
    obtain ⟨hi, hpr, _, _⟩ := (hC y hy).2.2 p hp
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hi
    obtain ⟨hgood, hm⟩ := hw y hy
    exact ⟨hpr, hgood.2.1.trans hl.le, (Nat.add_le_add_right hu 20).trans hm⟩
  have hTc := (card_le_card hT).trans hcard
  obtain ⟨A, f, hAT, hzA, hinj, hchosen, hdistinct⟩ :=
    hs T z C hz hTc (fun y hy => (hsrc y (hT hy)).2.1)
      ⟨B, hB, fun y hy => hcover y (hT hy)⟩
      (fun y hy => ⟨(hC y (hT hy)).1, (hC y (hT hy)).2.1⟩)
      (fun y hy => params y (hT hy))
  have hAS : A ⊆ S := hAT.trans hT
  have hlabels (y : ℕ) (ha : y ∈ A) :=
    (hC y (hAS ha)).2.2 (f y) (hchosen y ha).1
  have hforce (y : ℕ) (ha : y ∈ A) :=
    params y (hAS ha) (f y) (hchosen y ha).1
  have htags (y : ℕ) (ha : y ∈ A) :=
    hland y (hAS ha) (f y) (hlabels y ha).1 (hlabels y ha).2.1 (hlabels y ha).2.2.1
  have hclosed (y : ℕ) (ha : y ∈ A) : Out y (f y) ∩ S ⊆ A := by
    intro x hx
    obtain ⟨ho, hxS⟩ := mem_inter.mp hx
    have hsafe := (hlabels y ha).2.2.2 x ho
    exact (hchosen y ha).2 (mem_inter.mpr ⟨ho, mem_filter.mpr ⟨hxS, hsafe⟩⟩)
  have hybound (y : ℕ) (ha : y ∈ A) : y ≤ M^2 := (hsrc y (hAS ha)).2.1
  have hpbound (y : ℕ) (ha : y ∈ A) : f y ≤ M^2 :=
    (Nat.le_add_right _ 20).trans ((hforce y ha).2.2.trans (hybound y ha))
  have hsources : (range L).biUnion (layers A level L M) = A :=
    union_layers fun y hy => (hsrc y (hAS hy)).2.2
  refine ⟨layers A level L M, f, v, ?_⟩
  dsimp only
  rw [hsources]
  refine ⟨⟨z, (mem_layers hL).mpr ⟨hzA, hz0⟩⟩, (card_le_card hAT).trans hTc,
    fun y ha => ⟨hybound y ha, (hsrc y (hAS ha)).1⟩,
    fun y ha => ⟨(hforce y ha).1, (hforce y ha).2.1, hpbound y ha⟩,
    hinj, hdistinct, ?_, fun y ha => (hlabels y ha).2.2.1,
    fun y ha => (hforce y ha).2.2, ?_, ?_⟩
  · intro q hq hu
    exact ⟨fun y ha => (mem_filter.mp (hAT ha)).2.2 q hq hu, hv q⟩
  · intro y hy
    obtain ⟨ha, hl⟩ := (mem_layers hL).mp hy
    have h := htags y ha
    rw [ite_eq_left hl] at h
    exact ⟨close (hybound y ha) (hpbound y ha) (hclosed y ha) subset_union_left h.1,
      close (hybound y ha) (hpbound y ha) (hclosed y ha) subset_union_right h.2⟩
  · intro i hi hiL y hy
    obtain ⟨ha, hl⟩ := (mem_layers hiL).mp hy
    have h := htags y ha
    rw [ite_eq_right (by omega : level y ≠ 0), hl] at h
    rcases h with ⟨hr, hl⟩ | ⟨hl, hr⟩
    · exact Or.inl ⟨close (hybound y ha) (hpbound y ha) (hclosed y ha) subset_union_left hr,
        close (hybound y ha) (hpbound y ha) (hclosed y ha) subset_union_right hl⟩
    · exact Or.inr ⟨close (hybound y ha) (hpbound y ha) (hclosed y ha) subset_union_right hl,
        close (hybound y ha) (hpbound y ha) (hclosed y ha) subset_union_left hr⟩

end Ladder

theorem ladder : ∀ᶠ t : ℕ in atTop, Bands t → Eligible t → Selectable t → Ladder t :=
  (eventually_ge_atTop 40).mono fun _ ht => Ladder.build ht

end Drift
