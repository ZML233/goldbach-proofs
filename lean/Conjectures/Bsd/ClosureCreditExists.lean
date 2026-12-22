import Mathlib

theorem Conjectures.Bsd.ClosureCreditExists : (by classical exact ∀ (R : Type*) [AddCommMonoid R] (B : R → ℝ), (∀ x : R, 0 ≤ B x) → ∃ m : R → ℝ, (∀ x : R, 0 ≤ m x) ∧ (∀ x : R, m x ≤ B x) ∧ (∀ x y : R, m x + m y ≤ m (x + y)) ∧ (∀ (x : R) (ε : ℝ), 0 < ε → ∃ (n : ℕ) (y : R), 0 < n ∧ B (n • x + y) < (n : ℝ) * (m x + ε) + m y)) := by
  intro R _ B hB
  let S : Set (Set (R × ℝ)) := {s | (∀ p ∈ s, p.2 ≤ B p.1) ∧
    (∀ p ∈ s, ∀ q ∈ s, p + q ∈ s)}
  let s₀ : Set (R × ℝ) := {p | p.2 = 0}
  have h0 : s₀ ∈ S := by
    constructor
    · rintro ⟨x,a⟩ (h : a = 0)
      exact h.le.trans (hB x)
    · rintro ⟨x,a⟩ (ha : a = 0) ⟨y,b⟩ (hb : b = 0)
      exact show a+b = 0 by rw [ha,hb,zero_add]
  have ub : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ u ∈ S, ∀ z ∈ c, z ≤ u := by
    intro c hc ht y hy
    refine ⟨⋃₀ c, ⟨?_,?_⟩, fun z hz => Set.subset_sUnion_of_mem hz⟩
    · rintro p ⟨s,hs,hp⟩
      exact (hc hs).1 _ hp
    · rintro p ⟨s,hs,hp⟩ q ⟨t,hτ,hq⟩
      obtain ⟨u,hu,hsu,htu⟩ := ht.directedOn _ hs _ hτ
      exact ⟨u,hu,(hc hu).2 _ (hsu hp) _ (htu hq)⟩
  obtain ⟨s,hz,hs⟩ := zorn_le_nonempty₀ S ub s₀ h0
  let T (x : R) := {t : ℝ | (x,t) ∈ s}
  let m (x : R) := sSup (T x)
  have z (x) : (0 : ℝ) ∈ T x := hz (show (x,(0 : ℝ)) ∈ s₀ from rfl)
  have bd (x) : BddAbove (T x) := ⟨B x, fun a ha => hs.1.1 (x,a) ha⟩
  have le (x a) (h : (x,a) ∈ s) : a ≤ m x := le_csSup (bd x) h
  refine ⟨m, fun x => le x 0 (z x), fun x => csSup_le ⟨0,z x⟩
    (fun a ha => hs.1.1 (x,a) ha), ?_, ?_⟩
  · intro x y
    apply add_le_of_forall_lt
    intro a ha b hb
    obtain ⟨c,hc,hac⟩ := exists_lt_of_lt_csSup (show (T x).Nonempty from ⟨0,z x⟩) ha
    obtain ⟨d,hd,hbd⟩ := exists_lt_of_lt_csSup (show (T y).Nonempty from ⟨0,z y⟩) hb
    exact (add_le_add hac.le hbd.le).trans (le _ (c+d) (hs.1.2 (x,c) hc (y,d) hd))
  · intro x ε hε
    by_contra! H
    let p : R × ℝ := (x,m x + ε)
    let u := {w : R × ℝ | ∃ n : ℕ, ∃ q ∈ s, n • p + q = w}
    have hsu : s ≤ u := fun q hq => ⟨0, q, hq, by simp⟩
    have hu : u ∈ S := by
      constructor
      · rintro _ ⟨n, ⟨y,t⟩,ht,rfl⟩
        by_cases hn : n = 0
        · subst n
          rw [zero_smul,zero_add]
          exact hs.1.1 _ ht
        · change n • (m x + ε) + t ≤ B (n • x + y)
          rw [nsmul_eq_mul]
          exact (add_le_add_right (le _ _ ht) _).trans (H n y (Nat.pos_of_ne_zero hn))
      · rintro _ ⟨n,q,hq,rfl⟩ _ ⟨l,r,hr,rfl⟩
        exact ⟨n+l,q+r,hs.1.2 q hq r hr,by rw [add_smul, add_add_add_comm]⟩
    have hp : p ∈ s := hs.2 hu hsu (show p ∈ u from ⟨1,0,z 0,by simp⟩)
    exact (not_le.mpr (lt_add_of_pos_right _ hε)) (le x _ hp)
