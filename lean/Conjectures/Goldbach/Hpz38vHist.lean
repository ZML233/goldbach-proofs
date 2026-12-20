import Mathlib


theorem Conjectures.Goldbach.Hpz38vHist : (by
  classical
  exact
    ∀ (P Q : Finset ℕ) (t m : ℕ), 0 < m →
      ((P ×ˢ Q).filter (fun z => (z.1 + z.2) % m = t % m)).card =
      ∑ r ∈ Finset.range m, (P.filter (fun x => x % m = r)).card *
        (Q.filter (fun y => y % m = (t % m + m - r) % m)).card) := by
  classical
  intro P Q t m hm
  let R (a : ℕ) := Nat.mod a m
  let c (r : ℕ) := R t + m - r
  have hmod (a b : ℕ) : R (a+b) = R t ↔ R b = R (c (R a)) := by
    have ha : R a < m := Nat.mod_lt a hm
    have hsum : R a + c (R a) = R t + m := by
      dsimp [c]
      omega
    have hc : R a + c (R a) ≡ t [MOD m] := by
      change (R a + c (R a)) % m = t % m
      rw [hsum, Nat.add_mod_right]
      exact Nat.mod_mod _ _
    have haa : R a ≡ a [MOD m] := Nat.mod_modEq a m
    constructor
    · intro h
      have h' : a+b ≡ t [MOD m] := h
      exact Nat.ModEq.add_left_cancel' (R a) ((haa.add_right b).trans (h'.trans hc.symm))
    · intro h
      have h' : b ≡ c (R a) [MOD m] := h
      exact (haa.add_right b).symm.trans ((h'.add_left (R a)).trans hc)
  let L (r : ℕ) := P.filter (fun a => R a = r)
  let U (r : ℕ) := Q.filter (fun b => R b = R (c r))
  let F (r : ℕ) := L r ×ˢ U r
  let W := (P ×ˢ Q).filter (fun z => R (z.1 + z.2) = R t)
  have heq : W = (Finset.range m).biUnion F := by
    ext z
    constructor
    · intro hz
      obtain ⟨hPQ,hz'⟩ := Finset.mem_filter.mp hz
      obtain ⟨hp,hq⟩ := Finset.mem_product.mp hPQ
      exact Finset.mem_biUnion.mpr ⟨R z.1, Finset.mem_range.mpr (Nat.mod_lt _ hm),
        Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨hp,rfl⟩,
            Finset.mem_filter.mpr ⟨hq,(hmod z.1 z.2).mp hz'⟩⟩⟩
    · intro hz
      obtain ⟨r,_,hF⟩ := Finset.mem_biUnion.mp hz
      obtain ⟨hp,hq⟩ := Finset.mem_product.mp hF
      obtain ⟨hpP,hpr⟩ := Finset.mem_filter.mp hp
      obtain ⟨hqQ,hqr⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hpP,hqQ⟩,(hmod z.1 z.2).mpr (hpr.symm ▸ hqr)⟩
  have hd : (Finset.range m : Set ℕ).PairwiseDisjoint F := by
    intro r _ s _ hn
    apply Finset.disjoint_left.mpr
    intro z hr hs
    have hr' := (Finset.mem_filter.mp (Finset.mem_product.mp hr).1).2
    have hs' := (Finset.mem_filter.mp (Finset.mem_product.mp hs).1).2
    exact hn (hr'.symm.trans hs')
  change W.card = ∑ r ∈ Finset.range m, (L r).card * (U r).card
  rw [heq, Finset.card_biUnion hd]
  exact Finset.sum_congr rfl fun r _ => Finset.card_product _ _

