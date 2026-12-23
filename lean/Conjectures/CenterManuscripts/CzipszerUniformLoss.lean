import Mathlib

namespace CzipszerUniformCertificate

open Finset

private def T : Finset ℕ :=
  [5,10,12,19,20,21,22,23,24,25,26,27,28,31,32,34,40,41,42,43,44,45].toFinset

private def bad (S : Finset ℕ) (k : ℕ) := S.filter fun x => x + k ∉ S

private theorem seed_size : T.card = 22 := by decide +kernel

private theorem seed_loss : ∀ j : Fin 23, (bad T j.val).card ≤ 14 := by decide +kernel

/-- Taking off the least point cannot turn a previously good surviving point bad for
a positive shift. One choice of the trimmed set therefore works for every shift. -/
private theorem trim (n : ℕ) : ∀ S : Finset ℕ, n ≤ S.card →
    ∃ A : Finset ℕ, A.card = n ∧ ∀ k, 0 < k → (bad A k).card ≤ (bad S k).card := by
  apply Finset.strongInduction
  intro S ih hn
  by_cases hEq : S.card = n
  · exact ⟨S, hEq, fun _ _ => le_rfl⟩
  have hpos : S.Nonempty := Finset.card_pos.mp (by omega)
  let u := S.min' hpos
  have hu : u ∈ S := S.min'_mem hpos
  have hcut : (S.erase u).card = S.card - 1 := Finset.card_erase_of_mem hu
  obtain ⟨A, hA, hAk⟩ := ih (S.erase u) (Finset.erase_ssubset hu) (by omega)
  refine ⟨A, hA, fun k hk => (hAk k hk).trans (Finset.card_le_card ?_)⟩
  intro x h
  obtain ⟨hx, hbad⟩ := Finset.mem_filter.mp h
  have hxs : x ∈ S := Finset.mem_of_mem_erase hx
  have hux : u ≤ x := S.min'_le x hxs
  exact Finset.mem_filter.mpr ⟨hxs, fun hy => hbad (Finset.mem_erase.mpr ⟨by omega, hy⟩)⟩

private def block (m : ℕ) : Finset ℕ :=
  ((Finset.range m) ×ˢ T).image fun p => m*p.2+p.1

private theorem block_size (m : ℕ) (hm : 0 < m) : (block m).card = 22*m := by
  unfold block
  rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, seed_size, Nat.mul_comm]
  rintro ⟨r,a⟩ h₁ ⟨s,b⟩ h₂ eqn
  have hr : r < m := Finset.mem_range.mp (Finset.mem_product.mp h₁).1
  have hs : s < m := Finset.mem_range.mp (Finset.mem_product.mp h₂).1
  change m*a+r = m*b+s at eqn
  have e₁ := congrArg (fun x => x % m) eqn
  have e₂ := congrArg (fun x => x / m) eqn
  apply Prod.ext
  · simpa only [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hs] using e₁
  · simpa only [Nat.mul_add_div hm, Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hs, Nat.add_zero] using e₂

/-- Fibres are indexed by residues r. Translating by k changes the block index by
floor ((r+k)/m), which lies in [0,22], including at the endpoint k=22m. -/
private theorem block_loss (m k : ℕ) (hm : 0 < m) (hk : k ≤ 22*m) :
    (bad (block m) k).card ≤ 14*m := by
  let layer (r : ℕ) := (bad T ((r+k)/m)).image (fun a => m*a+r)
  have hs : bad (block m) k ⊆ (Finset.range m).biUnion layer := by
    intro x hx
    obtain ⟨hmem, hn⟩ := Finset.mem_filter.mp hx
    obtain ⟨⟨r,a⟩, hp, rfl⟩ := Finset.mem_image.mp hmem
    obtain ⟨hr, ha⟩ := Finset.mem_product.mp hp
    apply Finset.mem_biUnion.mpr
    refine ⟨r, hr, Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, ?_⟩, rfl⟩⟩
    intro ht
    apply hn
    apply Finset.mem_image.mpr
    refine ⟨((r+k) % m, a+(r+k)/m), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hm), ht⟩, ?_⟩
    change m*(a+(r+k)/m)+(r+k) % m = m*a+r+k
    rw [Nat.mul_add, Nat.add_assoc, Nat.div_add_mod, Nat.add_assoc]
  calc
    (bad (block m) k).card ≤ ((Finset.range m).biUnion layer).card := Finset.card_le_card hs
    _ ≤ ∑ r ∈ Finset.range m, (layer r).card := Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ Finset.range m, 14 := by
      apply Finset.sum_le_sum
      intro r hr
      have hr' := Finset.mem_range.mp hr
      have hd : (r+k)/m < 23 := (Nat.div_lt_iff_lt_mul hm).mpr (by omega)
      exact Finset.card_image_le.trans (seed_loss ⟨_,hd⟩)
    _ = 14*m := by simp [Nat.mul_comm]

end CzipszerUniformCertificate

open CzipszerUniformCertificate

theorem Conjectures.CenterManuscripts.CzipszerUniformLoss : (by
  classical
  exact ∀ n : ℕ, 0 < n → ∃ A : Finset ℤ, A.card=n ∧ ∀ k : ℕ, 1 ≤ k → k ≤ n → n ≤ (A.filter (fun x => x+(k:ℤ) ∈ A)).card + 14*((n+21)/22)) := by
  intro n hn
  let m := (n+21)/22
  have hm : 0 < m := by dsimp [m]; omega
  have hcap : n ≤ 22*m := by dsimp [m]; omega
  obtain ⟨A, hA, hbad⟩ := trim n (block m) ((block_size m hm).ge.trans' hcap)
  let e : ℕ ↪ ℤ := Nat.castEmbedding
  refine ⟨A.map e, by simpa using hA, ?_⟩
  intro k hk hkn
  have hloss := (hbad k hk).trans (block_loss m k hm (hkn.trans hcap))
  change (A.filter fun x => x+k ∉ A).card ≤ 14*m at hloss
  have hp := Finset.card_filter_add_card_filter_not (s := A) (fun x => x+k ∈ A)
  have hnat : n ≤ (A.filter fun x => x+k ∈ A).card + 14*m := by omega
  apply hnat.trans
  apply Nat.add_le_add_right
  apply Finset.card_le_card_of_injOn e _ e.injective.injOn
  intro x hx
  obtain ⟨hx, hxk⟩ := Finset.mem_filter.mp hx
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_map_of_mem _ hx, ?_⟩
  change (x : ℤ) + (k : ℤ) ∈ A.map e
  rw [← Nat.cast_add]
  exact Finset.mem_map_of_mem e hxk
