import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M011
import Conjectures.Erdos.MerelAllDimensions.M024
import Conjectures.Erdos.MerelAllDimensions.M061

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Circuit.Logic
section
open Finset
open Fintype (card)
namespace Circuit
theorem exists_mem_iff_elim {α : Type} {o : Option α} {p} : (∃ a ∈ o, p a) ↔ o.elim False p := by
  cases o <;> simp
theorem exists_entry_iff {α J : Type} {x : J → Option α} {p : α → Prop} :
    (∃ a, (∃ j, x j = some a) ∧ p a) ↔ ∃ j, ∃ a ∈ x j, p a := by aesop
section
variable {α β δ : Type} [HasCode β] (f : α → δ) (g : β → δ)
theorem optionMap_eq_elim (o : Option α) : o.map f = o.elim none (some ∘ f) := by cases o <;> rfl
theorem sumElim_eq_elim : Sum.elim f g =
    fun e => e.getLeft?.elim (g (e.getRight?.getD (Classical.arbitrary β))) f :=
  funext (Sum.rec (fun _ => rfl) fun _ => rfl)
end
variable {α β γ J : Type} [HasCode α] [HasCode β] [HasCode γ] [Fintype J] {ℓ s : ℕ}
  {σ : GrowthScale}
namespace HasCircuitOfLevel
theorem not : HasCircuitOfLevel ℓ σ s Not := table _
theorem and : HasCircuitOfLevel ℓ σ s fun z : Prop × Prop => z.1 ∧ z.2 := table _
theorem any (few : card J ≤ σ s) :
    HasCircuitOfLevel ℓ σ (s + 10) fun r : J → Prop => ∃ j, r j := by
  have loop : HasCircuitOfLevel ℓ σ (s + 10) fun r : J → Prop =>
      univ.toList.foldr (r · ∨ ·) False :=
    foldr (fun j => by ((try simp +zetaDelta only [← not_and_not_right, or_iff_not_and_not, ← not_exists_not.{1}, ne_eq, not_not, ← List.head?_eq_none_iff, List.head?_eq_getElem?, exists_mem_iff_elim, optionMap_eq_elim, sumElim_eq_elim, Sum.map, Prod.map_def, Function.comp_def, id_eq, Multiset.count_eq_card_filter_eq, singleton_eq_items, map_univ_eq_items, ShortList.coe_eq_items, sum_items, map_items, filter_items, items_add_items, nsmul_items, optionElim_items, bind_items, mem_items, exists_entry_iff]); (exact HasCircuitOfLevel.comp HasCircuitOfLevel.not (HasCircuitOfLevel.comp HasCircuitOfLevel.and (HasCircuitOfLevel.prodMk (HasCircuitOfLevel.comp HasCircuitOfLevel.not (HasCircuitOfLevel.comp (HasCircuitOfLevel.apply j) (HasCircuitOfLevel.fst HasCircuitOfLevel.id))) (HasCircuitOfLevel.comp HasCircuitOfLevel.not (HasCircuitOfLevel.snd HasCircuitOfLevel.id))))))) _ _ (by rw [length_toList]; (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega))))
  have value (r : J → Prop) (l : List J) : l.foldr (r · ∨ ·) False ↔ ∃ j ∈ l, r j := by
    induction l <;> simp [*]
  simpa [value] using loop
theorem bit {f : γ → α} (hf : HasCircuitOfLevel ℓ σ s f) (i) :
    HasCircuitOfLevel ℓ σ s fun x => code (f x) i := hf.copy fun _ => i
theorem eq (short : size α ≤ σ s) :
    HasCircuitOfLevel ℓ σ (s + 15) fun z : α × α => z.1 = z.2 := by
  have same : HasCircuitOfLevel ℓ σ s fun z : Bool × Bool => z.1 = z.2 := table _
  simp only [← code_injective.eq_iff (α := α), funext_iff]
  (have f4h0 := (same).mono; (try simp +zetaDelta only [← not_and_not_right, or_iff_not_and_not, ← not_exists_not.{1}, ne_eq, not_not, ← List.head?_eq_none_iff, List.head?_eq_getElem?, exists_mem_iff_elim, optionMap_eq_elim, sumElim_eq_elim, Sum.map, Prod.map_def, Function.comp_def, id_eq, Multiset.count_eq_card_filter_eq, singleton_eq_items, map_univ_eq_items, ShortList.coe_eq_items, sum_items, map_items, filter_items, items_add_items, nsmul_items, optionElim_items, bind_items, mem_items, exists_entry_iff]); (refine (HasCircuitOfLevel.comp HasCircuitOfLevel.not (HasCircuitOfLevel.comp (HasCircuitOfLevel.any ?_) (HasCircuitOfLevel.pi (fun j => HasCircuitOfLevel.comp HasCircuitOfLevel.not (HasCircuitOfLevel.comp (f4h0 ?_) (HasCircuitOfLevel.prodMk (HasCircuitOfLevel.bit (HasCircuitOfLevel.fst HasCircuitOfLevel.id) j) (HasCircuitOfLevel.bit (HasCircuitOfLevel.snd HasCircuitOfLevel.id) j)))) ?_))); all_goals (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega)))))
theorem ite {p : γ → Prop} {_ : DecidablePred p} {f g : γ → α}
    (hp : HasCircuitOfLevel ℓ σ s p) (hf : HasCircuitOfLevel ℓ σ s f)
    (hg : HasCircuitOfLevel ℓ σ s g) (short : size α ≤ σ s) :
    HasCircuitOfLevel ℓ σ (s + 4) fun x => if p x then f x else g x := by
  classical
  refine of_bits (fun i => ?_) (by (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega))))
  have reads := (hp.mono s.le_succ).prodMk ((hf.bit i).prodMk (hg.bit i))
  exact ((table fun (a, b, c) => if a then b else c).comp reads).congr fun x => by
    split_ifs with h <;> simp [h]
theorem some : HasCircuitOfLevel ℓ σ (s + 1) (some : α → Option α) :=
  (const true).prodMk id
theorem isSome : HasCircuitOfLevel ℓ σ s (Option.isSome : Option α → Bool) :=
  id.copy Sum.inl
theorem getD :
    HasCircuitOfLevel ℓ σ s fun o : Option α => o.getD (Classical.arbitrary α) := id.copy Sum.inr
theorem optionElim {o : γ → Option α} {d : γ → β} {f : γ → α → β}
    (ho : HasCircuitOfLevel ℓ σ s o) (hd : HasCircuitOfLevel ℓ σ s d)
    (hf : HasCircuitOfLevel ℓ σ s fun z : γ × α => f z.1 z.2) (short : size β ≤ σ s) :
    HasCircuitOfLevel ℓ σ (s + 20) fun x => (o x).elim (d x) (f x) := by
  have cases : HasCircuitOfLevel ℓ σ (s + 20) fun x =>
      if (o x).isSome then f x ((o x).getD (Classical.arbitrary α)) else d x := by
    (have f4h0 := (ho).mono; have f4h1 := (hd).mono; have f4h2 := (hf).mono; (try simp +zetaDelta only [← not_and_not_right, or_iff_not_and_not, ← not_exists_not.{1}, ne_eq, not_not, ← List.head?_eq_none_iff, List.head?_eq_getElem?, exists_mem_iff_elim, optionMap_eq_elim, sumElim_eq_elim, Sum.map, Prod.map_def, Function.comp_def, id_eq, Multiset.count_eq_card_filter_eq, singleton_eq_items, map_univ_eq_items, ShortList.coe_eq_items, sum_items, map_items, filter_items, items_add_items, nsmul_items, optionElim_items, bind_items, mem_items, exists_entry_iff]); (refine (HasCircuitOfLevel.ite (HasCircuitOfLevel.comp (HasCircuitOfLevel.eq ?_) (HasCircuitOfLevel.prodMk (HasCircuitOfLevel.comp HasCircuitOfLevel.isSome (f4h0 ?_)) (HasCircuitOfLevel.const Bool.true))) (HasCircuitOfLevel.comp (f4h2 ?_) (HasCircuitOfLevel.prodMk HasCircuitOfLevel.id (HasCircuitOfLevel.comp HasCircuitOfLevel.getD (f4h0 ?_)))) (f4h1 ?_) ?_); all_goals (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega)))))
  exact cases.congr fun x => by cases o x <;> rfl
theorem inl : HasCircuitOfLevel ℓ σ (s + 2) (Sum.inl : α → α ⊕ β) :=
  some.prodMk (const none)
theorem inr : HasCircuitOfLevel ℓ σ (s + 2) (Sum.inr : β → α ⊕ β) :=
  (const none).prodMk some
theorem getLeft? : HasCircuitOfLevel ℓ σ s (Sum.getLeft? : α ⊕ β → _) := id.copy Sum.inl
theorem getRight? : HasCircuitOfLevel ℓ σ s (Sum.getRight? : α ⊕ β → _) :=
  id.copy Sum.inr
theorem getElem? {Q i : ℕ} {l : γ → ShortList α Q} (hl : HasCircuitOfLevel ℓ σ s l)
    (low : i < Q) : HasCircuitOfLevel ℓ σ s fun x => (l x).1[i]? := hl.copy (⟨i, low⟩, ·)
variable {l : γ → ShortList α}
theorem shortList_map {f : γ → α → β} (hl : HasCircuitOfLevel ℓ σ s l)
    (hf : HasCircuitOfLevel ℓ σ s fun z : γ × α => f z.1 z.2)
    (short : size β ≤ σ s) : HasCircuitOfLevel ℓ σ (s + 25) fun x => (l x).map (f x) := by
  change HasCircuitOfLevel ℓ σ _ fun x (i : Fin 4) => ((l x).1.map (f x))[i.1]?
  simp only [List.getElem?_map]
  (have f4h0 := (hl).mono; have f4h1 := (hf).mono; (try simp +zetaDelta only [← not_and_not_right, or_iff_not_and_not, ← not_exists_not.{1}, ne_eq, not_not, ← List.head?_eq_none_iff, List.head?_eq_getElem?, exists_mem_iff_elim, optionMap_eq_elim, sumElim_eq_elim, Sum.map, Prod.map_def, Function.comp_def, id_eq, Multiset.count_eq_card_filter_eq, singleton_eq_items, map_univ_eq_items, ShortList.coe_eq_items, sum_items, map_items, filter_items, items_add_items, nsmul_items, optionElim_items, bind_items, mem_items, exists_entry_iff]); (refine (HasCircuitOfLevel.pi (fun j => HasCircuitOfLevel.optionElim (HasCircuitOfLevel.getElem? (f4h0 ?_) ?_) (HasCircuitOfLevel.const Option.none) (HasCircuitOfLevel.comp HasCircuitOfLevel.some (f4h1 ?_)) ?_) ?_); all_goals (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega)))))
end HasCircuitOfLevel
end Circuit
end

-- Lib.Circuit.Arithmetic
section
namespace Circuit
variable {γ : Type} [HasCode γ] {ℓ s t : ℕ} {σ : GrowthScale} {a : γ → Fin (2 ^ t)}
namespace HasCircuitOfLevel
theorem testBit (ha : HasCircuitOfLevel ℓ σ s a) (i : ℕ) :
    HasCircuitOfLevel ℓ σ s fun x => (a x).1.testBit i := by
  obtain low | high := lt_or_ge i t
  · exact ha.bit ⟨i, low⟩
  · exact (const false).congr fun x => Nat.testBit_lt_two_pow ((a x).2.trans_le (by gcongr))
theorem of_testBit (h : ∀ i < t, HasCircuitOfLevel ℓ σ s fun x => (a x).1.testBit i)
    (short : t ≤ σ s) : HasCircuitOfLevel ℓ σ (s + 1) a :=
  of_bits (fun p => h p.1 p.2) (by simpa)
theorem carry {i} (le : i ≤ σ s) : HasCircuitOfLevel ℓ σ (s + 4)
    fun ((a, b) : Fin (2 ^ t) × Fin (2 ^ t)) => BitVec.carry i (.ofFin a) (.ofFin b) false := by
  let next (a b : Fin (2 ^ t)) (j) := Bool.atLeastTwo (a.1.testBit j) (b.1.testBit j)
  have value (i a b) : BitVec.carry i (.ofFin a) (.ofFin b) false =
      (List.range i).reverse.foldr (next a b) false := by
    induction i <;> simp_all [next, List.range_succ, BitVec.carry_succ]
  have step (j) : HasCircuitOfLevel ℓ σ (s + 3) fun ((a, b), c) => next a b j c :=
    (table fun ((u, v), c) => Bool.atLeastTwo u v c).comp
      (((id.fst.fst.testBit j).prodMk (id.fst.snd.testBit j)).prodMk id.snd)
  simp only [value]
  exact foldr step _ _ (by rw [List.length_reverse, List.length_range]; (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega))))
theorem add (short : t ≤ σ s) :
    HasCircuitOfLevel ℓ σ (s + 9) fun z : Fin (2 ^ t) × Fin (2 ^ t) => z.1 + z.2 := by
  refine of_testBit (fun i low => ?_) (by (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega))))
  have parity : HasCircuitOfLevel ℓ σ s fun (u, v) => u ^^ v := table _
  have digit (a b : Fin (2 ^ t)) : (a + b).1.testBit i =
      (a.1.testBit i ^^ (b.1.testBit i ^^ BitVec.carry i (.ofFin a) (.ofFin b) false)) :=
    BitVec.getLsbD_add low (.ofFin a) (.ofFin b)
  simp only [digit]
  (have f4h0 := (parity).mono; have f4h1 := (carry (ℓ := ℓ) (t := t) (low.le.trans short)).mono; (try simp +zetaDelta only [← not_and_not_right, or_iff_not_and_not, ← not_exists_not.{1}, ne_eq, not_not, ← List.head?_eq_none_iff, List.head?_eq_getElem?, exists_mem_iff_elim, optionMap_eq_elim, sumElim_eq_elim, Sum.map, Prod.map_def, Function.comp_def, id_eq, Multiset.count_eq_card_filter_eq, singleton_eq_items, map_univ_eq_items, ShortList.coe_eq_items, sum_items, map_items, filter_items, items_add_items, nsmul_items, optionElim_items, bind_items, mem_items, exists_entry_iff]); (exact HasCircuitOfLevel.comp (g := fun x : Fin (2^t) × Fin (2^t) => (x.1.val.testBit i, x.2.val.testBit i ^^ BitVec.carry i (.ofFin x.1) (.ofFin x.2) false)) (f4h0 (by omega)) (HasCircuitOfLevel.prodMk (HasCircuitOfLevel.testBit (HasCircuitOfLevel.fst HasCircuitOfLevel.id) i) (HasCircuitOfLevel.comp (g := fun x : Fin (2^t) × Fin (2^t) => (x.2.val.testBit i, BitVec.carry i (.ofFin x.1) (.ofFin x.2) false)) (f4h0 (by omega)) (HasCircuitOfLevel.prodMk (HasCircuitOfLevel.testBit (HasCircuitOfLevel.snd HasCircuitOfLevel.id) i) (f4h1 (by omega)))))))
theorem lt (short : t ≤ σ s) :
    HasCircuitOfLevel ℓ σ (s + 6) fun z : Fin (2 ^ t) × Fin (2 ^ t) => z.1 < z.2 := by
  have complement : HasCircuitOfLevel ℓ σ (s + 2) (Fin.rev : Fin (2 ^ t) → _) :=
    of_testBit (fun i low => ((table (!·)).comp (id.testBit i)).congr fun a => by
      simp [Nat.testBit_two_pow_sub_succ, low]) (by (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega))))
  have lt_iff (a b : Fin (2 ^ t)) : a < b ↔ BitVec.carry t (.ofFin a.rev) (.ofFin b) false := by
    simp [BitVec.carry_width]
    omega
  simpa only [lt_iff] using
    (table (· = true)).comp ((carry short).comp ((complement.comp id.fst).prodMk id.snd))
theorem add_pi {J : Type} [Fintype J] (short : t ≤ σ s) (few : Fintype.card J ≤ σ s) :
    HasCircuitOfLevel ℓ σ (s + 12) fun z : (J → Fin (2 ^ t)) × (J → Fin (2 ^ t)) => z.1 + z.2 := by
  simp only [Pi.add_def]
  ((try simp +zetaDelta only [← not_and_not_right, or_iff_not_and_not, ← not_exists_not.{1}, ne_eq, not_not, ← List.head?_eq_none_iff, List.head?_eq_getElem?, exists_mem_iff_elim, optionMap_eq_elim, sumElim_eq_elim, Sum.map, Prod.map_def, Function.comp_def, id_eq, Multiset.count_eq_card_filter_eq, singleton_eq_items, map_univ_eq_items, ShortList.coe_eq_items, sum_items, map_items, filter_items, items_add_items, nsmul_items, optionElim_items, bind_items, mem_items, exists_entry_iff]); (refine (HasCircuitOfLevel.pi (fun j => HasCircuitOfLevel.comp (HasCircuitOfLevel.add ?_) (HasCircuitOfLevel.prodMk (HasCircuitOfLevel.comp (HasCircuitOfLevel.apply j) (HasCircuitOfLevel.fst HasCircuitOfLevel.id)) (HasCircuitOfLevel.comp (HasCircuitOfLevel.apply j) (HasCircuitOfLevel.snd HasCircuitOfLevel.id)))) ?_); all_goals (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega)))))
theorem codeOrder_lt (short : size γ ≤ σ s) :
    HasCircuitOfLevel ℓ σ (s + 7) fun z : γ × γ => (codeOrder γ).lt z.1 z.2 := by
  have number {r} : HasCircuitOfLevel ℓ σ r fun x : γ =>
      Fin.ofBits (Circuit.paddedCode (size γ) x) := paddedCode.copy (·, ()) (by simp [code])
  exact (lt short).comp ((number.comp id.fst).prodMk (number.comp id.snd))
end HasCircuitOfLevel
end Circuit
end

-- Lib.Circuit.FirstOrder
section
open Finset
open Fintype (card)
namespace Circuit
variable {α β γ J K : Type} [HasCode α] [HasCode β] [HasCode γ] [Fintype J] [Fintype K]
  {ℓ : ℕ} {σ : GrowthScale} {s Q : ℕ}
variable (ℓ σ s Q) in
def IsListed (m : γ → Multiset α) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (g : γ → J → Option α),
    card J ≤ Q ∧ HasCircuitOfLevel ℓ σ s g ∧ m = fun x => items (g x)
theorem IsListed.card_le {m : γ → Multiset α} (listed : IsListed ℓ σ s Q m) (x) :
    (m x).card ≤ Q := by
  obtain ⟨_, _, g, places, -, rfl⟩ := listed
  exact (card_items_le (g x)).trans places
namespace HasCircuitOfLevel
omit [Fintype J] [Fintype K] in
theorem sumElim {f : γ → J → α} {g : γ → K → α}
    (hf : ∀ j, HasCircuitOfLevel ℓ σ s (f · j)) (hg : ∀ k, HasCircuitOfLevel ℓ σ s (g · k))
    (p : J ⊕ K) : HasCircuitOfLevel ℓ σ s fun x => Sum.elim (f x) (g x) p :=
  p.rec hf hg
variable {g : γ → J → Option α}
theorem isListed (easy : HasCircuitOfLevel ℓ σ s g) (places : card J ≤ Q) :
    IsListed ℓ σ s Q fun x => items (g x) := ⟨J, _, g, places, easy, rfl⟩
theorem finsetSum [AddCommMonoid α] (few : card J ≤ σ s)
    (add : HasCircuitOfLevel ℓ σ s fun z : α × α => z.1 + z.2) :
    HasCircuitOfLevel ℓ σ (s + 10) fun r : J → α => ∑ j, r j := by
  have loop : HasCircuitOfLevel ℓ σ (s + 10) fun r : J → α => univ.toList.foldr (r · + ·) 0 :=
    foldr (fun j => by (have f4h0 := (add).mono; (try simp +zetaDelta only [← not_and_not_right, or_iff_not_and_not, ← not_exists_not.{1}, ne_eq, not_not, ← List.head?_eq_none_iff, List.head?_eq_getElem?, exists_mem_iff_elim, optionMap_eq_elim, sumElim_eq_elim, Sum.map, Prod.map_def, Function.comp_def, id_eq, Multiset.count_eq_card_filter_eq, singleton_eq_items, map_univ_eq_items, ShortList.coe_eq_items, sum_items, map_items, filter_items, items_add_items, nsmul_items, optionElim_items, bind_items, mem_items, exists_entry_iff]); (refine (HasCircuitOfLevel.comp (f4h0 ?_) (HasCircuitOfLevel.prodMk (HasCircuitOfLevel.comp (HasCircuitOfLevel.apply j) (HasCircuitOfLevel.fst HasCircuitOfLevel.id)) (HasCircuitOfLevel.snd HasCircuitOfLevel.id))); all_goals (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega)))))) _ _ (by rw [length_toList]; (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega))))
  exact loop.congr fun r => by rw [← sum_map_toList, List.sum_eq_foldr, List.foldr_map]
open scoped Fin.CommRing in
theorem card_le_card {g' : γ → K → Option β} (easy : HasCircuitOfLevel ℓ σ s g)
    (few : card J ≤ σ s) (easy' : HasCircuitOfLevel ℓ σ s g') (few' : card K ≤ σ s) :
    HasCircuitOfLevel ℓ σ (s + 70) fun x => (items (g x)).card ≤ (items (g' x)).card := by
  have count {δ : Type} {m : Multiset δ} (le : m.card ≤ σ s) :
      m.card = (m.map fun _ => (1 : Fin (2 ^ σ s))).sum := by
    simp [Fin.val_natCast, Nat.mod_eq_of_lt (le.trans_lt Nat.lt_two_pow_self)]
  suffices HasCircuitOfLevel ℓ σ (s + 70) fun x =>
      ¬((items (g' x)).map fun _ => (1 : Fin (2 ^ σ s))).sum <
        ((items (g x)).map fun _ => 1).sum by
    simpa only [count ((card_items_le _).trans few), count ((card_items_le _).trans few'),
      ← not_lt, ← Fin.lt_def]
  (have f4h0 := (easy).mono; have f4h1 := (easy').mono; (try simp +zetaDelta only [← not_and_not_right, or_iff_not_and_not, ← not_exists_not.{1}, ne_eq, not_not, ← List.head?_eq_none_iff, List.head?_eq_getElem?, exists_mem_iff_elim, optionMap_eq_elim, sumElim_eq_elim, Sum.map, Prod.map_def, Function.comp_def, id_eq, Multiset.count_eq_card_filter_eq, singleton_eq_items, map_univ_eq_items, ShortList.coe_eq_items, sum_items, map_items, filter_items, items_add_items, nsmul_items, optionElim_items, bind_items, mem_items, exists_entry_iff]); (refine (HasCircuitOfLevel.comp HasCircuitOfLevel.not (HasCircuitOfLevel.comp (HasCircuitOfLevel.lt ?_) (HasCircuitOfLevel.prodMk (HasCircuitOfLevel.comp (HasCircuitOfLevel.finsetSum ?_ (HasCircuitOfLevel.add ?_)) (HasCircuitOfLevel.pi (fun j => HasCircuitOfLevel.optionElim (HasCircuitOfLevel.optionElim (HasCircuitOfLevel.comp (HasCircuitOfLevel.apply j) (f4h1 ?_)) (HasCircuitOfLevel.const Option.none) (HasCircuitOfLevel.const (Option.some 1)) ?_) (HasCircuitOfLevel.const 0) (HasCircuitOfLevel.snd HasCircuitOfLevel.id) ?_) ?_)) (HasCircuitOfLevel.comp (HasCircuitOfLevel.finsetSum ?_ (HasCircuitOfLevel.add ?_)) (HasCircuitOfLevel.pi (fun j => HasCircuitOfLevel.optionElim (HasCircuitOfLevel.optionElim (HasCircuitOfLevel.comp (HasCircuitOfLevel.apply j) (f4h0 ?_)) (HasCircuitOfLevel.const Option.none) (HasCircuitOfLevel.const (Option.some 1)) ?_) (HasCircuitOfLevel.const 0) (HasCircuitOfLevel.snd HasCircuitOfLevel.id) ?_) ?_))))); all_goals (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega)))))
theorem card_le (easy : HasCircuitOfLevel ℓ σ s g) (few : card J ≤ σ s) {n : ℕ}
    (small : n ≤ σ s) :
    HasCircuitOfLevel ℓ σ (s + 70) fun x => (items (g x)).card ≤ n := by
  simpa [← map_univ_eq_items] using
    easy.card_le_card few (const fun _ : Fin n => Option.some true) (by simpa)
end HasCircuitOfLevel
theorem IsListed.pack {m : γ → Multiset α} {b : ℕ} (listed : IsListed ℓ σ s (σ s) m)
    (lines : b ≤ σ s) (short : size α ≤ σ s) :
    ∃ p : γ → Fin b → Option α, HasCircuitOfLevel ℓ σ (s + 30) p ∧
      ∀ x, (m x).card ≤ b → items (p x) = m x := by
  obtain ⟨J, _, g, few, easy, rfl⟩ := listed
  let step (x j) (y : Fin b → Option α) (i : Fin b) : Option α :=
    (g x j).elim (y i) fun a => if i.1 = 0 then some a else y ⟨i - 1, by omega⟩
  have value (x) (js : List J) :
      js.foldr (step x) (places b []) = places b (js.filterMap (g x)) := by
    induction js with
    | nil => rfl
    | cons j js ih =>
      ext1 i
      cases entry : g x j <;> simp [step, ih, entry, List.getElem?_cons]
  refine ⟨_, .foldr (f := step) (fun j => by (have f4h0 := (easy).mono; (try simp +zetaDelta only [← not_and_not_right, or_iff_not_and_not, ← not_exists_not.{1}, ne_eq, not_not, ← List.head?_eq_none_iff, List.head?_eq_getElem?, exists_mem_iff_elim, optionMap_eq_elim, sumElim_eq_elim, Sum.map, Prod.map_def, Function.comp_def, id_eq, Multiset.count_eq_card_filter_eq, singleton_eq_items, map_univ_eq_items, ShortList.coe_eq_items, sum_items, map_items, filter_items, items_add_items, nsmul_items, optionElim_items, bind_items, mem_items, exists_entry_iff]); (refine (HasCircuitOfLevel.pi (fun j_1 => HasCircuitOfLevel.optionElim (HasCircuitOfLevel.comp (HasCircuitOfLevel.comp (HasCircuitOfLevel.apply j) (f4h0 ?_)) (HasCircuitOfLevel.fst HasCircuitOfLevel.id)) (HasCircuitOfLevel.comp (HasCircuitOfLevel.apply j_1) (HasCircuitOfLevel.snd HasCircuitOfLevel.id)) (HasCircuitOfLevel.ite (HasCircuitOfLevel.const (j_1.val = 0)) (HasCircuitOfLevel.comp HasCircuitOfLevel.some (HasCircuitOfLevel.snd HasCircuitOfLevel.id)) (HasCircuitOfLevel.comp (HasCircuitOfLevel.apply (⟨j_1.val - 1, by omega⟩ : Fin b)) (HasCircuitOfLevel.snd (HasCircuitOfLevel.fst HasCircuitOfLevel.id))) ?_) ?_) ?_); all_goals (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega)))))) (places b []) univ.toList
    (by rw [length_toList]; (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega)))), fun x fits => ?_⟩
  have entries : items (g x) = univ.toList.filterMap (g x) := by
    rw [items, ← coe_toList, Multiset.filterMap_coe]
  simp only [value, entries] at fits ⊢
  exact items_places fits
end Circuit
end

-- Lib.Circuit.Local
section
abbrev sourceTypeUp0131.{u} {α : Sort u} (_ : α) : Sort u := α
open Finset
open Fintype (card)
namespace Circuit
abbrev Node (k : ℕ) := Fin (2 ^ k)
variable {α β M : Type} [HasCode α] [HasCode β] [HasCode M] {ℓ : ℕ} {σ : GrowthScale}
  {k s w P : ℕ}
variable (ℓ σ s w) in
inductive IsLocal : ℕ → ∀ {β : Type} [HasCode β], ((Node k → α) → Node k → β) → Prop
  | start {P : ℕ} {β : Type} [HasCode β] {f : _ → β} (easy : HasCircuitOfLevel ℓ σ s f) :
      IsLocal P fun x j => f (j, x j)
  | round {P n : ℕ} {W β : Type} [HasCode W] [HasCode β] {F : _ → _ → W} {step : _ → β}
      (before : IsLocal P F) (short : size W ≤ w) (δ : Fin n → Node k)
      (easy : HasCircuitOfLevel ℓ σ s step) :
      IsLocal (P + n) fun x j => step ((j, x j), fun d => F x (j + δ d))
variable {F : (Node k → α) → Node k → β}
theorem IsLocal.mono (hF : IsLocal ℓ σ s w P F) {Q} (le : P ≤ Q) : IsLocal ℓ σ s w Q F := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' le
  induction hF with
  | start easy => exact .start easy
  | round _ short δ easy ih => exact add_assoc d .. ▸ (ih le_add_self).round short δ easy
open scoped Fin.CommRing in
theorem IsLocal.sum [AddCommMonoid M] {G : (Node k → α) → Node k → M}
    (before : IsLocal ℓ σ (s + 10) w P fun x j => (F x j, G x j)) (short : size (β × M) ≤ w)
    (add : HasCircuitOfLevel ℓ σ s fun z : M × M => z.1 + z.2) :
    IsLocal ℓ σ (s + 10) w (P + 2 * k) fun x j => (F x j, ∑ i, G x i) := by
  let step := fun ((_, y) : (Node k × α) × (Fin 2 → β × M)) => ((y 0).1, (y 0).2 + (y 1).2)
  have adds : HasCircuitOfLevel ℓ σ (s + 10) step := by (have f4h0 := (add).mono; (try simp +zetaDelta only [← not_and_not_right, or_iff_not_and_not, ← not_exists_not.{1}, ne_eq, not_not, ← List.head?_eq_none_iff, List.head?_eq_getElem?, exists_mem_iff_elim, optionMap_eq_elim, sumElim_eq_elim, Sum.map, Prod.map_def, Function.comp_def, id_eq, Multiset.count_eq_card_filter_eq, singleton_eq_items, map_univ_eq_items, ShortList.coe_eq_items, sum_items, map_items, filter_items, items_add_items, nsmul_items, optionElim_items, bind_items, mem_items, exists_entry_iff]); (refine (HasCircuitOfLevel.prodMk (HasCircuitOfLevel.fst (HasCircuitOfLevel.comp (HasCircuitOfLevel.apply 0) (HasCircuitOfLevel.snd HasCircuitOfLevel.id))) (HasCircuitOfLevel.comp (f4h0 ?_) (HasCircuitOfLevel.prodMk (HasCircuitOfLevel.snd (HasCircuitOfLevel.comp (HasCircuitOfLevel.apply 0) (HasCircuitOfLevel.snd HasCircuitOfLevel.id))) (HasCircuitOfLevel.snd (HasCircuitOfLevel.comp (HasCircuitOfLevel.apply 1) (HasCircuitOfLevel.snd HasCircuitOfLevel.id)))))); all_goals (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega)))))
  have sums (n) : IsLocal ℓ σ (s + 10) w (P + 2 * n)
      fun x j => (F x j, ∑ i ∈ range (2 ^ n), G x (j + i)) := by
    induction n with
    | zero => simpa using before
    | succ n ih =>
      simpa [step, pow_succ, mul_two, sum_range_add, add_assoc] using!
        ih.round short ![0, 2 ^ n] adds
  have all (x j) : ∑ i ∈ range (2 ^ k), G x (j + i) = ∑ i, G x i := by
    simpa [sum_range] using Equiv.sum_comp (.addLeft j) (G x)
  simpa only [all] using sums k
variable (ℓ σ s w P F) in
structure ChannelProtocol where
  State : Type
  [code : HasCode State]
  δ : Fin P → Node k
  own : State → Node k × α
  word : Fin P → Bool → State → Bits w
  out : State → β
  run : (Node k → α) → Node k → State
  size_le : size State ≤ size (Node k × α) + P * w
  owns : HasCircuitOfLevel ℓ σ s own
  outs : HasCircuitOfLevel ℓ σ (s + 10) out
  words (c b) : HasCircuitOfLevel ℓ σ (s + 20) (word c b)
  unique (x t) : ((∀ j, own (t j) = (j, x j)) ∧
    ∀ j c, word c true (t j) = word c false (t (j + δ c))) ↔ t = run x
  out_run (x j) : out (run x j) = F x j
instance srcUp01311 : sourceTypeUp0131 (@ChannelProtocol.code) := @ChannelProtocol.code
theorem IsLocal.exists_channels (hF : IsLocal ℓ σ s w P F) :
    Nonempty (ChannelProtocol ℓ σ s w P F) := by
  induction hF with
  | @start _ _ _ f easy =>
    exact ⟨{
      State := Node k × α, δ := 0, own := id, word := default, out := f, run x j := (j, x j)
      size_le := by simp
      owns := .id
      outs := easy.mono (by omega)
      words _ _ := .const _
      unique := by simp [funext_iff]
      out_run _ _ := rfl }⟩
  | @round _ n W _ _ _ _ step _ short δ' easy ih =>
    obtain ⟨C⟩ := ih
    let new (d : Fin n) : Bool → C.State × (Fin n → W) → Bits w
      | false => fun (t, _) => paddedCode w (C.out t)
      | true => fun (_, y) => paddedCode w (y d)
    let run (x j) := (C.run x j, fun d => C.out (C.run x (j + δ' d)))
    let word := Fin.append (fun c b (t, _) => C.word c b t) new
    refine ⟨{
      State := C.State × (Fin n → W), δ := Fin.append C.δ δ', own := fun (t, _) => C.own t
      out := fun (t, y) => step (C.own t, y), word, run
      size_le := by grw [size_prod, C.size_le, size_pi, short, Fintype.card_fin, add_mul, add_assoc]
      owns := C.owns.comp_fst
      outs := by (have f4h0 := (easy).mono; have f4h1 := (C.owns).mono; (try simp +zetaDelta only [← not_and_not_right, or_iff_not_and_not, ← not_exists_not.{1}, ne_eq, not_not, ← List.head?_eq_none_iff, List.head?_eq_getElem?, exists_mem_iff_elim, optionMap_eq_elim, sumElim_eq_elim, Sum.map, Prod.map_def, Function.comp_def, id_eq, Multiset.count_eq_card_filter_eq, singleton_eq_items, map_univ_eq_items, ShortList.coe_eq_items, sum_items, map_items, filter_items, items_add_items, nsmul_items, optionElim_items, bind_items, mem_items, exists_entry_iff]); (refine (HasCircuitOfLevel.comp (f4h0 ?_) (HasCircuitOfLevel.prodMk (HasCircuitOfLevel.comp (f4h1 ?_) (HasCircuitOfLevel.fst HasCircuitOfLevel.id)) (HasCircuitOfLevel.snd HasCircuitOfLevel.id))); all_goals (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega)))))
      words := ?words
      unique x t := ?unique
      out_run x j := by simp [run, C.out_run, ((C.unique x _).2 rfl).1 j] }⟩
    case words =>
      simp only [word, Fin.forall_fin_add, Fin.append_left, Fin.append_right]
      exact ⟨fun c b => (C.words c b).comp_fst, fun d b => by cases b <;> (have f4h0 := (C.outs).mono; (try simp +zetaDelta only [← not_and_not_right, or_iff_not_and_not, ← not_exists_not.{1}, ne_eq, not_not, ← List.head?_eq_none_iff, List.head?_eq_getElem?, exists_mem_iff_elim, optionMap_eq_elim, sumElim_eq_elim, Sum.map, Prod.map_def, Function.comp_def, id_eq, Multiset.count_eq_card_filter_eq, singleton_eq_items, map_univ_eq_items, ShortList.coe_eq_items, sum_items, map_items, filter_items, items_add_items, nsmul_items, optionElim_items, bind_items, mem_items, exists_entry_iff]); (first | (refine (HasCircuitOfLevel.comp HasCircuitOfLevel.paddedCode (HasCircuitOfLevel.comp (f4h0 ?_) (HasCircuitOfLevel.fst HasCircuitOfLevel.id))); all_goals (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega)))) | (exact HasCircuitOfLevel.comp HasCircuitOfLevel.paddedCode (HasCircuitOfLevel.comp (HasCircuitOfLevel.apply d) (HasCircuitOfLevel.snd HasCircuitOfLevel.id)))))⟩
    obtain ⟨t, y, rfl⟩ : ∃ t' y, t = Function.prod t' y := ⟨_, _, rfl⟩
    calc _ ↔ ((∀ j, C.own (t j) = (j, x j)) ∧
              ∀ j c, C.word c true (t j) = C.word c false (t (j + C.δ c))) ∧
            ∀ j d, paddedCode w (y j d) = paddedCode w (C.out (t (j + δ' d))) := by
          simp [word, new, Fin.forall_fin_add, forall_and, and_assoc]
      _ ↔ t = C.run x ∧ ∀ j d, y j d = C.out (t (j + δ' d)) := by
          simp only [C.unique, (paddedCode_injective short).eq_iff]
      _ ↔ Function.prod t y = run x := by simp +contextual [run, funext_iff, forall_and]
end Circuit
end

-- Lib.Circuit.Sort
section
open Finset Shellsort
open Fintype (card)
open scoped Fin.CommRing Fin.IntCast
namespace Circuit
variable {α V : Type} {ℓ k b s : ℕ} {σ : GrowthScale}
theorem HasCircuitOfLevel.extend [HasCode V] [LinearOrder V] [BoundedOrder V] (i : ℤ) :
    HasCircuitOfLevel ℓ σ s fun y : Fin b → V => extend y i := by
  unfold Shellsort.extend
  split_ifs <;> (first | (exact HasCircuitOfLevel.const ⊥) | (exact HasCircuitOfLevel.apply (⟨i.toNat, by assumption⟩ : Fin b)) | (exact HasCircuitOfLevel.const ⊤))
theorem map_univ_eq_iff {J : Type} [Fintype J] {x y : J → Option V} :
    univ.val.map x = univ.val.map y ↔ items x = items y := by
  refine ⟨fun eq => ?_, fun eq => ?_⟩
  · simpa [items, Multiset.filterMap_map] using congr(($eq).filterMap id)
  have split (x : J → Option V) : univ.val.map x + (items x).map (fun _ => none) =
      (items x).map some + univ.val.map fun _ : J => none := by
    simp only [map_univ_eq_items, items_eq_sum, Multiset.map_finsetSum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by cases x j <;> simp [add_comm]
  exact add_right_cancel ((split x).trans (by rw [eq, split]))
set_option maxHeartbeats 1200000 in
theorem exists_isLocal_sum_eq [HasCode α] [HasCode V] {m : Bool → Node k × α → Multiset V}
    (listed : ∀ c, IsListed ℓ σ s (σ s) (m c)) (hk : k ≤ σ s) (few : b ≤ σ s)
    (short : size V ≤ σ s) (lines : b ≤ 2 ^ k) {w} (fits : 2 * (b * (1 + size V)) ≤ w) :
    ∃ T : _ → _ → Prop, IsLocal ℓ σ (s + 300) w (12 * k ^ 2 + 1) T ∧
      ∀ x, (∀ c j, (m c (j, x j)).card ≤ b) →
        ((∀ j, T x j) ↔ ∑ j, m true (j, x j) = ∑ j, m false (j, x j)) := by
  choose g writes lists using fun c => (listed c).pack few short
  let := codeOrder (Option V)
  let := Fintype.toBoundedOrder (Option V)
  have places : b * 2 ^ k ≤ 2 ^ (2 * k) := by grw [lines, two_mul, pow_add]
  obtain ⟨l, length, sorts⟩ := exists_passes_eq_iff (V := Option V) places
  let after (l : List ℕ) (x : Node k → α) (j c) := l.foldr pass (fun i => g c (i, x i)) j
  let Tables := Bool → Fin b → Option V
  let step (h : ℕ) := fun (((j, _), y) : (Node k × α) × (Fin 3 → Tables)) c i =>
    let read (d) (δ : ℤ) :=
      extend (y d c) (Fin.val i + δ / (2 ^ k : ℕ) + if j + δ < j then 1 else 0)
    max (read 0 (-h)) (min (y 1 c i) (read 2 h))
  have reads (h l) : after (h :: l) =
      fun x j => step h ((j, x j), fun d => after l x (j + ![-↑h, 0, ↑h] d)) := by
    simp only [after, funext_iff, List.foldr_cons, Shellsort.pass, sub_eq_add_neg, row_add]
    simp [step]
  have entry : size (Option V) ≤ σ (s + 1) := by (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega)))
  have steps (h) : HasCircuitOfLevel ℓ σ (s + 300) (step h) := by
    let Input := (Node k × α) × (Fin 3 → Tables)
    have proj4 (d : Fin 3) (c : Bool) : HasCircuitOfLevel ℓ σ (s+2)
        fun z : Input => z.2 d c :=
      .comp (.apply c) (.comp (.apply d) (.snd .id))
    have crossing4 (δ : ℤ) : HasCircuitOfLevel ℓ σ (s+12)
        fun z : Input => z.1.1 + δ < z.1.1 := by
      have add4 : HasCircuitOfLevel ℓ σ (s+10) fun z : Input => z.1.1 + δ :=
        .comp (.add hk) (.prodMk (.fst (.fst .id)) (.const (δ : Node k)))
      exact .comp (.lt (s := s+5) (hk.trans (σ.mono (by omega)))) (.prodMk add4 (.fst (.fst .id)))
    have get4 (d : Fin 3) (δ : ℤ) (c : Bool) (i : Fin b) :
        HasCircuitOfLevel ℓ σ (s+16) fun z : Input =>
          extend (z.2 d c) (i.val + δ / (2 ^ k : ℕ) + if z.1.1 + δ < z.1.1 then 1 else 0) := by
      have ext4 (e : ℤ) : HasCircuitOfLevel ℓ σ (s+12)
          fun z : Input => extend (z.2 d c) e :=
        ((HasCircuitOfLevel.extend e).comp (proj4 d c)).mono (by omega)
      simp only [add_ite, apply_ite (extend _)]
      exact .ite (crossing4 δ) (ext4 _) (ext4 _) (entry.trans (σ.mono (by omega)))
    have min4 {f g : Input → Option V} (hf : HasCircuitOfLevel ℓ σ (s+16) f)
        (hg : HasCircuitOfLevel ℓ σ (s+16) g) :
        HasCircuitOfLevel ℓ σ (s+22) fun z => min (f z) (g z) := by
      simp only [min_def_lt]
      have cmp4 : HasCircuitOfLevel ℓ σ (s+18) fun z => f z < g z :=
        .comp ((HasCircuitOfLevel.codeOrder_lt entry).mono (by omega)) (.prodMk hf hg)
      exact .ite cmp4 (hf.mono (by omega)) (hg.mono (by omega)) (entry.trans (σ.mono (by omega)))
    have max4 {f g : Input → Option V} (hf : HasCircuitOfLevel ℓ σ (s+22) f)
        (hg : HasCircuitOfLevel ℓ σ (s+22) g) :
        HasCircuitOfLevel ℓ σ (s+28) fun z => max (f z) (g z) := by
      simp only [max_def_lt]
      have cmp4 : HasCircuitOfLevel ℓ σ (s+24) fun z => f z < g z :=
        .comp ((HasCircuitOfLevel.codeOrder_lt entry).mono (by omega)) (.prodMk hf hg)
      exact .ite cmp4 (hg.mono (by omega)) (hf.mono (by omega)) (entry.trans (σ.mono (by omega)))
    have mid4 (c : Bool) (i : Fin b) : HasCircuitOfLevel ℓ σ (s+16)
        fun z : Input => z.2 1 c i :=
      ((HasCircuitOfLevel.apply i).comp (proj4 1 c)).mono (by omega)
    refine HasCircuitOfLevel.mono (s := s+30) ?_ (by omega)
    apply HasCircuitOfLevel.pi
    · intro c
      apply HasCircuitOfLevel.pi
      · intro i
        exact max4 ((get4 0 (-h) c i).mono (by omega)) (min4 (mid4 c i) (get4 2 h c i))
      · rw [Fintype.card_fin]; exact few.trans (σ.mono (by omega))
    · rw [Fintype.card_bool]; exact σ.two_le _
  replace fits : size Tables ≤ w := by simpa [Tables]
  have sorting (l) : IsLocal ℓ σ (s + 300) w (3 * l.length) (after l) := by
    induction l with
    | nil => exact .start (.mono (.pi writes (σ.two_le _)) (by omega))
    | cons h l ih => exact reads h l ▸ ih.round fits _ (steps h)
  have compares : HasCircuitOfLevel ℓ σ (s + 300)
      fun ((_, y) : (Node k × α) × (Fin 1 → Tables)) => y 0 true = y 0 false := by
    ((try simp +zetaDelta only [← not_and_not_right, or_iff_not_and_not, ← not_exists_not.{1}, ne_eq, not_not, ← List.head?_eq_none_iff, List.head?_eq_getElem?, exists_mem_iff_elim, optionMap_eq_elim, sumElim_eq_elim, Sum.map, Prod.map_def, Function.comp_def, id_eq, Multiset.count_eq_card_filter_eq, singleton_eq_items, map_univ_eq_items, ShortList.coe_eq_items, sum_items, map_items, filter_items, items_add_items, nsmul_items, optionElim_items, bind_items, mem_items, exists_entry_iff]); (refine (HasCircuitOfLevel.comp (HasCircuitOfLevel.eq ?_) (HasCircuitOfLevel.prodMk (HasCircuitOfLevel.comp (HasCircuitOfLevel.apply Bool.true) (HasCircuitOfLevel.comp (HasCircuitOfLevel.apply 0) (HasCircuitOfLevel.snd HasCircuitOfLevel.id))) (HasCircuitOfLevel.comp (HasCircuitOfLevel.apply Bool.false) (HasCircuitOfLevel.comp (HasCircuitOfLevel.apply 0) (HasCircuitOfLevel.snd HasCircuitOfLevel.id))))); all_goals (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega)))))
  refine ⟨_, ((sorting l).round fits 0 compares).mono (by lia), fun x small => ?_⟩
  let table (c j) := g c (j, x j)
  calc _ ↔ entries (table true) = entries (table false) := by
        simp [← sorts, after, table, funext_iff]
    _ ↔ items ↿(table true) = items ↿(table false) := map_univ_eq_iff
    _ ↔ _ := by
        simp only [← fun c j => lists c _ (small c j), items_eq_sum, Fintype.sum_prod_type]
        rfl
end Circuit
end

-- New.Seed.Diagonalization.Defs
section
open Finset Circuit
namespace PlaneNet
open scoped Fin.CommRing Fin.IntCast
variable {k ρ n c : ℕ} {cap : Fin (c + 1) → ℕ}
abbrev Residue (k : ℕ) := Fin (2 ^ (4 * k + 2))
abbrev TermCode (k c : ℕ) := Fin (c + 1) → Residue k
variable (k) in
def Exponent.code (τ : Exponent (c + 1)) : TermCode k c := fun v => τ v
variable (cap) in
noncomputable def TermCode.read (m : TermCode k c) : UnitAddCircle :=
  Weight.read cap (term fun v => (BitVec.ofFin (m v)).toInt)
theorem read_prod_eq {I : Type} {K : Finset I} (few : #K ≤ 2 ^ (2 * k)) {u : I → Exponent (c + 1)}
    (bounded : ∀ i v, |u i v| ≤ (2 ^ k : ℕ)) :
    Weight.read cap (∏ i ∈ K, term (u i)) = TermCode.read cap (∑ i ∈ K, (u i).code k) := by
  set T := ∑ i ∈ K, u i with hT
  have small (v) : |T v| ≤ (2 ^ (4 * k) : ℕ) := by
    grw [hT, Finset.sum_apply, abs_sum_le_sum_abs, bounded, sum_const, nsmul_eq_mul]
    norm_cast
    ((try simp only [← pow_add, ← pow_mul, one_mul, mul_one]); (with_reducible apply Cost.le_two_pow_of_exponent_le); (focus (repeat' (with_reducible (first | exact le_rfl | assumption | apply Cost.add_le_two_pow_max_add_one | apply Cost.log_mul | apply Cost.log_pow | exact Nat.lt_two_pow_self.le)))); lia)
  have cast (v) : (∑ i ∈ K, (u i).code k) v = T v := by simp [Exponent.code, hT]
  rw [prod_term, ← hT, TermCode.read]
  congr 2 with v
  rw [cast, BitVec.ofFin_intCast]
  exact .symm (BitVec.toInt_ofInt_eq_self (by omega) (by grind [small v]) (by grind [small v]))
abbrev PeriodicEdge (k ρ : ℕ) := Node k × Fin ρ ⊕ Node k × Node k
abbrev PeriodicLetter (k ρ n : ℕ) := Dart (PeriodicEdge k ρ) × Bits (n + 1)
abbrev PeriodicEdge.translate {k ρ : ℕ} (j : Node k) : PeriodicEdge k ρ → PeriodicEdge k ρ :=
  Sum.map (Prod.map (· + j) id) (Prod.map (· + j) id)
abbrev TileRow (k ρ n c : ℕ) := ShortList (PeriodicLetter k ρ n) × TermCode k c
abbrev PeriodicVertexModel (k ρ n c : ℕ) := Node n → TileRow k ρ n c
variable {α : Type} [HasCode α]
noncomputable def inputBits (x : Node k → α) (leg : Node k × Fin ρ) : Bool :=
  paddedCode ρ (leg.1, x leg.1) leg.2
abbrev TileRow.lettersAt (r : TileRow k ρ n c) (j : Node k) : ShortList (PeriodicLetter k ρ n) :=
  r.1.map (.map (.map (PeriodicEdge.translate j) id) id)
namespace PeriodicVertexModel
variable (𝒬 : PeriodicVertexModel k ρ n c)
abbrev Tile := {τ : Node n // (𝒬 τ).1.val ≠ []}
abbrev Site := Σ _ : Node k, 𝒬.Tile
noncomputable abbrev vertexModel : VertexModel (PeriodicEdge k ρ) (Bits (n + 1)) where
  Site := 𝒬.Site
  lettersAt s := (𝒬 s.2).lettersAt s.1
abbrev IsConfiguration (x : Node k → α) (K : Finset 𝒬.Site) : Prop :=
  𝒬.vertexModel.IsConfiguration (constantString ∘ inputBits x) K.1
variable (cap)
noncomputable abbrev weight (K : Finset 𝒬.Site) : UnitAddCircle :=
  TermCode.read cap (∑ s ∈ K, (𝒬 s.2).2)
open Classical in
noncomputable def valueModOne (x : Node k → α) : UnitAddCircle :=
  ∑ K with 𝒬.IsConfiguration x K, 𝒬.weight cap K
structure IsSurface (v : ℕ) : Prop where
  formsMaps : 𝒬.vertexModel.FormsMaps (2 ^ k * ρ)
  capped (K) : 𝒬.weight cap K ≠ 0 → #K ≤ 2 ^ k * v
end PeriodicVertexModel
open Classical in
def IsLocalValue (ℓ : ℕ) (σ : GrowthScale) (w : ℕ) (Φ : (Node k → α) → UnitAddCircle) : Prop :=
  ∃ (Ω : Type) (_ : HasCode Ω) (n : ℕ) (Accepts : (Node k → α × Ω) → Node k → Prop)
    (a : (Node k → α × Ω) → Node k → Fin (2 ^ n)),
    size Ω ≤ σ 900 ∧ 2 ^ n ≤ σ 71 ∧
    IsLocal ℓ σ 1000 w (σ 40) (fun z j => (Accepts z j, a z j)) ∧
    ∀ x, Φ x = (∑ ω with ∀ j, Accepts (Function.prod x ω) j,
      ∏ j, ((-2) ^ (a (Function.prod x ω) j : ℕ))⁻¹ : ℝ)
variable {ℓ w : ℕ} {σ : GrowthScale} {Ω : Type} [HasCode Ω] (hk : k ≤ σ 0)
include hk
theorem exists_sum_share_eq (nodes : σ 70 ≤ 2 ^ k) {q : Ω → Residue k}
    (easy : HasCircuitOfLevel ℓ σ 900 q) (bounded : ∀ ω, (q ω).1 ≤ 2 ^ k * σ 70) :
    ∃ (n : ℕ) (share : Node k × Ω → Fin (2 ^ n)),
      2 ^ n ≤ σ 71 ∧ HasCircuitOfLevel ℓ σ 950 share ∧ ∀ ω, ∑ j, (share (j, ω)).1 = q ω := by
  let number : Node k → Residue k := .castLE (by ((try simp only [← pow_add, ← pow_mul, one_mul, mul_one]); (with_reducible apply Cost.le_two_pow_of_exponent_le); (focus (repeat' (with_reducible (first | exact le_rfl | assumption | apply Cost.add_le_two_pow_max_add_one | apply Cost.log_mul | apply Cost.log_pow | exact Nat.lt_two_pow_self.le)))); lia))
  have copies : HasCircuitOfLevel ℓ σ 900 number :=
    .of_testBit (fun i _ => .testBit .id i) (by (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega))))
  let total := fun ((j, ω) : Node k × Ω) => q ω + number j
  have adds : HasCircuitOfLevel ℓ σ 949 total := by
    clear_value number
    (have f4h0 := (easy).mono; have f4h1 := (copies).mono; (try simp +zetaDelta only [← not_and_not_right, or_iff_not_and_not, ← not_exists_not.{1}, ne_eq, not_not, ← List.head?_eq_none_iff, List.head?_eq_getElem?, exists_mem_iff_elim, optionMap_eq_elim, sumElim_eq_elim, Sum.map, Prod.map_def, Function.comp_def, id_eq, Multiset.count_eq_card_filter_eq, singleton_eq_items, map_univ_eq_items, ShortList.coe_eq_items, sum_items, map_items, filter_items, items_add_items, nsmul_items, optionElim_items, bind_items, mem_items, exists_entry_iff]); (refine (HasCircuitOfLevel.comp (HasCircuitOfLevel.add ?_) (HasCircuitOfLevel.prodMk (HasCircuitOfLevel.comp (f4h0 ?_) (HasCircuitOfLevel.snd HasCircuitOfLevel.id)) (HasCircuitOfLevel.comp (f4h1 ?_) (HasCircuitOfLevel.fst HasCircuitOfLevel.id)))); all_goals (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega)))))
  have total_eq (j ω) : (total (j, ω)).1 = q ω + j := Fin.val_add_eq_of_add_lt <| by
    grw [bounded, Fin.val_castLE, j.2]
    ((try simp only [← pow_add, ← pow_mul, one_mul, mul_one]); (with_reducible apply Cost.le_two_pow_of_exponent_le); (focus (repeat' (with_reducible (first | exact le_rfl | assumption | apply Cost.add_le_two_pow_max_add_one | apply Cost.log_mul | apply Cost.log_pow | exact Nat.lt_two_pow_self.le)))); lia)
  obtain ⟨n, lt, le⟩ := σ.exists_lt_two_pow_le 70
  have digits : n ≤ σ 71 := n.lt_two_pow_self.le.trans le
  have room (j ω) : (total (j, ω)).1 / 2 ^ k < 2 ^ n :=
    Nat.div_lt_of_lt_mul (by grw [total_eq, bounded, j.2, ← mul_add_one, Nat.add_one_le_of_lt lt])
  refine ⟨n, fun (j, ω) => ⟨_, room j ω⟩, le, .of_testBit (fun i _ => ?_) (by (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega)))), fun ω => ?_⟩
  · simpa only [Nat.testBit_div_two_pow] using adds.testBit (i + k)
  zify [total_eq]
  simpa [sum_range] using Int.sum_range_add_ediv (q ω) k.two_pow_pos
open Classical in
theorem TermCode.exists_read_eq (hc : c ≤ σ 0) (cap : Fin (c + 1) → ℕ) :
    ∃ q : TermCode k c → Residue k, HasCircuitOfLevel ℓ σ 800 q ∧
      ∀ m, (q m).1 ≤ cap 0 ∧ m.read cap = (((-2) ^ (q m).1)⁻¹ : ℝ) := by
  let half : Residue k := ⟨2 ^ (4 * k + 1), by grind⟩
  let top (v) : Residue k := ⟨min (cap v) half, by grind⟩
  let Within (m : TermCode k c) := ∀ v, m v < half → ¬top v < m v
  refine ⟨fun m => if Within m ∧ m 0 < half then m 0 else 0, by ((try simp +zetaDelta only [← not_and_not_right, or_iff_not_and_not, ← not_exists_not.{1}, ne_eq, not_not, ← List.head?_eq_none_iff, List.head?_eq_getElem?, exists_mem_iff_elim, optionMap_eq_elim, sumElim_eq_elim, Sum.map, Prod.map_def, Function.comp_def, id_eq, Multiset.count_eq_card_filter_eq, singleton_eq_items, map_univ_eq_items, ShortList.coe_eq_items, sum_items, map_items, filter_items, items_add_items, nsmul_items, optionElim_items, bind_items, mem_items, exists_entry_iff]); (refine (HasCircuitOfLevel.ite (HasCircuitOfLevel.comp HasCircuitOfLevel.and (HasCircuitOfLevel.prodMk (HasCircuitOfLevel.comp HasCircuitOfLevel.not (HasCircuitOfLevel.comp (HasCircuitOfLevel.any ?_) (HasCircuitOfLevel.pi (fun j => HasCircuitOfLevel.comp HasCircuitOfLevel.and (HasCircuitOfLevel.prodMk (HasCircuitOfLevel.comp (HasCircuitOfLevel.lt ?_) (HasCircuitOfLevel.prodMk (HasCircuitOfLevel.apply j) (HasCircuitOfLevel.const half))) (HasCircuitOfLevel.comp (HasCircuitOfLevel.lt ?_) (HasCircuitOfLevel.prodMk (HasCircuitOfLevel.const (top j)) (HasCircuitOfLevel.apply j))))) ?_))) (HasCircuitOfLevel.comp (HasCircuitOfLevel.lt ?_) (HasCircuitOfLevel.prodMk (HasCircuitOfLevel.apply 0) (HasCircuitOfLevel.const half))))) (HasCircuitOfLevel.apply 0) (HasCircuitOfLevel.const 0) ?_); all_goals (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega))))),
    fun m => ⟨by grind, ?_⟩⟩
  let τ (v) := (BitVec.ofFin (m v)).toInt
  have sign (v) : if m v < half then τ v = (m v).1 else τ v < 0 := by
    grind [BitVec.toInt_eq_toNat_cond]
  have caps : (∀ v, τ v ≤ cap v) ↔ Within m := forall_congr' fun v => by grind [sign v]
  change Weight.read cap (term τ) = _
  by_cases first : m 0 < half
  ·
    have same : τ 0 = (m 0).1 := by grind
    by_cases within : Within m <;> simp [first, same, caps, within, AddCircle.coe_period]
  ·
    have negative : 0 ≤ -τ 0 := by grind
    simp [first, Weight.coe_neg_two_zpow_eq_zero negative, AddCircle.coe_period, -zpow_neg]
open Classical in
theorem isLocalValue_read_add_quarter (short : size Ω ≤ σ 900) {T : (Node k → α × Ω) → _ → Prop}
    {t : Ω → TermCode k c} {P} (test : IsLocal ℓ σ 1000 w P fun z j => (T z j, t (z j).2))
    (words : P + 2 * k + 1 ≤ σ 40) (fits : size (Prop × TermCode k c) ≤ w)
    {ω₀} (zero : t ω₀ = 0) (hc : c ≤ σ 0)
    (halves : cap 0 ≤ 2 ^ k * σ 70) (nodes : σ 70 ≤ 2 ^ k) :
    IsLocalValue ℓ σ w fun x => ∑ ω with ∀ j, T (Function.prod x ω) j,
      TermCode.read cap (∑ j, t (ω j)) + (1 / 4 : ℝ) := by
  have null : TermCode.read cap (0 : TermCode k c) = 0 := by
    simp [TermCode.read, AddCircle.coe_period]
  obtain ⟨power, finds, reads⟩ := TermCode.exists_read_eq (ℓ := ℓ) hk hc cap
  let q (m : TermCode k c) : Residue k :=
    if m = 0 then ⟨2, by grind [Nat.one_le_two_pow]⟩ else power m
  have easy : HasCircuitOfLevel ℓ σ 900 q := by (have f4h0 := (finds).mono; (try simp +zetaDelta only [← not_and_not_right, or_iff_not_and_not, ← not_exists_not.{1}, ne_eq, not_not, ← List.head?_eq_none_iff, List.head?_eq_getElem?, exists_mem_iff_elim, optionMap_eq_elim, sumElim_eq_elim, Sum.map, Prod.map_def, Function.comp_def, id_eq, Multiset.count_eq_card_filter_eq, singleton_eq_items, map_univ_eq_items, ShortList.coe_eq_items, sum_items, map_items, filter_items, items_add_items, nsmul_items, optionElim_items, bind_items, mem_items, exists_entry_iff]); (refine (HasCircuitOfLevel.ite (HasCircuitOfLevel.comp (HasCircuitOfLevel.eq ?_) (HasCircuitOfLevel.prodMk HasCircuitOfLevel.id (HasCircuitOfLevel.const 0))) (HasCircuitOfLevel.const (⟨2, by grind [Nat.one_le_two_pow]⟩ : Residue k)) (f4h0 ?_) ?_); all_goals (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega)))))
  have bounded (m) : (q m).1 ≤ 2 ^ k * σ 70 := by
    grind [le_mul_of_one_le_of_le k.two_pow_pos (σ.two_le 70)]
  obtain ⟨n, share, small, takes, shares : ∀ m, ∑ j, (share (j, m)).1 = q m⟩ :=
    exists_sum_share_eq hk nodes easy bounded
  let W := Prop × TermCode k c
  have total : IsLocal ℓ σ 1000 w (P + 2 * k) fun z j => (T z j, ∑ i, t (z i).2) :=
    test.sum fits (by ((try simp +zetaDelta only [← not_and_not_right, or_iff_not_and_not, ← not_exists_not.{1}, ne_eq, not_not, ← List.head?_eq_none_iff, List.head?_eq_getElem?, exists_mem_iff_elim, optionMap_eq_elim, sumElim_eq_elim, Sum.map, Prod.map_def, Function.comp_def, id_eq, Multiset.count_eq_card_filter_eq, singleton_eq_items, map_univ_eq_items, ShortList.coe_eq_items, sum_items, map_items, filter_items, items_add_items, nsmul_items, optionElim_items, bind_items, mem_items, exists_entry_iff]); (refine (HasCircuitOfLevel.add_pi ?_ ?_); all_goals (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega))))))
  let step := fun (((j, _, ω), y) : (Node k × α × Ω) × (Fin 1 → W)) =>
    (if (y 0).2 = 0 then ω = ω₀ else (y 0).1, share (j, (y 0).2))
  have decides : HasCircuitOfLevel ℓ σ 1000 step := by (have f4h0 := (takes).mono; (try simp +zetaDelta only [← not_and_not_right, or_iff_not_and_not, ← not_exists_not.{1}, ne_eq, not_not, ← List.head?_eq_none_iff, List.head?_eq_getElem?, exists_mem_iff_elim, optionMap_eq_elim, sumElim_eq_elim, Sum.map, Prod.map_def, Function.comp_def, id_eq, Multiset.count_eq_card_filter_eq, singleton_eq_items, map_univ_eq_items, ShortList.coe_eq_items, sum_items, map_items, filter_items, items_add_items, nsmul_items, optionElim_items, bind_items, mem_items, exists_entry_iff]); (refine (HasCircuitOfLevel.prodMk (HasCircuitOfLevel.ite (HasCircuitOfLevel.comp (HasCircuitOfLevel.eq ?_) (HasCircuitOfLevel.prodMk (HasCircuitOfLevel.snd (HasCircuitOfLevel.comp (HasCircuitOfLevel.apply 0) (HasCircuitOfLevel.snd HasCircuitOfLevel.id))) (HasCircuitOfLevel.const 0))) (HasCircuitOfLevel.comp (HasCircuitOfLevel.eq ?_) (HasCircuitOfLevel.prodMk (HasCircuitOfLevel.snd (HasCircuitOfLevel.snd (HasCircuitOfLevel.fst HasCircuitOfLevel.id))) (HasCircuitOfLevel.const ω₀))) (HasCircuitOfLevel.fst (HasCircuitOfLevel.comp (HasCircuitOfLevel.apply 0) (HasCircuitOfLevel.snd HasCircuitOfLevel.id))) ?_) (HasCircuitOfLevel.comp (f4h0 ?_) (HasCircuitOfLevel.prodMk (HasCircuitOfLevel.fst (HasCircuitOfLevel.fst HasCircuitOfLevel.id)) (HasCircuitOfLevel.snd (HasCircuitOfLevel.comp (HasCircuitOfLevel.apply 0) (HasCircuitOfLevel.snd HasCircuitOfLevel.id)))))); all_goals (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega)))))
  refine ⟨Ω, _, n, _, _, short, small, (total.round fits 0 decides).mono words, fun x => ?_⟩
  let m (ω : Node k → Ω) := ∑ j, t (ω j)
  let Accepted (ω) := ∀ j, if m ω = 0 then ω j = ω₀ else T (Function.prod x ω) j
  let weight (ω) : UnitAddCircle := (((-2) ^ (q (m ω)).1)⁻¹ : ℝ)
  have weight_eq (ω) : (if Accepted ω then weight ω else 0) =
      (if ∀ j, T (Function.prod x ω) j then (m ω).read cap else 0) +
        if ω = fun _ => ω₀ then ↑(1 / 4 : ℝ) else 0 := by
    by_cases vanishes : m ω = 0
    · norm_num [Accepted, weight, q, vanishes, null, funext_iff]
    · have other : ω ≠ fun _ => ω₀ := fun eq => vanishes (by simp [m, eq, zero])
      simp [Accepted, weight, q, vanishes, reads, other]
  calc _ = ∑ ω with Accepted ω, weight ω := by
        simp only [sum_filter, weight_eq, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte, m]
    _ = (∑ ω with Accepted ω, ∏ j, ((-2) ^ (share (j, m ω)).1)⁻¹ : ℝ) := by
        simp only [weight, QuotientAddGroup.mk_sum, prod_inv_distrib, prod_pow_eq_pow_sum, shares]
    _ = _ := by simp [Accepted, m]
end PlaneNet
end

-- New.Seed.Diagonalization.Listing
section
abbrev sourceTypeUp1008.{u} {α : Sort u} (_ : α) : Sort u := α
open Finset Circuit Classical
section
namespace PlaneNet
end PlaneNet
open PlaneNet
variable {k ρ n c a ℓ : ℕ} {σ : GrowthScale} {cap : Fin (c + 1) → ℕ} {α S E D : Type}
variable (k c α S E D) in
structure PlaneNet.OrderedVertexModel where
  Precedes : S → S → Prop
  [isStrictOrder : IsStrictOrder S Precedes]
  letters : S → Multiset (Dart E × D)
  boundary : Node k × α → Multiset (Dart E × D)
  exponent : S → TermCode k c
instance PlaneNet.srcUp10081 : sourceTypeUp1008 (@OrderedVertexModel.isStrictOrder) := @OrderedVertexModel.isStrictOrder
variable (k n a σ cap) in
structure PlaneNet.HasEvaluatorSizes [HasCode (Fin (σ 40))] : Prop where
  short : k ≤ σ 0 ∧ n ≤ σ 0 ∧ c ≤ σ 0
  leg : size (Fin (σ 40)) ≤ σ 0
  items : a ∈ Set.Ioc (σ 40) (σ 60)
  halves : cap 0 ≤ 2 ^ k * σ 70
  nodes : σ 70 ≤ 2 ^ k
theorem PlaneNet.portLetters_prod {N Λ : Type} [Fintype N] [Fintype Λ] (port : N × Λ → Dart E)
    (δ : N × Λ → D) : portLetters port δ = ∑ j, portLetters (port ⟨j, ·⟩) (δ ⟨j, ·⟩) := by
  simpa only [portLetters, ← Multiset.bind_singleton] using! Fintype.sum_prod_type _
section
namespace PlaneNet.OrderedVertexModel
end PlaneNet.OrderedVertexModel
open PlaneNet.OrderedVertexModel
variable (𝓘 : OrderedVertexModel k c α S E D)
abbrev PlaneNet.OrderedVertexModel.degree (u : S) : ℕ := (𝓘.letters u).card
abbrev PlaneNet.OrderedVertexModel.IsSite (u : S) : Prop := 0 < 𝓘.degree u
abbrev PlaneNet.OrderedVertexModel.IsPaired (x : Node k → α) (m : Multiset S) : Prop :=
  PairsUp (m.bind 𝓘.letters) (∑ j, 𝓘.boundary (j, x j))
structure PlaneNet.OrderedVertexModel.IsConfiguration (x : Node k → α) (M : Finset S) : Prop where
  chain : IsChain 𝓘.Precedes (SetLike.coe M)
  valid : ∀ u ∈ M, 𝓘.IsSite u
  paired : 𝓘.IsPaired x M.1
theorem PlaneNet.OrderedVertexModel.isConfiguration_iff (x : Node k → α) (M : Finset S) :
    IsConfiguration 𝓘 x M ↔
    (IsChain 𝓘.Precedes (SetLike.coe M)) ∧
    (∀ u ∈ M, 𝓘.IsSite u) ∧
    (𝓘.IsPaired x M.1) := by
  constructor
  · rintro ⟨hf0, hf1, hf2⟩
    exact ⟨hf0, hf1, hf2⟩
  · rintro ⟨hf0, hf1, hf2⟩
    exact ⟨hf0, hf1, hf2⟩
variable [HasCode α]
variable (a cap) in
def PlaneNet.OrderedVertexModel.Imitates (𝒬 : PeriodicVertexModel k ρ n c) (x : Node k → α) : Prop :=
  ∃ lift, Set.BijOn lift {K | 𝒬.IsConfiguration x K} {M | 𝓘.IsConfiguration x M} ∧
    ∀ K, 𝒬.IsConfiguration x K → ∑ u ∈ lift K, 𝓘.exponent u = ∑ s ∈ K, (𝒬 s.2).2 ∧
      (𝒬.weight cap K ≠ 0 → ∑ u ∈ lift K, 𝓘.degree u ≤ 2 ^ k * a)
variable {𝓘} [HasCode S]
theorem PlaneNet.OrderedVertexModel.Imitates.valueModOne_eq {𝒬 : PeriodicVertexModel k ρ n c} {x} (h : 𝓘.Imitates a cap 𝒬 x)
    (light : ∀ u, 𝓘.degree u ≤ a) :
    𝒬.valueModOne cap x = ∑ ω : Node k → ShortList S (2 * a) with
      IsCut 𝓘.Precedes 𝓘.degree (2 * a) (.ofFn (ω ·)) ∧ 𝓘.IsPaired x (∑ j, (ω j).1),
      TermCode.read cap (∑ j, ((Multiset.ofList (ω j).1).map 𝓘.exponent).sum) := by
  obtain ⟨lift, bij, lifts⟩ := h
  let f (m : Multiset S) := if 𝓘.IsPaired x m then TermCode.read cap (m.map 𝓘.exponent).sum else 0
  have small (M : Finset S) (chain : IsChain 𝓘.Precedes (SetLike.coe M))
      (valid : ∀ u ∈ M, 𝓘.IsSite u) (counts : f M.1 ≠ 0) :
      ∑ u ∈ M, 𝓘.degree u ≤ 2 ^ k * a := by
    obtain ⟨paired, ne⟩ := ite_ne_right_iff.1 counts
    obtain ⟨K, hK, rfl⟩ := bij.surjOn ⟨chain, valid, paired⟩
    obtain ⟨exponents, few⟩ := lifts K hK
    exact few (by rwa [PeriodicVertexModel.weight, ← exponents])
  calc 𝒬.valueModOne cap x
    _ = ∑ M with 𝓘.IsConfiguration x M, TermCode.read cap (∑ u ∈ M, 𝓘.exponent u) :=
        bij.sum_filter_eq fun K hK => by rw [(lifts K hK).1]
    _ = ∑ M : Finset S with IsChain 𝓘.Precedes (SetLike.coe M) ∧ ∀ u ∈ M, 𝓘.IsSite u, f M.1 := by
        simp only [f, ← sum_filter, filter_filter, isConfiguration_iff, and_assoc]
        rfl
    _ = _ := by
        rw [← sum_isCut light f small]
        simp only [f, ← sum_filter, filter_filter, Multiset.map_finsetSum, Multiset.sum_sum]
variable [HasCode E] [HasCode D]
variable (a ℓ σ 𝓘) in
structure PlaneNet.OrderedVertexModel.IsEasy : Prop where
  precedes : HasCircuitOfLevel ℓ σ 300 fun z : S × S => 𝓘.Precedes z.1 z.2
  letters : IsListed ℓ σ 600 a 𝓘.letters
  boundary : IsListed ℓ σ 300 a 𝓘.boundary
  exponent : HasCircuitOfLevel ℓ σ 170 𝓘.exponent
  size_letter_le : size (Dart E × D) ≤ σ 36
  size_site_le : size S ≤ a * σ 39
theorem PlaneNet.hasCircuitOfLevel_flip {t} :
    HasCircuitOfLevel ℓ σ (t + 2) (Dart.flip : Dart E → _) :=
  .prodMk (.fst .id) (.comp (.table (!·)) (.snd .id))
theorem PlaneNet.OrderedVertexModel.IsEasy.hasCircuitOfLevel_isBlock (easy : 𝓘.IsEasy a ℓ σ) (few : a ≤ σ 60) :
    HasCircuitOfLevel ℓ σ 950 fun ((l, next) : ShortList S (2 * a) × Option S) =>
      IsBlock 𝓘.Precedes 𝓘.degree (2 * a) l next := by
  have letter : size (Dart E × D) ≤ σ 36 := easy.size_letter_le
  have count (l : List S) : (l.map 𝓘.degree).sum = (Multiset.bind l 𝓘.letters).card :=
    (Multiset.card_bind (.ofList l) _).symm
  simp only [isBlock_iff, ShortList.pairwise_iff, count, degree, ← Multiset.card_add,
    ← not_le (α := ℕ), ← Multiset.mem_coe]
  obtain ⟨F4T, _, f4g, places, table, eq⟩ := easy.letters
  grw [few] at places
  simp only [eq]
  (have f4h0 := (table).mono; have f4h1 := (easy.precedes).mono; (try simp +zetaDelta only [← not_and_not_right, or_iff_not_and_not, ← not_exists_not.{1}, ne_eq, not_not, ← List.head?_eq_none_iff, List.head?_eq_getElem?, exists_mem_iff_elim, optionMap_eq_elim, sumElim_eq_elim, Sum.map, Prod.map_def, Function.comp_def, id_eq, Multiset.count_eq_card_filter_eq, singleton_eq_items, map_univ_eq_items, ShortList.coe_eq_items, sum_items, map_items, filter_items, items_add_items, nsmul_items, optionElim_items, bind_items, mem_items, exists_entry_iff]); (refine (HasCircuitOfLevel.comp (s := 949) (α := ShortList S (2*a) × Option S) (β := Prop × Prop) (γ := Prop) HasCircuitOfLevel.and (HasCircuitOfLevel.prodMk (ℓ := ℓ) (σ := σ) (γ := ShortList S (2*a) × Option S) (α := Prop) (β := Prop) (s := 948) (HasCircuitOfLevel.comp HasCircuitOfLevel.not (HasCircuitOfLevel.comp (HasCircuitOfLevel.any ?_) (HasCircuitOfLevel.pi (fun j => HasCircuitOfLevel.optionElim (HasCircuitOfLevel.getElem? (HasCircuitOfLevel.fst HasCircuitOfLevel.id) ?_) (HasCircuitOfLevel.const False) (HasCircuitOfLevel.card_le (HasCircuitOfLevel.comp (f4h0 ?_) (HasCircuitOfLevel.snd HasCircuitOfLevel.id)) ?_ ?_) ?_) ?_))) (HasCircuitOfLevel.comp (s := 947) (α := ShortList S (2*a) × Option S) (β := Prop × Prop) (γ := Prop) HasCircuitOfLevel.and (HasCircuitOfLevel.prodMk (ℓ := ℓ) (σ := σ) (γ := ShortList S (2*a) × Option S) (α := Prop) (β := Prop) (s := 946) (HasCircuitOfLevel.comp HasCircuitOfLevel.not (HasCircuitOfLevel.comp (HasCircuitOfLevel.any ?_) (HasCircuitOfLevel.pi (fun j => HasCircuitOfLevel.comp (HasCircuitOfLevel.any ?_) (HasCircuitOfLevel.pi (fun j_1 => HasCircuitOfLevel.comp HasCircuitOfLevel.and (HasCircuitOfLevel.prodMk (HasCircuitOfLevel.const (j < j_1)) (HasCircuitOfLevel.optionElim (HasCircuitOfLevel.getElem? (HasCircuitOfLevel.fst HasCircuitOfLevel.id) ?_) (HasCircuitOfLevel.const False) (HasCircuitOfLevel.optionElim (HasCircuitOfLevel.getElem? (HasCircuitOfLevel.fst (HasCircuitOfLevel.fst HasCircuitOfLevel.id)) ?_) (HasCircuitOfLevel.const False) (HasCircuitOfLevel.comp HasCircuitOfLevel.not (HasCircuitOfLevel.comp (f4h1 ?_) (HasCircuitOfLevel.prodMk (HasCircuitOfLevel.snd (HasCircuitOfLevel.fst HasCircuitOfLevel.id)) (HasCircuitOfLevel.snd HasCircuitOfLevel.id)))) ?_) ?_))) ?_)) ?_))) (HasCircuitOfLevel.comp (s := 945) (α := ShortList S (2*a) × Option S) (β := Prop × Prop) (γ := Prop) HasCircuitOfLevel.and (HasCircuitOfLevel.prodMk (ℓ := ℓ) (σ := σ) (γ := ShortList S (2*a) × Option S) (α := Prop) (β := Prop) (s := 944) (HasCircuitOfLevel.comp HasCircuitOfLevel.not (HasCircuitOfLevel.comp (HasCircuitOfLevel.any ?_) (HasCircuitOfLevel.pi (fun j => HasCircuitOfLevel.optionElim (HasCircuitOfLevel.getElem? (HasCircuitOfLevel.fst HasCircuitOfLevel.id) ?_) (HasCircuitOfLevel.const False) (HasCircuitOfLevel.optionElim (HasCircuitOfLevel.snd (HasCircuitOfLevel.fst HasCircuitOfLevel.id)) (HasCircuitOfLevel.const False) (HasCircuitOfLevel.comp HasCircuitOfLevel.not (HasCircuitOfLevel.comp (f4h1 ?_) (HasCircuitOfLevel.prodMk (HasCircuitOfLevel.snd (HasCircuitOfLevel.fst HasCircuitOfLevel.id)) (HasCircuitOfLevel.snd HasCircuitOfLevel.id)))) ?_) ?_) ?_))) (HasCircuitOfLevel.comp (s := 943) (α := ShortList S (2*a) × Option S) (β := Prop × Prop) (γ := Prop) HasCircuitOfLevel.and (HasCircuitOfLevel.prodMk (ℓ := ℓ) (σ := σ) (γ := ShortList S (2*a) × Option S) (α := Prop) (β := Prop) (s := 942) (HasCircuitOfLevel.card_le (n := 2*a) (g := fun (x : ShortList S (2*a) × Option S) (p : Fin (2*a) × F4T) => x.1.1[p.1.val]?.elim none (fun v => f4g v p.2)) (HasCircuitOfLevel.pi (fun (j : Fin (2*a) × F4T) => HasCircuitOfLevel.optionElim (HasCircuitOfLevel.getElem? (HasCircuitOfLevel.fst HasCircuitOfLevel.id) ?_) (HasCircuitOfLevel.const Option.none) (HasCircuitOfLevel.comp (HasCircuitOfLevel.comp (HasCircuitOfLevel.apply j.2) (f4h0 ?_)) (HasCircuitOfLevel.snd HasCircuitOfLevel.id)) ?_) ?_) ?_ ?_) (HasCircuitOfLevel.comp (g := fun (z : ShortList S (2*a) × Option S) => z.2.elim False fun y => (items (Sum.elim (fun r : Fin (2*a) × F4T => z.1.1[r.1.val]?.elim none (fun v => f4g v r.2)) (f4g y))).card ≤ 2*a) HasCircuitOfLevel.not (HasCircuitOfLevel.optionElim (γ := ShortList S (2*a) × Option S) (α := S) (HasCircuitOfLevel.snd HasCircuitOfLevel.id) (HasCircuitOfLevel.const False) (HasCircuitOfLevel.card_le (n := 2*a) (g := fun (x : (ShortList S (2*a) × Option S) × S) (p : (Fin (2*a) × F4T) ⊕ F4T) => Sum.elim (fun r : Fin (2*a) × F4T => x.1.1.1[r.1.val]?.elim none (fun v => f4g v r.2)) (f4g x.2) p) (HasCircuitOfLevel.pi (fun j => HasCircuitOfLevel.sumElim (fun (j : Fin (2*a) × F4T) => HasCircuitOfLevel.optionElim (HasCircuitOfLevel.getElem? (HasCircuitOfLevel.fst (HasCircuitOfLevel.fst HasCircuitOfLevel.id)) ?_) (HasCircuitOfLevel.const Option.none) (HasCircuitOfLevel.comp (HasCircuitOfLevel.comp (HasCircuitOfLevel.apply j.2) (f4h0 ?_)) (HasCircuitOfLevel.snd HasCircuitOfLevel.id)) ?_) (fun k => HasCircuitOfLevel.comp (HasCircuitOfLevel.comp (HasCircuitOfLevel.apply k) (f4h0 ?_)) (HasCircuitOfLevel.snd HasCircuitOfLevel.id)) j) ?_) ?_ ?_) ?_)))))))))); all_goals (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega)))))
variable [HasCode (Fin (σ 40))] (easy : 𝓘.IsEasy a ℓ σ) (sizes : HasEvaluatorSizes k n a σ cap)
include easy sizes
theorem PlaneNet.OrderedVertexModel.IsEasy.exists_isLocal_isPaired :
    ∃ T : (Node k → α × ShortList S (2 * a)) → Node k → Prop,
      IsLocal ℓ σ 1000 (a * σ 40) (12 * k ^ 2 + 1) T ∧
      ∀ x ω, (∀ j, ((ω j).1.map 𝓘.degree).sum ≤ 2 * a) →
        ((∀ j, T (Function.prod x ω) j) ↔ 𝓘.IsPaired x (∑ j, (ω j).1)) := by
  obtain ⟨hk : k ≤ σ 0, -⟩ := sizes.short
  have a_le : a ≤ σ 60 := sizes.items.2
  have letter : size (Dart E × D) ≤ σ 36 := easy.size_letter_le
  let Ω := ShortList S (2 * a)
  let own := fun ((_, _, l) : Node k × α × Ω) => (Multiset.ofList l.1).bind 𝓘.letters
  let given := fun ((j, x, _) : Node k × α × Ω) => 𝓘.boundary (j, x)
  let side : Bool → _
    | true => fun z => own z + (given z).map flipLetter
    | false => fun z => given z + (own z).map flipLetter
  have listed (c) : IsListed ℓ σ 700 (σ 700) (side c) := by
    obtain ⟨_, _, _, places, letters, letters_eq⟩ := easy.letters
    obtain ⟨_, _, _, places', boundary, boundary_eq⟩ := easy.boundary
    grw [a_le] at places places'
    simp only [side, own, given, letters_eq, boundary_eq]
    cases c <;> (have f4h0 := (letters).mono; have f4h1 := (boundary).mono; (try simp +zetaDelta only [← not_and_not_right, or_iff_not_and_not, ← not_exists_not.{1}, ne_eq, not_not, ← List.head?_eq_none_iff, List.head?_eq_getElem?, exists_mem_iff_elim, optionMap_eq_elim, sumElim_eq_elim, Sum.map, Prod.map_def, Function.comp_def, id_eq, Multiset.count_eq_card_filter_eq, singleton_eq_items, map_univ_eq_items, ShortList.coe_eq_items, sum_items, map_items, filter_items, items_add_items, nsmul_items, optionElim_items, bind_items, mem_items, exists_entry_iff]); (first | (refine (HasCircuitOfLevel.isListed (HasCircuitOfLevel.pi (fun j => HasCircuitOfLevel.sumElim (fun j => HasCircuitOfLevel.comp (HasCircuitOfLevel.comp (HasCircuitOfLevel.apply j) (f4h1 ?_)) (HasCircuitOfLevel.prodMk (HasCircuitOfLevel.fst HasCircuitOfLevel.id) (HasCircuitOfLevel.fst (HasCircuitOfLevel.snd HasCircuitOfLevel.id)))) (fun k_1 => HasCircuitOfLevel.optionElim (HasCircuitOfLevel.optionElim (HasCircuitOfLevel.getElem? (HasCircuitOfLevel.snd (HasCircuitOfLevel.snd HasCircuitOfLevel.id)) ?_) (HasCircuitOfLevel.const Option.none) (HasCircuitOfLevel.comp (HasCircuitOfLevel.comp (HasCircuitOfLevel.apply k_1.2) (f4h0 ?_)) (HasCircuitOfLevel.snd HasCircuitOfLevel.id)) ?_) (HasCircuitOfLevel.const Option.none) (HasCircuitOfLevel.comp HasCircuitOfLevel.some (HasCircuitOfLevel.prodMk (HasCircuitOfLevel.comp PlaneNet.hasCircuitOfLevel_flip (HasCircuitOfLevel.fst (HasCircuitOfLevel.snd HasCircuitOfLevel.id))) (HasCircuitOfLevel.snd (HasCircuitOfLevel.snd HasCircuitOfLevel.id)))) ?_) j) ?_) ?_); all_goals (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega)))) | (refine (HasCircuitOfLevel.isListed (HasCircuitOfLevel.pi (fun j => HasCircuitOfLevel.sumElim (fun j => HasCircuitOfLevel.optionElim (HasCircuitOfLevel.getElem? (HasCircuitOfLevel.snd (HasCircuitOfLevel.snd HasCircuitOfLevel.id)) ?_) (HasCircuitOfLevel.const Option.none) (HasCircuitOfLevel.comp (HasCircuitOfLevel.comp (HasCircuitOfLevel.apply j.2) (f4h0 ?_)) (HasCircuitOfLevel.snd HasCircuitOfLevel.id)) ?_) (fun k_1 => HasCircuitOfLevel.optionElim (HasCircuitOfLevel.comp (HasCircuitOfLevel.comp (HasCircuitOfLevel.apply k_1) (f4h1 ?_)) (HasCircuitOfLevel.prodMk (HasCircuitOfLevel.fst HasCircuitOfLevel.id) (HasCircuitOfLevel.fst (HasCircuitOfLevel.snd HasCircuitOfLevel.id)))) (HasCircuitOfLevel.const Option.none) (HasCircuitOfLevel.comp HasCircuitOfLevel.some (HasCircuitOfLevel.prodMk (HasCircuitOfLevel.comp PlaneNet.hasCircuitOfLevel_flip (HasCircuitOfLevel.fst (HasCircuitOfLevel.snd HasCircuitOfLevel.id))) (HasCircuitOfLevel.snd (HasCircuitOfLevel.snd HasCircuitOfLevel.id)))) ?_) j) ?_) ?_); all_goals (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega))))))
  have tables :=
    calc 2 * (3 * a * (1 + size (Dart E × D))) = a * (6 * (1 + size (Dart E × D))) := by ring
      _ ≤ a * σ 40 := Nat.mul_le_mul_left _ (by (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega))))
  obtain ⟨T, sorts, sides⟩ := exists_isLocal_sum_eq listed (by (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega)))) (by (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega)))) (by (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega))))
    (sizes.nodes.trans' (by (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega))))) tables
  refine ⟨T, sorts, fun x ω fits => (sides _ fun c j => ?small).trans ?paired⟩
  case small =>
    have boundary := easy.boundary.card_le (j, x j)
    have block : (own (j, x j, ω j)).card ≤ 2 * a := by simpa [own] using! fits j
    cases c <;> grind [Multiset.card_add, Multiset.card_map, Function.prod]
  have blockwise : (∑ j, Multiset.ofList (ω j).1).bind 𝓘.letters = ∑ j, own (j, x j, ω j) :=
    Multiset.bind_assoc
  simp only [IsPaired, PairsUp, blockwise, excess_eq_iff, Multiset.map_finsetSum, ← sum_add_distrib]
  rfl
theorem PlaneNet.OrderedVertexModel.IsEasy.exists_isLocalValue :
    ∃ Φ, IsLocalValue ℓ σ (a * σ 40) Φ ∧ ∀ (𝒬 : PeriodicVertexModel k (σ 40) n c) x,
      𝓘.Imitates a cap 𝒬 x → Φ x = 𝒬.valueModOne cap x + (1 / 4 : ℝ) := by
  obtain ⟨hk : k ≤ σ 0, -, hc : c ≤ σ 0⟩ := sizes.short
  obtain ⟨le_a : σ 40 < a, a_le : a ≤ σ 60⟩ := sizes.items
  have short : size S ≤ σ 61 := easy.size_site_le.trans (by (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega))))
  let Ω := ShortList S (2 * a)
  have room : σ 40 ≤ a * σ 40 := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨T, pairs, paired⟩ := easy.exists_isLocal_isPaired sizes
  have shows : HasCircuitOfLevel ℓ σ 1000
      fun (((_, _, l), same) : (Node k × α × Ω) × (Fin 1 → Prop)) => (same 0, l.1.head?) := by
    ((try simp +zetaDelta only [← not_and_not_right, or_iff_not_and_not, ← not_exists_not.{1}, ne_eq, not_not, ← List.head?_eq_none_iff, List.head?_eq_getElem?, exists_mem_iff_elim, optionMap_eq_elim, sumElim_eq_elim, Sum.map, Prod.map_def, Function.comp_def, id_eq, Multiset.count_eq_card_filter_eq, singleton_eq_items, map_univ_eq_items, ShortList.coe_eq_items, sum_items, map_items, filter_items, items_add_items, nsmul_items, optionElim_items, bind_items, mem_items, exists_entry_iff]); (refine (HasCircuitOfLevel.prodMk (HasCircuitOfLevel.comp (HasCircuitOfLevel.apply 0) (HasCircuitOfLevel.snd HasCircuitOfLevel.id)) (HasCircuitOfLevel.getElem? (HasCircuitOfLevel.snd (HasCircuitOfLevel.snd (HasCircuitOfLevel.fst HasCircuitOfLevel.id))) ?_)); all_goals (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega)))))
  let W := Prop × Option S
  have fits : size W ≤ a * σ 40 :=
    calc _ ≤ a * (2 + σ 39) := by grind [size_prod, size_option, size_prop, easy.size_site_le]
      _ ≤ _ := Nat.mul_le_mul_left _ (by (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega))))
  let total (l : Ω) := ((Multiset.ofList l.1).map 𝓘.exponent).sum
  let Passes (l : Ω) := IsBlock 𝓘.Precedes 𝓘.degree (2 * a) l
  have block : HasCircuitOfLevel ℓ σ 950 fun (l, next) => Passes l next :=
    easy.hasCircuitOfLevel_isBlock a_le
  have tests : HasCircuitOfLevel ℓ σ 1000
      fun (((j, _, l), y) : (Node k × α × Ω) × (Fin 2 → W)) =>
        (Passes l (if j + 1 = 0 then none else (y 1).2) ∧ (y 0).1, total l) := by
    clear_value Passes
    (have f4h0 := (block).mono; have f4h1 := (easy.exponent).mono; (try simp +zetaDelta only [← not_and_not_right, or_iff_not_and_not, ← not_exists_not.{1}, ne_eq, not_not, ← List.head?_eq_none_iff, List.head?_eq_getElem?, exists_mem_iff_elim, optionMap_eq_elim, sumElim_eq_elim, Sum.map, Prod.map_def, Function.comp_def, id_eq, Multiset.count_eq_card_filter_eq, singleton_eq_items, map_univ_eq_items, ShortList.coe_eq_items, sum_items, map_items, filter_items, items_add_items, nsmul_items, optionElim_items, bind_items, mem_items, exists_entry_iff]); (refine (HasCircuitOfLevel.prodMk (HasCircuitOfLevel.comp HasCircuitOfLevel.and (HasCircuitOfLevel.prodMk (HasCircuitOfLevel.comp (f4h0 ?_) (HasCircuitOfLevel.prodMk (HasCircuitOfLevel.snd (HasCircuitOfLevel.snd (HasCircuitOfLevel.fst HasCircuitOfLevel.id))) (HasCircuitOfLevel.ite (HasCircuitOfLevel.comp (HasCircuitOfLevel.eq ?_) (HasCircuitOfLevel.prodMk (HasCircuitOfLevel.comp (HasCircuitOfLevel.add ?_) (HasCircuitOfLevel.prodMk (HasCircuitOfLevel.fst (HasCircuitOfLevel.fst HasCircuitOfLevel.id)) (HasCircuitOfLevel.const 1))) (HasCircuitOfLevel.const 0))) (HasCircuitOfLevel.const Option.none) (HasCircuitOfLevel.snd (HasCircuitOfLevel.comp (HasCircuitOfLevel.apply 1) (HasCircuitOfLevel.snd HasCircuitOfLevel.id))) ?_))) (HasCircuitOfLevel.fst (HasCircuitOfLevel.comp (HasCircuitOfLevel.apply 0) (HasCircuitOfLevel.snd HasCircuitOfLevel.id))))) (HasCircuitOfLevel.comp (HasCircuitOfLevel.finsetSum ?_ (HasCircuitOfLevel.add_pi ?_ ?_)) (HasCircuitOfLevel.pi (fun j => HasCircuitOfLevel.optionElim (HasCircuitOfLevel.optionElim (HasCircuitOfLevel.getElem? (HasCircuitOfLevel.snd (HasCircuitOfLevel.snd (HasCircuitOfLevel.fst HasCircuitOfLevel.id))) ?_) (HasCircuitOfLevel.const Option.none) (HasCircuitOfLevel.comp HasCircuitOfLevel.some (HasCircuitOfLevel.comp (f4h1 ?_) (HasCircuitOfLevel.snd HasCircuitOfLevel.id))) ?_) (HasCircuitOfLevel.const 0) (HasCircuitOfLevel.snd HasCircuitOfLevel.id) ?_) ?_))); all_goals (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega)))))
  have test : IsLocal ℓ σ 1000 (a * σ 40) (12 * k ^ 2 + 1 + 1 + 2) fun z j =>
      (Passes (z j).2 (if j + 1 = 0 then none else (z (j + 1)).2.1.head?) ∧ T z j,
        total (z j).2) := by
    simpa using! (pairs.round (room.trans' (by (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega))))) 0 shows).round fits ![0, 1] tests
  have empty : total ⟨[], by simp⟩ = 0 := rfl
  have words : 12 * k ^ 2 + 1 + 1 + 2 + 2 * k + 1 ≤ σ 40 := by (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega)))
  refine ⟨_, isLocalValue_read_add_quarter hk
    (by (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega)))) test words (room.trans' (by (repeat' first | (with_reducible (first | (apply GrowthScale.le_size_of_level_le; (first | assumption | exact le_rfl); (first | decide | omega)) | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro | refine GrowthScale.pow_le_size_succ_of_le_dim ?_ (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)))) | rw [Circuit.size_prod] | rw [Circuit.size_pi] | rw [Circuit.size_option] | rw [Circuit.size_sum] | rw [Circuit.size_shortList] | rw [Circuit.size_fin_two_pow] | simp only [Circuit.size_bool, Circuit.size_prop, Circuit.card_bitIndex, Finset.card_univ, Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,Fintype.card_sum] | (with_reducible (first | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl | decide | omega))))) empty hc
    sizes.halves sizes.nodes, fun 𝒬 x imitates => ?_⟩
  rw [imitates.valueModOne_eq easy.letters.card_le]
  congr! 4 with ω
  rw [isCut_iff fun u => (easy.letters.card_le u).trans (by omega)]
  exact forall_and.trans (and_congr_right fun passes => paired x ω fun j => (passes j).fits)
end
end
end
