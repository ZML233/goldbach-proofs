import Mathlib

theorem Conjectures.ZeroErrorCodes.TernarySixUpper : (by
  classical
  exact
    let dist : (n q : ℕ) → (Fin n → Fin q) → (Fin n → Fin q) → ℕ :=
      fun n q x y => (Finset.univ.filter (fun i => x i ≠ y i)).card
    let Covers : (n q : ℕ) → Finset (Fin n → Fin q) → Prop :=
      fun n q C => ∀ x : Fin n → Fin q, ∃ c ∈ C, dist n q x c ≤ 1
    ∃ C : Finset (Fin 6 → Fin 3), C.card = 73 ∧ Covers 6 3 C) := by
  intro dist Covers
  let vals : List (Fin 729) := [
    7, 20, 37, 48, 59, 69, 93, 94, 95, 105, 108, 110, 133, 135, 136,
    161, 165, 180, 197, 199, 206, 215, 227, 238, 241, 243, 252, 267, 274, 284,
    290, 296, 302, 310, 313, 316, 332, 343, 355, 366, 389, 399, 421, 428, 436,
    450, 465, 470, 503, 508, 519, 523, 545, 558, 570, 585, 604, 617, 620, 628,
    632, 637, 646, 649, 650, 660, 663, 677, 687, 700, 703, 714, 728]
  let word := fun (x : Fin 729) (i : Fin 6) =>
    (⟨x.val / 3 ^ i.val % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3)
  let code := fun (x : Fin 6 → Fin 3) => (x 0).val + 3 * (x 1).val + 9 * (x 2).val +
    27 * (x 3).val + 81 * (x 4).val + 243 * (x 5).val
  have inv : ∀ i : Fin 729, code (word i) = i.val := by
    unfold word code
    decide +kernel
  have inj : Function.Injective word := by
    intro i j h
    exact Fin.ext ((inv i).symm.trans ((congrArg code h).trans (inv j)))
  have bij : Function.Bijective word := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    exact ⟨inj, by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]; rfl⟩
  let diff := fun (x y : ℕ) => if x % 3 ≠ y % 3 then 1 else 0
  let d := fun (x y : ℕ) => diff (x/1) (y/1) + (diff (x/3) (y/3) + (diff (x/9) (y/9) +
    (diff (x/27) (y/27) + (diff (x/81) (y/81) + diff (x/243) (y/243)))))
  have sound (x y : Fin 729) : dist 6 3 (word x) (word y) = d x.val y.val := by
    simp only [dist, Finset.card_filter, Fin.sum_univ_succ, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero, ne_eq, Fin.ext_iff]
    rfl
  have ok : (List.range 729).all (fun x => vals.any (fun y => Nat.ble (d x y.val) 1)) = true := by
    unfold vals d diff
    decide +kernel
  have hn : vals.Nodup := by
    unfold vals
    decide +kernel
  refine ⟨(vals.map word).toFinset, ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup (hn.map inj), List.length_map]
    rfl
  · intro w
    obtain ⟨x,rfl⟩ := bij.2 w
    obtain ⟨y,hy,hd⟩ := List.any_eq_true.mp
      (List.all_eq_true.mp ok x.val (List.mem_range.mpr x.isLt))
    refine ⟨word y, List.mem_toFinset.mpr (List.mem_map.mpr ⟨y,hy,rfl⟩), ?_⟩
    rw [sound]
    exact Nat.ble_eq.mp hd
