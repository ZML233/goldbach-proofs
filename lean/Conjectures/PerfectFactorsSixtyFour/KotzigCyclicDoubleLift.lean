import Mathlib
open scoped Fin.NatCast

theorem Conjectures.PerfectFactorsSixtyFour.KotzigCyclicDoubleLift : (by
  classical
  exact (
  ∀ (d : Nat) (hd : 2 ≤ d),
  let V := Fin (2*d+2)
  let I := Option (Bool × Fin d)
  let good := fun (m : I → V → V) =>
    (∀ i x, m i (m i x) = x ∧ m i x ≠ x) ∧
    (∀ x y : V, x ≠ y → ∃ i, m i x = y ∧ ∀ j, m j x = y → i = j) ∧
    (∀ i j, i ≠ j → ∀ c : V → Bool, (∀ x, c (m i x) = c x) → (∀ x, c (m j x) = c x) → ∀ x y, c x = c y)
  ∀ m : I → V → V,
  (∀ i x, m i (m i x) = x ∧ m i x ≠ x) →
  ∀ (t : V → V), (∀ x y, t x = t y → x = y) → (∀ y, ∃ x, t x = y) →
  (∀ x, t (m none x) = m none (t x)) →
  (∀ b (i : Fin d) x, t (m (some (b,i)) x) = m (some (b, ⟨(i.val+1) % d, Nat.mod_lt _ (by omega)⟩)) (t x)) →
  let C := fun (i j : I) => ∀ c : V → Bool, (∀ x, c (m i x) = c x) → (∀ x, c (m j x) = c x) → ∀ x y, c x = c y
  let e : Fin d := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hd⟩
  (∀ b, C none (some (b,e))) →
  (∀ b i, i ≠ e → C (some (b,e)) (some (b,i))) →
  (∀ i, C (some (false,e)) (some (true,i))) → good m)) := by
  classical
  intro d hd V I good m hm t _ ts h0 ht C e hbase hsame hcross
  let _ : NeZero d := ⟨by omega⟩
  have step (b : Bool) (i : Fin d) (x : V) :
      t (m (some (b,i)) x) = m (some (b,i+1)) (t x) := by
    have h1 : (1 : Fin d).val = 1 := by
      change 1 % d = 1
      exact Nat.mod_eq_of_lt hd
    rw [ht]
    have hs : (⟨(i.val+1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = i+1 :=
      Fin.ext (by rw [Fin.val_add, h1])
    rw [hs]
  have orbit (P : Fin d → Prop) (base : P e) (succ : ∀ i, P i → P (i+1)) : ∀ i, P i := by
    have hc : ∀ n : ℕ, P (n : Fin d) := by
      intro n
      induction n with
      | zero => exact base
      | succ n ih => rw [Nat.cast_succ]; exact succ _ ih
    intro i
    simpa only [Fin.cast_val_eq_self] using hc i.val
  have adv (i j a b : I) (ha : ∀ x, t (m i x) = m a (t x))
      (hb : ∀ x, t (m j x) = m b (t x)) (h : C i j) : C a b := by
    intro c ca cb x y
    obtain ⟨u, rfl⟩ := ts x
    obtain ⟨v, rfl⟩ := ts y
    exact h (fun z => c (t z)) (fun z => by rw [ha, ca]) (fun z => by rw [hb, cb]) u v
  have flip {i j : I} (h : C i j) : C j i := fun c a b => h c b a
  have anc (b : Bool) : ∀ i, C none (some (b,i)) :=
    orbit _ (hbase b) (fun i hi => adv _ _ _ _ h0 (step b i) hi)
  have same (b : Bool) : ∀ i j, i ≠ j → C (some (b,i)) (some (b,j)) := by
    refine orbit (fun i => ∀ j, i ≠ j → C (some (b,i)) (some (b,j))) ?_ ?_
    · exact fun j hj => hsame b j (Ne.symm hj)
    · intro i ih j hne
      have h : i ≠ j-1 := by
        intro h
        exact hne (by rw [h, sub_add_cancel])
      simpa only [sub_add_cancel] using adv _ _ _ _ (step b i) (step b (j-1)) (ih _ h)
  have cross : ∀ i j, C (some (false,i)) (some (true,j)) := by
    refine orbit (fun i => ∀ j, C (some (false,i)) (some (true,j))) ?_ ?_
    · exact hcross
    · intro i ih j
      simpa only [sub_add_cancel] using adv _ _ _ _ (step false i) (step true (j-1)) (ih _)
  have allC : ∀ i j, i ≠ j → C i j := by
    rintro (_|⟨b,i⟩) (_|⟨a,j⟩) hij
    · exact (hij rfl).elim
    · exact anc a j
    · exact flip (anc b i)
    · cases b <;> cases a
      · exact same false i j (fun h => hij (by rw [h]))
      · exact cross i j
      · exact flip (cross j i)
      · exact same true i j (fun h => hij (by rw [h]))
  refine ⟨hm, ?_, allC⟩
  intro x y hxy
  -- An edge common to two different rows would be a separate component.
  have disj : Function.Injective (fun i => m i x) := by
    intro i j he
    change m i x = m j x at he
    by_contra hij
    let col : V → Bool := fun z => decide (z = x ∨ z = m i x)
    have stable (k : I) (hk : m k x = m i x) : ∀ z, col (m k z) = col z := by
      intro z
      have hf (w : V) : m k z = w ↔ z = m k w := by
        constructor
        · rintro rfl
          exact (hm k z).1.symm
        · rintro rfl
          exact (hm k w).1
      simp only [col, ← hk, hf x, hf (m k x), (hm k x).1, or_comm]
    have hcov : Function.Surjective (fun b : Bool => if b then x else m i x) := by
      intro z
      have hz := allC i j hij col (stable i rfl) (stable j he.symm) z x
      simp [col] at hz
      rcases hz with h | h
      · exact ⟨true, h.symm⟩
      · exact ⟨false, h.symm⟩
    have hcard := Fintype.card_le_of_surjective _ hcov
    simp only [V, Fintype.card_fin, Fintype.card_bool] at hcard
    omega
  -- At x the rows therefore enumerate the other vertices without repetition.
  let f : I → {z : V // z ≠ x} := fun i => ⟨m i x, (hm i x).2⟩
  have fi : Function.Injective f := fun _ _ h => disj (congrArg Subtype.val h)
  have fs : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card f).mpr
    refine ⟨fi, ?_⟩
    rw [show Fintype.card {z : V // z ≠ x} = Fintype.card V - Fintype.card {z : V // z = x} from
      Fintype.card_subtype_compl (fun z : V => z = x)]
    simp [I, V]
  obtain ⟨i, hi⟩ := fs.2 ⟨y, hxy.symm⟩
  have hiy : m i x = y := congrArg Subtype.val hi
  exact ⟨i, hiy, fun j hj => disj (hiy.trans hj.symm)⟩
