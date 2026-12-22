import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

private theorem autoKot : (by
  classical
  exact (
  ∀ (d : Nat) (hd : 2 ≤ d),
  let V := Fin (2*d+2)
  let I := Option (Bool × Fin d)
  let good := fun (m : I → V → V) =>
    (∀ i x, m i (m i x) = x ∧ m i x ≠ x) ∧
    (∀ x y : V, x ≠ y → ∃ i, m i x = y ∧ ∀ j, m j x = y → i = j) ∧
    (∀ i j, i ≠ j → ∀ c : V → Bool, (∀ x, c (m i x) = c x) → (∀ x, c (m j x) = c x) → ∀ x y, c x = c y)
  ∀ (m : I → V → V), (∀ i x, m i (m i x) = x ∧ m i x ≠ x) →
  let C := fun (i j : I) => ∀ c : V → Bool, (∀ x, c (m i x) = c x) → (∀ x, c (m j x) = c x) → ∀ x y, c x = c y
  ∀ R : I → I → Prop,
  (∀ i j, i ≠ j → ∃ a b, R a b ∧ ∃ t : V → V, (∀ x y, t x = t y → x = y) ∧ (∀ y, ∃ x, t x = y) ∧
    (∀ x, t (m i x) = m a (t x)) ∧ (∀ x, t (m j x) = m b (t x))) →
  (∀ a b, R a b → C a b) → good m)) := by
  classical
  intro d hd V I good m hm C R hr hc
  have conn (i j : I) (hne : i ≠ j) : C i j := by
    obtain ⟨a,b,hab,t,hti,hts,hi,hj⟩ := hr i j hne
    let e : V ≃ V := Equiv.ofBijective t ⟨fun _ _ => hti _ _, hts⟩
    intro c ci cj x y
    have he (x : V) : e.symm (t x) = x := e.symm_apply_apply x
    have ga (z : V) : c (e.symm (m a z)) = c (e.symm z) := by
      obtain ⟨w,rfl⟩ := hts z
      rw [← hi,he,he,ci]
    have gb (z : V) : c (e.symm (m b z)) = c (e.symm z) := by
      obtain ⟨w,rfl⟩ := hts z
      rw [← hj,he,he,cj]
    have eq := hc a b hab (fun w => c (e.symm w)) ga gb (t x) (t y)
    simpa only [he] using eq
  refine ⟨hm,?_,conn⟩
  intro x y h
  have inj : Function.Injective (fun i => m i x) := by
    intro i j eq
    change m i x = m j x at eq
    by_contra hn
    let c : V → Bool := fun z => decide (z=x ∨ z=m i x)
    have cp (k : I) (h : m i x = m k x) (z : V) : c (m k z) = c z := by
      simp only [c,h]
      have he : m k z = x ↔ z = m k x :=
        ⟨fun h' => by rw [← h', (hm _ _).1],fun h' => by rw [h',(hm _ _).1]⟩
      have hf : m k z = m k x ↔ z = x :=
        ⟨fun h' => by simpa only [(hm _ _).1] using congrArg (m k) h',congrArg (m k)⟩
      simp only [he,hf,or_comm]
    have all (z : V) : z = x ∨ z = m i x := by
      have h' := conn i j hn c (cp i rfl) (cp j eq) z x
      simpa [c] using h'
    have a := all ⟨0,by omega⟩
    have b := all ⟨1,by omega⟩
    have c' := all ⟨2,by omega⟩
    change Fin (2*d+2) at x
    rcases a with a|a <;> rcases b with b|b <;> rcases c' with h'|h' <;> grind
  let f : I → {z : V // z ≠ x} := fun i => ⟨m i x,(hm i x).2⟩
  have eqc : Fintype.card I = Fintype.card {z : V // z ≠ x} := by
    rw [Fintype.card_subtype_compl (fun z : V => z = x)]
    simp [I,V, Fintype.card_prod]
  have b := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun _ _ h => inj (congrArg Subtype.val h),eqc⟩
  obtain ⟨i,hi⟩ := b.2 ⟨y,Ne.symm h⟩
  have hiy : m i x = y := congrArg Subtype.val hi
  exact ⟨i,hiy,fun j hj => inj (hiy.trans hj.symm)⟩


theorem Conjectures.PerfectFactorsSixtyFour.KotzigGroupDoubleLift : (by
  classical
  exact (
  ∀ (d : Nat) (hd : 2 ≤ d),
  let V := Fin (2*d+2)
  let I := Option (Bool × Fin d)
  let good := fun (m : I → V → V) =>
    (∀ i x, m i (m i x) = x ∧ m i x ≠ x) ∧
    (∀ x y : V, x ≠ y → ∃ i, m i x = y ∧ ∀ j, m j x = y → i = j) ∧
    (∀ i j, i ≠ j → ∀ c : V → Bool, (∀ x, c (m i x) = c x) → (∀ x, c (m j x) = c x) → ∀ x y, c x = c y)
  ∀ (m : I → V → V) (mul : Fin d → Fin d → Fin d) (e : Fin d),
  (∀ a b c, mul (mul a b) c = mul a (mul b c)) →
  (∀ a, mul e a = a ∧ mul a e = a) → (∀ a, ∃ b, mul a b = e ∧ mul b a = e) →
  (∀ i x, m i (m i x) = x ∧ m i x ≠ x) →
  (∀ a, ∃ t : V → V, (∀ x y, t x = t y → x = y) ∧ (∀ y, ∃ x, t x = y) ∧
    (∀ x, t (m none x) = m none (t x)) ∧
    (∀ b i x, t (m (some (b,i)) x) = m (some (b,mul a i)) (t x))) →
  let C := fun (i j : I) => ∀ c : V → Bool, (∀ x, c (m i x) = c x) → (∀ x, c (m j x) = c x) → ∀ x y, c x = c y
  (∀ b, C none (some (b,e))) →
  (∀ b i, i ≠ e → C (some (b,e)) (some (b,i))) →
  (∀ i, C (some (false,e)) (some (true,i))) → good m)) := by
  classical
  intro d hd V I good m mul e hassoc h1 hinv hm hT C hnone hsame hcross
  have sym (i j : I) (h : C i j) : C j i := fun c hj hi => h c hi hj
  have cancel (i a j : Fin d) (hia : mul i a = e) (haj : mul a j = e) : i = j := by
    rw [← (h1 i).2, ← haj, ← hassoc, hia, (h1 j).1]
  apply autoKot d hd m hm C _ (fun _ _ hp => hp)
  intro i j hne
  cases i with
  | none =>
    cases j with
    | none => exact (hne rfl).elim
    | some y =>
      obtain ⟨b,j⟩ := y
      obtain ⟨a,_,ha⟩ := hinv j
      obtain ⟨t,ti,ts,tn,tt⟩ := hT a
      exact ⟨_,_,hnone b,t,ti,ts,tn,fun x => by rw [tt,ha]⟩
  | some x =>
    obtain ⟨b,i⟩ := x
    obtain ⟨a,hi,ha⟩ := hinv i
    obtain ⟨t,ti,ts,tn,tt⟩ := hT a
    cases j with
    | none => exact ⟨_,_,sym _ _ (hnone b),t,ti,ts,fun x => by rw [tt,ha],tn⟩
    | some y =>
      obtain ⟨c,j⟩ := y
      by_cases he : b = c
      · subst c
        have hn : mul a j ≠ e := fun h => hne (by rw [cancel i a j hi h])
        exact ⟨_,_,hsame b (mul a j) hn,t,ti,ts,fun x => by rw [tt,ha],tt b j⟩
      · cases b <;> cases c
        · exact (he rfl).elim
        · exact ⟨_,_,hcross (mul a j),t,ti,ts,fun x => by rw [tt,ha],tt true j⟩
        · obtain ⟨z,_,hz⟩ := hinv j
          obtain ⟨u,ui,us,_,uu⟩ := hT z
          exact ⟨_,_,sym _ _ (hcross (mul z i)),u,ui,us,uu true i,fun x => by rw [uu,hz]⟩
        · exact (he rfl).elim
