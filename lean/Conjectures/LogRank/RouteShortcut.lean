import Mathlib
private def cutAdd {t : ℕ} {P : Finset (Fin t)} {x : Fin t} (hx : x ∈ P) :
    Option ↥(P.erase x) ≃ ↥P where
  toFun
    | none => ⟨x,hx⟩
    | some a => ⟨a.val,(Finset.mem_erase.mp a.property).2⟩
  invFun b := if h : b.val = x then none else some ⟨b.val,Finset.mem_erase.mpr ⟨h,b.property⟩⟩
  left_inv := by
    intro a
    cases a with
    | none => simp
    | some a => simp [(Finset.mem_erase.mp a.property).1]
  right_inv := by
    intro b
    by_cases h : b.val = x
    · simp [h, Subtype.ext_iff]
    · simp [h]

private theorem joinCut {t : ℕ} {P N : Finset (Fin t)} {x y : Fin t}
    (hx : x ∈ P) (hy : y ∈ N) (f : ↥(P.erase x) ≃ ↥(N.erase y)) :
    ∃ g : ↥P ≃ ↥N, ∀ S : Finset (Fin t),
      (Finset.univ.filter fun i : ↥P => i.val ∉ S ∧ (g i).val ∈ S).card =
      (Finset.univ.filter fun i : ↥(P.erase x) => i.val ∉ S ∧ (f i).val ∈ S).card +
      (if x ∉ S ∧ y ∈ S then 1 else 0) := by
  let g := (cutAdd hx).symm.trans ((Equiv.optionCongr f).trans (cutAdd hy))
  refine ⟨g,fun S => ?_⟩
  have eg (a) : g (cutAdd hx a) = cutAdd hy (Option.map f a) := by simp [g]
  rw [Finset.card_filter, Finset.card_filter, ← Equiv.sum_comp (cutAdd hx), Fintype.sum_option]
  simp only [eg, Option.map_none, Option.map_some]
  exact Nat.add_comm _ _
private theorem pick {t e : ℕ} (B : Finset (Fin e)) (s r : Fin e → Fin t) (x : Fin t)
    (h : (0:ℤ) < (B.filter fun i => s i = x).card - ((B.filter fun i => r i = x).card:ℤ)) :
    ∃ a ∈ B, s a = x ∧ r a ≠ x := by
  by_contra! hn
  have hs : (B.filter fun i => s i = x) ⊆ (B.filter fun i => r i = x) := by
    intro i hi
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨a,hn i a b⟩
  have := Finset.card_le_card hs
  omega

private theorem pick2 {t e : ℕ} (B : Finset (Fin e)) (s r : Fin e → Fin t) (x : Fin t)
    (a : Fin e) (ha : a ∈ B) (hr : r a = x) (hs : s a ≠ x)
    (h : (0:ℤ) ≤ (B.filter fun i => s i = x).card - ((B.filter fun i => r i = x).card:ℤ)) :
    ∃ b ∈ B.erase a, s b = x := by
  have hp : 0 < (B.filter fun i => r i = x).card :=
    Finset.card_pos.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,hr⟩⟩
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < (B.filter fun i => s i = x).card by omega)
  obtain ⟨hm,he⟩ := Finset.mem_filter.mp hb
  exact ⟨b,Finset.mem_erase.mpr ⟨fun hba => hs (hba ▸ he),hm⟩,he⟩
private theorem balanceCard {t e : ℕ} (B : Finset (Fin e)) (s r : Fin e → Fin t) (P N : Finset (Fin t)) (h : ∀ k : Fin t, ((B.filter fun a => s a = k).card : ℤ) - ((B.filter fun a => r a = k).card : ℤ) = (if k ∈ P then (1:ℤ) else 0) - (if k ∈ N then (1:ℤ) else 0)) : P.card = N.card := by
  have cnt (u : Fin e → Fin t) :
      (∑ k : Fin t, ((B.filter fun i => u i = k).card : ℤ)) = B.card := by
    simpa using (Finset.sum_fiberwise_of_maps_to (s:=B) (t:=Finset.univ)
      (g:=u) (fun _ _ => Finset.mem_univ _) (fun _ => (1:ℤ)))
  have val (A : Finset (Fin t)) : (∑ k : Fin t, if k ∈ A then (1:ℤ) else 0) = A.card := by
    rw [← Finset.sum_filter]
    simp
  have u := Finset.sum_congr (show (Finset.univ : Finset (Fin t)) = Finset.univ from rfl) (fun k _ => h k)
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,cnt,cnt,val,val] at u
  omega
private theorem cnt {e : ℕ} (B : Finset (Fin e)) (a : Fin e) (ha : a ∈ B)
    (p : Fin e → Prop) [DecidablePred p] :
    (B.filter p).card = ((B.erase a).filter p).card + (if p a then 1 else 0) := by
  simp only [Finset.card_filter]
  exact (Finset.sum_erase_add _ _ ha).symm

set_option maxHeartbeats 1800000 in
private theorem solveCut {t e : ℕ} (B : Finset (Fin e)) :
    ∀ (s r : Fin e → Fin t) (P N : Finset (Fin t)),
      Disjoint P N → (∀ k : Fin t, ((B.filter fun a => s a = k).card : ℤ) -
        ((B.filter fun a => r a = k).card : ℤ) =
        (if k ∈ P then (1:ℤ) else 0) - (if k ∈ N then (1:ℤ) else 0)) →
      ∃ f : ↥P ≃ ↥N, ∀ S : Finset (Fin t),
        (Finset.univ.filter fun i : ↥P => i.val ∉ S ∧ (f i).val ∈ S).card ≤
        (B.filter fun a => s a ∉ S ∧ r a ∈ S).card := by
  classical
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    intro s r P N hd h
    by_cases hp : P = ∅
    · have hn := balanceCard B s r P N h
      subst P
      have he : N = ∅ := Finset.card_eq_zero.mp (by simpa using hn.symm)
      subst N
      exact ⟨Equiv.refl _, fun S => by simp⟩
    · obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr hp
      have hn := Finset.disjoint_left.mp hd hx
      obtain ⟨a,ha,hs,hr⟩ := pick B s r x (by rw [h]; simp [hx,hn])
      have less := Finset.erase_ssubset ha
      by_cases hy : r a ∈ N
      · obtain ⟨f,hf⟩ := ih _ less s r (P.erase x) (N.erase (r a)) (hd.mono (Finset.erase_subset ..) (Finset.erase_subset ..)) (by
          intro k
          have hh := h k
          rw [cnt B a ha, cnt B a ha, hs] at hh
          by_cases hxk : x = k
          · subst k
            simp [hx,hn,hr] at hh ⊢
            omega
          by_cases hyk : r a = k
          · subst k
            simp [hy,hxk,Ne.symm hxk] at hh ⊢
            omega
          simp [hxk,hyk,Ne.symm hxk,Ne.symm hyk] at hh ⊢
          omega)
        obtain ⟨g,hg⟩ := joinCut hx hy f
        refine ⟨g, fun S => ?_⟩
        rw [hg, cnt B a ha, hs]
        exact Nat.add_le_add_right (hf S) _
      obtain ⟨b,hb,hbs⟩ := pick2 B s r (r a) a ha rfl (by rw [hs]; exact hr.symm) (by
        rw [h]; simp [hy];split <;> omega)
      let s' := Function.update s b x
      have ce (p : Fin t → Fin e → Prop) [∀ z i, Decidable (p z i)] :
          ((B.erase a).filter fun i => p (s' i) i).card =
            (((B.erase a).erase b).filter fun i => p (s i) i).card + (if p x b then 1 else 0) := by
        rw [cnt _ b hb]
        have he : (((B.erase a).erase b).filter fun i => p (s' i) i) =
            (((B.erase a).erase b).filter fun i => p (s i) i) := by
          apply Finset.filter_congr
          intro i hi
          simp [s', (Finset.mem_erase.mp hi).1]
        rw [he]
        simp [s']
      obtain ⟨f,hf⟩ := ih _ less s' r P N hd (by
        intro k
        have hh := h k
        rw [cnt B a ha, cnt B a ha, cnt _ b hb, hs, hbs] at hh
        rw [ce (fun z _ => z = k)]
        omega)
      refine ⟨f, fun S => (hf S).trans ?_⟩
      rw [ce (fun z i => z ∉ S ∧ r i ∈ S), cnt B a ha, cnt _ b hb, hs,hbs]
      by_cases h1 : x ∈ S <;> by_cases h2 : r a ∈ S <;> by_cases h3 : r b ∈ S <;> simp [h1,h2,h3] <;> omega


theorem Conjectures.LogRank.RouteShortcut : (by
  classical
  exact
    ∀ (t e : ℕ) (neg : Fin t → Bool) (s r : Fin e → Fin t),
      (∀ k : Fin t, ((Finset.univ.filter fun a => s a = k).card : ℤ) -
        ((Finset.univ.filter fun a => r a = k).card : ℤ) = (if neg k then -1 else 1)) →
      let P := Finset.univ.filter fun i => neg i = false
      let N := Finset.univ.filter fun i => neg i = true
      ∃ f : ↥P ≃ ↥N, ∀ S : Finset (Fin t),
        (Finset.univ.filter fun i : ↥P => i.val ∉ S ∧ (f i).val ∈ S).card ≤
        (Finset.univ.filter fun a => s a ∉ S ∧ r a ∈ S).card) := by
  intro t e neg s r h P N
  apply solveCut Finset.univ s r P N
  · refine Finset.disjoint_left.mpr ?_
    intro i hi hj
    simp [P,N] at hi hj
    simp [hi] at hj
  intro k
  rw [h]
  unfold P N
  cases hk : neg k <;> simp [hk]
