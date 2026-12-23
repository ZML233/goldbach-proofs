import Conjectures.AbelianCayleyHamilton.ProductAndQuotientEngine

/-! Partial result for Stong's Cartesian product theorem.
`reduction` : the full theorem follows from the single-cycle case `CycleCase`.
`le_two_mul` : the theorem holds unconditionally when `s ≤ 2 * r`. -/

open SimpleGraph
namespace HamDecomp.Stong

lemma self_inv {W : Type} (p : Equiv.Perm W) (x : W) : p (p⁻¹ x) = x := by
  rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]

lemma inv_self {W : Type} (p : Equiv.Perm W) (x : W) : p⁻¹ (p x) = x := by
  rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply]

lemma transport {W W' : Type} {G : SimpleGraph W} {G' : SimpleGraph W'} {k : ℕ} (e : W ≃ W')
    (h : ∀ a b, G.Adj a b ↔ G'.Adj (e a) (e b)) (hd : PermDecomp G k) : PermDecomp G' k := by
  obtain ⟨π, hc, ha, hdis, hcov⟩ := hd
  have hz : ∀ i (z : ℤ) x, ((e.permCongr (π i)) ^ z) x = e ((π i ^ z) (e.symm x)) := by
    intro i z x
    let F : Equiv.Perm W →* Equiv.Perm W' := MonoidHom.mk' (fun p => e.permCongr p) (by
      intro a b; ext y; simp [Equiv.permCongr_apply])
    have h2 := congrArg (fun p : Equiv.Perm W' => p x) (map_zpow F (π i) z)
    exact h2.symm
  refine ⟨fun i => e.permCongr (π i), ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨⟨fun _ _ => Set.mem_univ _, (e.permCongr (π i)).injective.injOn, ?_⟩, ?_⟩
    · intro y _
      obtain ⟨z, hz⟩ := (e.permCongr (π i)).surjective y
      exact ⟨z, Set.mem_univ _, hz⟩
    · intro a _ b _
      obtain ⟨z, hz'⟩ := (hc i).2 (Set.mem_univ (e.symm a)) (Set.mem_univ (e.symm b))
      exact ⟨z, by rw [hz, hz', Equiv.apply_symm_apply]⟩
  · intro i x
    have := (h _ _).1 (ha i (e.symm x))
    simpa [Equiv.permCongr_apply] using this
  · intro i j hij x
    have := hdis i j hij (e.symm x)
    constructor
    · intro hh
      exact this.1 (e.injective (by simpa [Equiv.permCongr_apply] using hh))
    · intro hh
      refine this.2 (e.injective ?_)
      have h1 := hz i (-1) x
      rw [zpow_neg_one, zpow_neg_one] at h1
      rw [← h1, ← hh, Equiv.permCongr_apply]
  · intro d hd
    induction d using Sym2.ind with
    | _ a b =>
      have hab : G.Adj (e.symm a) (e.symm b) := (h _ _).2 (by simpa using hd)
      obtain ⟨i, x, hx⟩ := hcov s(e.symm a, e.symm b) hab
      refine ⟨i, e x, ?_⟩
      have := congrArg (Sym2.map e) hx
      simpa [Equiv.permCongr_apply] using this

lemma glue {W : Type} (G : SimpleGraph W) {r : ℕ} (K : Fin r → SimpleGraph W) (n : Fin r → ℕ)
    (hd : ∀ i, PermDecomp (K i) (n i)) (hle : ∀ i x y, (K i).Adj x y → G.Adj x y)
    (dis : ∀ i j x y, (K i).Adj x y → (K j).Adj x y → i = j)
    (cov : ∀ x y, G.Adj x y → ∃ i, (K i).Adj x y) : PermDecomp G (∑ i, n i) := by
  choose π hc ha hdis hcov using hd
  let E := (finSigmaFinEquiv (n := n)).symm
  refine ⟨fun k => π (E k).1 (E k).2, fun k => hc _ _, fun k x => hle _ _ _ (ha _ _ x), ?_, ?_⟩
  · intro k l hkl x
    have hne : E k ≠ E l := fun h => hkl (E.injective h)
    change π (E l).1 (E l).2 x ≠ π (E k).1 (E k).2 x ∧
      π (E l).1 (E l).2 x ≠ (π (E k).1 (E k).2)⁻¹ x
    generalize E k = p at hne ⊢
    generalize E l = q at hne ⊢
    obtain ⟨i, a⟩ := p
    obtain ⟨j, b⟩ := q
    by_cases hij : i = j
    · subst hij
      exact hdis i a b (fun h => hne (by rw [h])) x
    · constructor
      · intro h
        have h1 := ha i a x
        have h2 := ha j b x
        dsimp only at h
        rw [h] at h2
        exact hij (dis i j _ _ h1 h2)
      · intro h
        have h1 := ha i a ((π i a)⁻¹ x)
        have h2 := ha j b x
        dsimp only at h
        rw [self_inv] at h1
        rw [h] at h2
        exact hij (dis i j _ _ h1.symm h2)
  · intro d hd
    induction d using Sym2.ind with
    | _ x y =>
      obtain ⟨i, hi⟩ := cov x y hd
      obtain ⟨a, z, hz⟩ := hcov i s(x, y) hi
      refine ⟨E.symm ⟨i, a⟩, z, ?_⟩
      change s(x, y) = s(z, π (E (E.symm ⟨i, a⟩)).1 (E (E.symm ⟨i, a⟩)).2 z)
      rw [Equiv.apply_symm_apply]
      exact hz

/-- the graph spanned by the permutations `π j` with `P j` -/
def span {V : Type} {s : ℕ} (π : Fin s → Equiv.Perm V) (P : Fin s → Prop) : SimpleGraph V :=
  SimpleGraph.fromRel (fun a b => ∃ j, P j ∧ b = π j a)

section
variable {V : Type} {G : SimpleGraph V} {s : ℕ} {π : Fin s → Equiv.Perm V}

lemma span_adj (ha : ∀ i x, G.Adj x (π i x)) (P : Fin s → Prop) (x y : V) :
    (span π P).Adj x y ↔ ∃ j, P j ∧ (y = π j x ∨ x = π j y) := by
  unfold span
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, ⟨j, hj, h⟩ | ⟨j, hj, h⟩⟩
    · exact ⟨j, hj, Or.inl h⟩
    · exact ⟨j, hj, Or.inr h⟩
  · rintro ⟨j, hj, h | h⟩
    · exact ⟨by rw [h]; exact (ha j x).ne, Or.inl ⟨j, hj, h⟩⟩
    · exact ⟨by rw [h]; exact (ha j y).ne', Or.inr ⟨j, hj, h⟩⟩

lemma span_le (ha : ∀ i x, G.Adj x (π i x)) (P : Fin s → Prop) (x y : V)
    (h : (span π P).Adj x y) : G.Adj x y := by
  obtain ⟨j, _, h | h⟩ := (span_adj ha P x y).1 h
  · rw [h]; exact ha j x
  · rw [h]; exact (ha j y).symm

lemma same_index (hdis : ∀ i j, (i ≠ j → ∀ x, π j x ≠ π i x ∧ π j x ≠ (π i)⁻¹ x)) {i j : Fin s}
    {x y : V} (h1 : y = π i x ∨ x = π i y) (h2 : y = π j x ∨ x = π j y) : i = j := by
  by_contra hij
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact (hdis i j hij x).1 (h2.symm.trans h1)
  · exact (hdis i j hij y).2 (by rw [← h2, h1, inv_self])
  · exact (hdis i j hij x).2 (by rw [← h2, h1, inv_self])
  · exact (hdis i j hij y).1 (h2.symm.trans h1)

lemma span_decomp (hc : ∀ i, (π i).IsCycleOn (Set.univ : Set V)) (ha : ∀ i x, G.Adj x (π i x))
    (hdis : ∀ i j, (i ≠ j → ∀ x, π j x ≠ π i x ∧ π j x ≠ (π i)⁻¹ x))
    (P : Fin s → Prop) {t : ℕ} (E : Fin t ≃ {j // P j}) : PermDecomp (span π P) t := by
  refine ⟨fun k => π (E k).1, fun k => hc _, ?_, ?_, ?_⟩
  · intro k x
    exact (span_adj ha P _ _).2 ⟨_, (E k).2, Or.inl rfl⟩
  · intro k l hkl x
    exact hdis _ _ (fun h => hkl (E.injective (Subtype.ext h))) x
  · intro d hd
    induction d using Sym2.ind with
    | _ x y =>
      obtain ⟨j, hj, h | h⟩ := (span_adj ha P x y).1 hd
      · exact ⟨E.symm ⟨j, hj⟩, x, by simp [h]⟩
      · refine ⟨E.symm ⟨j, hj⟩, y, ?_⟩
        rw [Sym2.eq_swap]
        simp [← h]

end

/-- a cyclic permutation of a finite type is a rotation -/
lemma rotate {V : Type} [Fintype V] (p : Equiv.Perm V) (hp : p.IsCycleOn (Set.univ : Set V))
    {m : ℕ} (hm : Fintype.card V = m + 2) :
    ∃ e : Fin (m + 2) ≃ V, ∀ i, e (i + 1) = p (e i) := by
  classical
  have hne : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨x⟩ := hne
  have hp' : p.IsCycleOn ((Finset.univ : Finset V) : Set V) := by simpa using hp
  have key : ∀ a b : ℕ, (p ^ a) x = (p ^ b) x ↔ a ≡ b [MOD m + 2] := by
    intro a b
    have := hp'.pow_apply_eq_pow_apply (Finset.mem_univ x) (m := a) (n := b)
    rwa [Finset.card_univ, hm] at this
  let f : Fin (m + 2) → V := fun i => (p ^ i.val) x
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp [hm]⟩
    intro a b hab
    have := (key _ _).1 hab
    exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt this a.isLt b.isLt)
  refine ⟨Equiv.ofBijective f hf, ?_⟩
  intro i
  change (p ^ (i + 1).val) x = p ((p ^ i.val) x)
  rw [← Equiv.Perm.mul_apply, ← pow_succ', key, Fin.val_add]
  simpa using Nat.mod_modEq (i.val + 1) (m + 2)

lemma rotate_adj {V : Type} {m : ℕ} (p : Equiv.Perm V) (e : Fin (m + 2) ≃ V)
    (he : ∀ i, e (i + 1) = p (e i)) (a b : Fin (m + 2)) :
    (cycleGraph (m + 2)).Adj a b ↔ (e b = p (e a) ∨ e a = p (e b)) := by
  rw [cycleGraph_adj, ← he, ← he, e.injective.eq_iff, e.injective.eq_iff]
  constructor
  · rintro (h | h)
    · right; rw [← h]; abel
    · left; rw [← h]; abel
  · rintro (h | h)
    · right; rw [h]; abel
    · left; rw [h]; abel

/-- the case of a single cycle, which is what remains of Stong's theorem -/
def CycleCase (C : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ (m t : ℕ) (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V), 3 ≤ m → 1 ≤ t →
    HasHamiltonDecomp H t → C m t (Fintype.card V) →
    HasHamiltonDecomp (boxProd (cycleGraph m) H) (t + 1)

lemma card_ge {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    (h : HasHamiltonDecomp G k) : 3 ≤ Fintype.card V := by
  obtain ⟨u, c, hc, _⟩ := h
  have := (hc ⟨0, hk⟩).isCycle.three_le_length
  rwa [(hc ⟨0, hk⟩).length_eq] at this

lemma degree_bound {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {s : ℕ}
    (h3 : 3 ≤ Fintype.card V) (h : PermDecomp G s) : 2 * s + 1 ≤ Fintype.card V := by
  obtain ⟨π, hc, ha, hdis, _⟩ := h
  have hne : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨x⟩ := hne
  have hsq : ∀ i, π i x ≠ (π i)⁻¹ x := by
    intro i h
    have hp' : (π i).IsCycleOn ((Finset.univ : Finset V) : Set V) := by simpa using hc i
    have h2 : ((π i) ^ 2) x = x := by
      rw [pow_two, Equiv.Perm.mul_apply, h, self_inv]
    have := (hp'.pow_apply_eq (Finset.mem_univ x)).1 h2
    rw [Finset.card_univ] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  let f : Option (Fin s × Bool) → V := fun o => match o with
    | none => x
    | some (i, true) => π i x
    | some (i, false) => (π i)⁻¹ x
  have hx : ∀ i, (π i)⁻¹ x ≠ x := by
    intro i h
    have := ha i ((π i)⁻¹ x)
    rw [self_inv, h] at this
    exact this.ne rfl
  have hinv : ∀ i j, (π i)⁻¹ x = (π j)⁻¹ x → i = j := by
    intro i j h
    by_contra hij
    refine (hdis i j hij ((π i)⁻¹ x)).1 ?_
    rw [self_inv, h, self_inv]
  have hf : Function.Injective f := by
    rintro (_ | ⟨i, _ | _⟩) (_ | ⟨j, _ | _⟩) h
    · rfl
    · exact absurd h.symm (hx j)
    · exact absurd h (ha j x).ne
    · exact absurd h (hx i)
    · rw [hinv i j h]
    · by_cases hij : i = j
      · subst hij; exact absurd h.symm (hsq i)
      · exact absurd h.symm (hdis i j hij x).2
    · exact absurd h.symm (ha i x).ne
    · by_cases hij : i = j
      · subst hij; exact absurd h (hsq i)
      · exact absurd h (hdis j i (Ne.symm hij) x).2
    · by_cases hij : i = j
      · rw [hij]
      · exact absurd h.symm (hdis i j hij x).1
  have := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at this
  omega

theorem assemble (C : ℕ → ℕ → ℕ → Prop) (hC : CycleCase C)
    {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (r s : ℕ) (hr : 1 ≤ r) (hrs : r ≤ s)
    (h₁ : HasHamiltonDecomp G₁ r) (h₂ : HasHamiltonDecomp G₂ s)
    (hside : ∀ t, 1 ≤ t → t ≤ (s + r - 1) / r → C (Fintype.card V₁) t (Fintype.card V₂)) :
    HasHamiltonDecomp (boxProd G₁ G₂) (r + s) := by
  classical
  have c1 := card_ge hr h₁
  have c2 := card_ge (hr.trans hrs) h₂
  have c12 : 3 ≤ Fintype.card (V₁ × V₂) := by
    rw [Fintype.card_prod]; nlinarith
  obtain ⟨π, pc, pa, pd, pcov⟩ := (perm_iff G₁ r c1).1 h₁
  obtain ⟨ρ, qc, qa, qd, qcov⟩ := (perm_iff G₂ s c2).1 h₂
  let b : Fin s → Fin r := fun j => ⟨j.val % r, Nat.mod_lt _ hr⟩
  let t : Fin r → ℕ := fun i => Fintype.card {j // b j = i}
  have tpos : ∀ i, 1 ≤ t i := by
    intro i
    refine Fintype.card_pos_iff.2 ⟨⟨⟨i.val, i.isLt.trans_le hrs⟩, ?_⟩⟩
    exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have tle : ∀ i, t i ≤ (s + r - 1) / r := by
    intro i
    have hb : ∀ j : {j // b j = i}, j.1.val / r < (s + r - 1) / r := by
      intro j
      have hj := j.1.isLt
      rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hr, Nat.add_mul, one_mul]
      have := Nat.div_mul_le_self j.1.val r
      omega
    have hinj : Function.Injective
        (fun j : {j // b j = i} => (⟨j.1.val / r, hb j⟩ : Fin ((s + r - 1) / r))) := by
      intro j k hjk
      have h1 : j.1.val / r = k.1.val / r := congrArg Fin.val hjk
      have h2 : j.1.val % r = k.1.val % r := congrArg Fin.val (j.2.trans k.2.symm)
      refine Subtype.ext (Fin.ext ?_)
      rw [← Nat.div_add_mod j.1.val r, ← Nat.div_add_mod k.1.val r, h1, h2]
    simpa using Fintype.card_le_of_injective _ hinj
  have tsum : ∑ i, (t i + 1) = r + s := by
    have h := Fintype.card_congr (Equiv.sigmaFiberEquiv b)
    rw [Fintype.card_sigma, Fintype.card_fin] at h
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    change (∑ i, Fintype.card {j // b j = i}) + r = r + s
    omega
  let H : Fin r → SimpleGraph V₂ := fun i => span ρ (fun j => b j = i)
  let K : Fin r → SimpleGraph (V₁ × V₂) := fun i => boxProd (span π (fun j => j = i)) (H i)
  have hK : ∀ i, PermDecomp (K i) (t i + 1) := by
    intro i
    have hH : HasHamiltonDecomp (H i) (t i) :=
      (perm_iff (H i) (t i) c2).2 (span_decomp qc qa qd _ (Fintype.equivFin _).symm)
    have hm := hC (Fintype.card V₁) (t i) V₂ (H i) c1 (tpos i) hH (hside _ (tpos i) (tle i))
    obtain ⟨m, hmm⟩ : ∃ m, Fintype.card V₁ = m + 2 := ⟨Fintype.card V₁ - 2, by omega⟩
    rw [hmm] at hm
    obtain ⟨e, he⟩ := rotate (π i) (pc i) hmm
    have hcard : 3 ≤ Fintype.card (Fin (m + 2) × V₂) := by
      rw [Fintype.card_prod, Fintype.card_fin]; nlinarith
    refine transport (e.prodCongr (Equiv.refl V₂)) ?_ ((perm_iff _ _ hcard).1 hm)
    rintro ⟨a, x⟩ ⟨a', y⟩
    simp only [K, boxProd_adj, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
      e.injective.eq_iff, rotate_adj (π i) e he, span_adj pa, exists_eq_left]
  have := glue (boxProd G₁ G₂) K (fun i => t i + 1) hK ?_ ?_ ?_
  · rw [tsum] at this
    exact (perm_iff _ _ c12).2 this
  · rintro i ⟨x, y⟩ ⟨x', y'⟩ h
    simp only [K, boxProd_adj] at h ⊢
    exact h.imp (And.imp_left (span_le pa _ _ _)) (And.imp_left (span_le qa _ _ _))
  · rintro i j ⟨x, y⟩ ⟨x', y'⟩ h h'
    simp only [K, H, boxProd_adj, span_adj pa, span_adj qa, exists_eq_left] at h h'
    rcases h with ⟨h, e1⟩ | ⟨⟨k, hk, h⟩, e1⟩ <;> rcases h' with ⟨h', e2⟩ | ⟨⟨l, hl, h'⟩, e2⟩
    · exact same_index pd h h'
    · subst e2
      rcases h with h | h
      · exact absurd h (pa i _).ne
      · exact absurd h (pa i _).ne
    · subst e1
      rcases h' with h' | h'
      · exact absurd h' (pa j _).ne
      · exact absurd h' (pa j _).ne
    · rw [← hk, ← hl, same_index qd h h']
  · rintro ⟨x, y⟩ ⟨x', y'⟩ h
    simp only [K, H, boxProd_adj, span_adj pa, span_adj qa, exists_eq_left] at h ⊢
    rcases h with ⟨h, e1⟩ | ⟨h, e1⟩
    · obtain ⟨i, z, hz⟩ := pcov s(x, x') h
      refine ⟨i, Or.inl ⟨?_, e1⟩⟩
      rcases Sym2.eq_iff.1 hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; rw [h1, h2]
      · right; rw [h1, h2]
    · obtain ⟨j, z, hz⟩ := qcov s(y, y') h
      refine ⟨b j, Or.inr ⟨⟨j, rfl, ?_⟩, e1⟩⟩
      rcases Sym2.eq_iff.1 hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; rw [h1, h2]
      · right; rw [h1, h2]

/-- Stong's theorem follows from the case where the first factor is a single cycle. -/
theorem reduction
    (hC : CycleCase (fun m t n => t ≤ 3 ∨ Even m ∨ 6 * t ≤ n + 3))
    (V₁ V₂ : Type) [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (r s : ℕ) (hr : 1 ≤ r) (hrs : r ≤ s)
    (h₁ : HasHamiltonDecomp G₁ r) (h₂ : HasHamiltonDecomp G₂ s)
    (h : s ≤ 3 * r ∨ 3 ≤ r ∨ Even (Fintype.card V₁) ∨
      6 * ((s + r - 1) / r) ≤ Fintype.card V₂ + 3) :
    HasHamiltonDecomp (boxProd G₁ G₂) (r + s) := by
  refine assemble _ hC G₁ G₂ r s hr hrs h₁ h₂ ?_
  intro t ht hle
  have hq := Nat.div_mul_le_self (s + r - 1) r
  rcases h with h | h | h | h
  · left
    have : (s + r - 1) / r < 4 := by
      rw [Nat.div_lt_iff_lt_mul hr]; omega
    omega
  · right; right
    have c2 := card_ge (hr.trans hrs) h₂
    have hd := degree_bound c2 ((perm_iff G₂ s c2).1 h₂)
    obtain ⟨q, hq'⟩ : ∃ q, (s + r - 1) / r = q + 1 := ⟨(s + r - 1) / r - 1, by omega⟩
    rw [hq'] at hq hle
    have : q * 3 ≤ q * r := Nat.mul_le_mul_left q h
    have : (q + 1) * r = q * r + r := by ring
    omega
  · exact Or.inr (Or.inl h)
  · right; right; omega

lemma cycleCase_two : CycleCase (fun _ t _ => t ≤ 2) := by
  intro m t V _ _ H hm ht hd h2
  have hcV := card_ge ht hd
  obtain rfl | rfl : t = 1 ∨ t = 2 := by omega
  · obtain ⟨π, pc, pa, pd, pcov⟩ := (perm_iff H 1 hcV).1 hd
    obtain ⟨n, hn⟩ : ∃ n, Fintype.card V = n + 2 := ⟨Fintype.card V - 2, by omega⟩
    obtain ⟨e, he⟩ := rotate (π 0) (pc 0) hn
    have hp := HamDecomp.plain m (n + 2) hm (by omega)
    have cA : 3 ≤ Fintype.card (Fin m × Fin (n + 2)) := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; nlinarith
    have cB : 3 ≤ Fintype.card (Fin m × V) := by
      rw [Fintype.card_prod, Fintype.card_fin]; nlinarith
    refine (perm_iff _ _ cB).2 (transport ((Equiv.refl (Fin m)).prodCongr e) ?_
      ((perm_iff _ _ cA).1 hp))
    have hH : ∀ x y, H.Adj x y ↔ (y = π 0 x ∨ x = π 0 y) := by
      intro x y
      constructor
      · intro h
        obtain ⟨i, z, hz⟩ := pcov s(x, y) h
        obtain rfl : i = 0 := Subsingleton.elim _ _
        rcases Sym2.eq_iff.1 hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; rw [h1, h2]
        · right; rw [h1, h2]
      · rintro (h | h)
        · rw [h]; exact pa 0 x
        · rw [h]; exact (pa 0 y).symm
    rintro ⟨a, x⟩ ⟨a', y⟩
    simp only [boxProd_adj, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
      e.injective.eq_iff, rotate_adj (π 0) e he, hH]
  · exact HamDecomp.fourToSix V H m hm hd

/-- Unconditional part: every block has at most two cycles. -/
theorem le_two_mul (V₁ V₂ : Type) [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (r s : ℕ) (hr : 1 ≤ r) (hrs : r ≤ s)
    (h₁ : HasHamiltonDecomp G₁ r) (h₂ : HasHamiltonDecomp G₂ s) (h : s ≤ 2 * r) :
    HasHamiltonDecomp (boxProd G₁ G₂) (r + s) := by
  refine assemble _ cycleCase_two G₁ G₂ r s hr hrs h₁ h₂ ?_
  intro t _ hle
  have : (s + r - 1) / r < 3 := by
    rw [Nat.div_lt_iff_lt_mul hr]; omega
  show t ≤ 2
  omega

end HamDecomp.Stong

/-- The frozen statement, conditional on the open single-cycle case `hC`. -/
theorem HamDecomp.Stong.frozen_of_cycleCase
    (hC : HamDecomp.Stong.CycleCase (fun m t n => t ≤ 3 ∨ Even m ∨ 6 * t ≤ n + 3)) : (by
  let HasHamiltonDecomp : ∀ {V : Type} [DecidableEq V], (SimpleGraph V → ℕ → Prop) :=
    fun {V} _ G k =>
      ∃ (u : Fin k → V) (c : ∀ i, G.Walk (u i) (u i)),
        (∀ i, (c i).IsHamiltonianCycle) ∧
        (∀ i j, (i ≠ j → ∀ e ∈ (c i).edges, e ∉ (c j).edges)) ∧
        (∀ e ∈ G.edgeSet, ∃ i, e ∈ (c i).edges)
  exact ∀ (V₁ V₂ : Type) [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (r s : ℕ),
    1 ≤ r → r ≤ s →
    HasHamiltonDecomp G₁ r → HasHamiltonDecomp G₂ s →
    (s ≤ 3 * r ∨ 3 ≤ r ∨ Even (Fintype.card V₁) ∨
      6 * ((s + r - 1) / r) ≤ Fintype.card V₂ + 3) →
    HasHamiltonDecomp (SimpleGraph.boxProd G₁ G₂) (r + s)) := by
  exact HamDecomp.Stong.reduction hC

