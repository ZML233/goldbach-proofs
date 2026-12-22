import Mathlib
import Conjectures.AbelianCayleyHamilton.ProductAndQuotientEngine
import Conjectures.AbelianCayleyHamilton.LosslessAssembly

namespace LexEquipartiteProof

open SimpleGraph Equiv

def lexProd {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    SimpleGraph (V₁ × V₂) where
  Adj p q := G₁.Adj p.1 q.1 ∨ (p.1 = q.1 ∧ G₂.Adj p.2 q.2)
  symm := ⟨fun _ _ h =>
    h.elim (fun h1 => Or.inl (G₁.adj_symm h1)) (fun ⟨he, h2⟩ => Or.inr ⟨he.symm, G₂.adj_symm h2⟩)⟩
  loopless := ⟨fun _ h =>
    h.elim G₁.irrefl (fun ⟨_, h2⟩ => G₂.irrefl h2)⟩

@[simp]
lemma lexProd_adj {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (p q : V₁ × V₂) :
    (lexProd G₁ G₂).Adj p q ↔ G₁.Adj p.1 q.1 ∨ (p.1 = q.1 ∧ G₂.Adj p.2 q.2) :=
  Iff.rfl

/-! ### Section 1: Infrastructure -/

lemma hd_zero_iff {V : Type} [DecidableEq V] (G : SimpleGraph V) :
    HamDecomp.HasHamiltonDecomp G 0 ↔ G = ⊥ := by
  constructor
  · rintro ⟨_, _, _, _, hcov⟩
    ext x y
    simp only [bot_adj, iff_false]
    intro hadj
    obtain ⟨i, _⟩ := hcov s(x, y) (G.mem_edgeSet.mpr hadj)
    exact Fin.elim0 i
  · rintro rfl
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, ?_⟩
    intro e he
    simp at he

lemma card_ge_three_of_hd {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k) (h : HamDecomp.HasHamiltonDecomp G k) :
    3 ≤ Fintype.card V := by
  obtain ⟨u, c, hc, _, _⟩ := h
  let i0 : Fin k := ⟨0, by omega⟩
  have hci := (Walk.isHamiltonianCycle_iff_isHamiltonian_tail_and_le_card.mp (hc i0)).2
  rwa [Nat.card_eq_fintype_card] at hci

lemma permDecomp_of_iso {V W : Type} [Nonempty V] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ} (h : HamDecomp.PermDecomp G k) :
    HamDecomp.PermDecomp H k := by
  obtain ⟨π, hcyc, hadj, hdis, hcov⟩ := h
  let π' : Fin k → Perm W := fun i => e.toEquiv.permCongr (π i)
  have hπ' (i : Fin k) (w : W) : π' i w = e (π i (e.symm w)) := rfl
  have hπ'_inv (i : Fin k) (w : W) : (π' i)⁻¹ w = e ((π i)⁻¹ (e.symm w)) := rfl
  obtain ⟨v0⟩ := ‹Nonempty V›
  refine ⟨π', ?_, ?_, ?_, ?_⟩
  · intro i
    apply HamDecomp.all_cycle (π' i) (e v0)
    intro w
    have hsc : (π i).SameCycle v0 (e.symm w) :=
      (hcyc i).2 (Set.mem_univ v0) (Set.mem_univ (e.symm w))
    obtain ⟨m, hm⟩ := hsc
    refine ⟨m, ?_⟩
    have hpow : ∀ (z : ℤ) (x : V), ((π' i) ^ z) (e x) = e (((π i) ^ z) x) := by
      intro z
      induction z using Int.induction_on with
      | zero => intro x; simp
      | succ n ih =>
        intro x
        rw [zpow_add_one, zpow_add_one, Perm.mul_apply, Perm.mul_apply,
          hπ', e.symm_apply_apply, ih]
      | pred n ih =>
        intro x
        rw [zpow_sub_one, zpow_sub_one, Perm.mul_apply, Perm.mul_apply,
          hπ'_inv, e.symm_apply_apply, ih]
    rw [hpow m v0, hm, e.apply_symm_apply]
  · intro i w
    rw [hπ']
    have := hadj i (e.symm w)
    rw [← e.map_adj_iff] at this
    simpa using this
  · intro i j hij w
    obtain ⟨h1, h2⟩ := hdis i j hij (e.symm w)
    constructor
    · intro heq
      rw [hπ', hπ'] at heq
      exact h1 (e.injective heq)
    · intro heq
      rw [hπ', hπ'_inv] at heq
      exact h2 (e.injective heq)
  · intro ed hed
    induction ed using Sym2.inductionOn with
    | _ w1 w2 =>
      have hadjH : H.Adj w1 w2 := H.mem_edgeSet.mp hed
      have hadjG : G.Adj (e.symm w1) (e.symm w2) := e.symm.map_adj_iff.mpr hadjH
      obtain ⟨i, x, hx⟩ := hcov s(e.symm w1, e.symm w2) (G.mem_edgeSet.mpr hadjG)
      refine ⟨i, e x, ?_⟩
      rw [hπ', e.symm_apply_apply]
      rcases Sym2.eq_iff.mp hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hw1 : w1 = e x := by simpa using congrArg e h1
        have hw2 : w2 = e (π i x) := by simpa using congrArg e h2
        rw [hw1, hw2]
      · have hw1 : w1 = e (π i x) := by simpa using congrArg e h1
        have hw2 : w2 = e x := by simpa using congrArg e h2
        rw [hw1, hw2, Sym2.eq_swap]

lemma hd_of_iso {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {k : ℕ}
    (h : HamDecomp.HasHamiltonDecomp G k) :
    HamDecomp.HasHamiltonDecomp H k := by
  by_cases hk : k = 0
  · subst hk
    rw [hd_zero_iff] at h ⊢
    subst h
    ext w1 w2
    simp only [bot_adj, iff_false]
    intro hadj
    exact e.symm.map_adj_iff.mpr hadj
  · have hk1 : 1 ≤ k := by omega
    have hcardV : 3 ≤ Fintype.card V := card_ge_three_of_hd hk1 h
    have hcardW : 3 ≤ Fintype.card W := by
      rwa [← Fintype.card_congr e.toEquiv]
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    rw [HamDecomp.perm_iff _ _ hcardW]
    exact permDecomp_of_iso e ((HamDecomp.perm_iff _ _ hcardV).mp h)

lemma hd_combine {V : Type} [DecidableEq V] {G H : SimpleGraph V} {k l : ℕ}
    (hd : ∀ x y, G.Adj x y → ¬ H.Adj x y)
    (hg : HamDecomp.HasHamiltonDecomp G k)
    (hh : HamDecomp.HasHamiltonDecomp H l) :
    HamDecomp.HasHamiltonDecomp (G ⊔ H) (k + l) := by
  apply CayleyAssembly.combine _ hg hh
  intro ed hedG hedH
  induction ed using Sym2.inductionOn with
  | _ x y =>
    exact hd x y (G.mem_edgeSet.mp hedG) (H.mem_edgeSet.mp hedH)

lemma hd_fin_sup {V : Type} [DecidableEq V] :
    ∀ {r : ℕ} {G : SimpleGraph V} (P : Fin r → SimpleGraph V) (k : Fin r → ℕ),
      (∀ x y, G.Adj x y ↔ ∃ i, (P i).Adj x y) →
      (∀ i j, i ≠ j → ∀ x y, (P i).Adj x y → ¬ (P j).Adj x y) →
      (∀ i, HamDecomp.HasHamiltonDecomp (P i) (k i)) →
      HamDecomp.HasHamiltonDecomp G (∑ i, k i)
  | 0, G, P, k, hcov, _, _ => by
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      rw [hd_zero_iff]
      ext x y
      simp only [bot_adj, iff_false]
      intro hadj
      obtain ⟨i, _⟩ := (hcov x y).mp hadj
      exact Fin.elim0 i
  | r + 1, G, P, k, hcov, hdis, hhd => by
      let G' : SimpleGraph V :=
        { Adj := fun x y => ∃ i : Fin r, (P i.castSucc).Adj x y
          symm := ⟨fun _ _ ⟨i, hi⟩ => ⟨i, (P i.castSucc).adj_symm hi⟩⟩
          loopless := ⟨fun _ ⟨i, hi⟩ => (P i.castSucc).irrefl hi⟩ }
      have ih := hd_fin_sup (G := G') (fun i => P i.castSucc) (fun i => k i.castSucc)
        (fun _ _ => Iff.rfl)
        (fun i j hij => hdis i.castSucc j.castSucc (fun h => hij (Fin.castSucc_inj.mp h)))
        (fun i => hhd i.castSucc)
      have hG_eq : G = G' ⊔ P (Fin.last r) := by
        ext x y
        rw [sup_adj, hcov]
        constructor
        · rintro ⟨i, hi⟩
          rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
          · exact Or.inl ⟨j, hi⟩
          · exact Or.inr hi
        · rintro (⟨j, hj⟩ | hlast)
          · exact ⟨j.castSucc, hj⟩
          · exact ⟨Fin.last r, hlast⟩
      rw [hG_eq, Fin.sum_univ_castSucc]
      refine hd_combine ?_ ih (hhd (Fin.last r))
      rintro x y ⟨i, hi⟩ hlast
      exact hdis i.castSucc (Fin.last r) (Fin.castSucc_ne_last i) x y hi hlast

def lexProdAssocIso {V₁ V₂ V₃ : Type*}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (G₃ : SimpleGraph V₃) :
    lexProd (lexProd G₁ G₂) G₃ ≃g lexProd G₁ (lexProd G₂ G₃) where
  toEquiv := Equiv.prodAssoc V₁ V₂ V₃
  map_rel_iff' := by
    rintro ⟨⟨a1, a2⟩, a3⟩ ⟨⟨b1, b2⟩, b3⟩
    simp only [Equiv.prodAssoc_apply, lexProd_adj, Prod.mk.injEq]
    tauto

def lexProdCongrIso {V₁ V₂ W₁ W₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e₁ : G₁ ≃g H₁) (e₂ : G₂ ≃g H₂) :
    lexProd G₁ G₂ ≃g lexProd H₁ H₂ where
  toEquiv := Equiv.prodCongr e₁.toEquiv e₂.toEquiv
  map_rel_iff' := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩
    simp [lexProd_adj, e₁.map_adj_iff, e₂.map_adj_iff, e₁.injective.eq_iff]

lemma lexProd_bot_bot (V₁ V₂ : Type*) :
    lexProd (⊥ : SimpleGraph V₁) (⊥ : SimpleGraph V₂) = ⊥ := by
  ext p q
  simp [lexProd_adj]

abbrev cycZMod (m : ℕ) : SimpleGraph (ZMod m) :=
  SimpleGraph.addCayley ({1, -1} : Set (ZMod m))

lemma cycZMod_adj {m : ℕ} (hm : 3 ≤ m) (x y : ZMod m) :
    (cycZMod m).Adj x y ↔ y = x + 1 ∨ x = y + 1 := by
  have : Fact (1 < m) := ⟨by omega⟩
  have h10 : (1 : ZMod m) ≠ 0 := by
    intro h
    have hv := ZMod.val_one m
    rw [h, ZMod.val_zero] at hv
    omega
  rw [cycZMod, SimpleGraph.addCayley_adj]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, (h | h) | (h | h)⟩
    · exact Or.inl (by linear_combination h)
    · exact Or.inr (by linear_combination -h)
    · exact Or.inr (by linear_combination h)
    · exact Or.inl (by linear_combination -h)
  · rintro (rfl | rfl)
    · refine ⟨fun h => h10 (add_left_cancel (h.symm.trans (add_zero x).symm)), Or.inl (Or.inl ?_)⟩
      abel
    · refine ⟨fun h => h10 (add_left_cancel (h.trans (add_zero y).symm)), Or.inl (Or.inr ?_)⟩
      abel

lemma cycZMod_shift_isCycle {m : ℕ} (hm : 3 ≤ m) :
    (Equiv.addRight (1 : ZMod m)).IsCycleOn Set.univ := by
  have : NeZero m := ⟨by omega⟩
  apply HamDecomp.all_cycle (Equiv.addRight (1 : ZMod m)) 0
  intro y
  refine ⟨(y.val : ℤ), ?_⟩
  have hpow : ∀ k : ℕ, ((Equiv.addRight (1 : ZMod m)) ^ k) 0 = (k : ZMod m) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply, ih]
      simp [Nat.cast_add]
  change ((Equiv.addRight (1 : ZMod m)) ^ y.val) 0 = y
  rw [hpow y.val, ZMod.natCast_zmod_val]

lemma iso_cycZMod_of_perm {V : Type} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} (π : Perm V) (hm : 3 ≤ Fintype.card V)
    (hcyc : π.IsCycleOn Set.univ)
    (hadj : ∀ x y, H.Adj x y ↔ y = π x ∨ y = π⁻¹ x) :
    Nonempty (cycZMod (Fintype.card V) ≃g H) := by
  have : NeZero (Fintype.card V) := ⟨by omega⟩
  obtain ⟨v0⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  have hf : π.IsCycleOn ((Finset.univ : Finset V) : Set V) := by simpa using hcyc
  let f : ZMod (Fintype.card V) → V := fun x => (π ^ x.val) v0
  have hpow_mod : ∀ k : ℕ, (π ^ k) v0 = f (k : ZMod (Fintype.card V)) := by
    intro k
    dsimp [f]
    rw [ZMod.val_natCast]
    have hcard : (π ^ Fintype.card V) v0 = v0 :=
      hf.pow_card_apply (Finset.mem_univ v0)
    have hmul : ∀ q : ℕ, ((π ^ Fintype.card V) ^ q) v0 = v0 := by
      intro q
      induction q with
      | zero => rfl
      | succ q ih => rw [pow_succ', Perm.mul_apply, ih, hcard]
    conv_lhs => rw [← Nat.mod_add_div k (Fintype.card V)]
    rw [pow_add, Perm.mul_apply, pow_mul, hmul]
  have hbij : Function.Bijective f := by
    rw [Fintype.bijective_iff_surjective_and_card]
    refine ⟨?_, by simp⟩
    intro y
    obtain ⟨k, _, rfl⟩ := hf.exists_pow_eq (Finset.mem_univ v0) (Finset.mem_univ y)
    exact ⟨(k : ZMod (Fintype.card V)), (hpow_mod k).symm⟩
  have hstep : ∀ x : ZMod (Fintype.card V), π (f x) = f (x + 1) := by
    intro x
    have h1 := hpow_mod (x.val + 1)
    rw [pow_succ', Perm.mul_apply] at h1
    simpa [f] using h1
  let eqv : ZMod (Fintype.card V) ≃ V := Equiv.ofBijective f hbij
  refine ⟨{ toEquiv := eqv, map_rel_iff' := ?_ }⟩
  intro x y
  change H.Adj (f x) (f y) ↔ (cycZMod (Fintype.card V)).Adj x y
  rw [hadj, cycZMod_adj hm]
  constructor
  · rintro (h | h)
    · left
      apply eqv.injective
      change f y = f (x + 1)
      rw [← hstep x, h]
    · right
      apply eqv.injective
      change f x = f (y + 1)
      have hx : π (f y) = f x := by rw [h]; simp
      rw [← hstep y, hx]
  · rintro (rfl | rfl)
    · exact Or.inl (hstep x).symm
    · right
      rw [← hstep y]
      simp

lemma decomp_into_cycles {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {r : ℕ} (hr : 1 ≤ r)
    (h : HamDecomp.HasHamiltonDecomp G r) :
    3 ≤ Fintype.card V ∧
    ∃ P : Fin r → SimpleGraph V,
      (∀ i, Nonempty (cycZMod (Fintype.card V) ≃g P i)) ∧
      (∀ x y, G.Adj x y ↔ ∃ i, (P i).Adj x y) ∧
      (∀ i j, i ≠ j → ∀ x y, (P i).Adj x y → ¬ (P j).Adj x y) := by
  have hm : 3 ≤ Fintype.card V := card_ge_three_of_hd hr h
  obtain ⟨π, hcyc, hadj, hdis, hcov⟩ := (HamDecomp.perm_iff G r hm).mp h
  have hno_loop : ∀ i x, π i x ≠ x := fun i x hx => G.irrefl (hx ▸ hadj i x)
  let P : Fin r → SimpleGraph V := fun i =>
    { Adj := fun x y => y = π i x ∨ y = (π i)⁻¹ x
      symm := ⟨fun x y hxy => by
        rcases hxy with rfl | rfl
        · exact Or.inr (by simp)
        · exact Or.inl (by simp)⟩
      loopless := ⟨fun x hx => by
        rcases hx with hx | hx
        · exact hno_loop i x hx.symm
        · exact hno_loop i x (by simpa using congrArg (π i) hx)⟩ }
  refine ⟨hm, P, ?_, ?_, ?_⟩
  · intro i
    exact iso_cycZMod_of_perm (π i) hm (hcyc i) (fun _ _ => Iff.rfl)
  · intro x y
    constructor
    · intro hxy
      obtain ⟨i, z, hz⟩ := hcov s(x, y) (G.mem_edgeSet.mpr hxy)
      refine ⟨i, ?_⟩
      rcases Sym2.eq_iff.mp hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (by simp)
    · rintro ⟨i, rfl | rfl⟩
      · exact hadj i x
      · simpa using G.adj_symm (hadj i ((π i)⁻¹ x))
  · intro i j hij x y hi hj
    obtain ⟨h1, h2⟩ := hdis i j hij x
    rcases hi with rfl | rfl <;> rcases hj with h | h
    · exact h1 h.symm
    · exact (hdis j i hij.symm x).2 h
    · exact h2 h.symm
    · have hz := (hdis i j hij ((π i)⁻¹ x)).1
      apply hz
      calc π j ((π i)⁻¹ x) = π j ((π j)⁻¹ x) := by rw [h]
        _ = x := by simp
        _ = π i ((π i)⁻¹ x) := by simp

/-! ### Section 2: Lemma A (Empty-Inner Wreath) -/

lemma zmod_two_ne_zero {m : ℕ} (hm : 3 ≤ m) : (2 : ZMod m) ≠ 0 := by
  have : NeZero m := ⟨by omega⟩
  intro h
  have hv : ((2 : ℕ) : ZMod m).val = 2 % m := ZMod.val_natCast (n := m) 2
  rw [Nat.cast_ofNat, h, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
  omega

lemma sum_zmod_eq_range {m : ℕ} [NeZero m] {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    (∑ x : ZMod m, f x.val) = ∑ t ∈ Finset.range m, f t := by
  apply Finset.sum_bij (fun (x : ZMod m) _ => x.val)
  · intro x _; exact Finset.mem_range.mpr (ZMod.val_lt x)
  · intro x₁ _ x₂ _ h; exact ZMod.val_injective m h
  · intro t ht
    refine ⟨(t : ZMod m), Finset.mem_univ _, ?_⟩
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp ht)]
  · intro _ _; rfl

/-- Helper converting a family of `n` shifts `δ : ZMod n → ZMod m → ZMod n` with
`∑ x, δ k x = 1` and `k ↦ δ k x` bijective for each `x` into `HasHamiltonDecomp`. -/
lemma empty_wreath_of_shift_table {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 1 ≤ n)
    (δ : ZMod n → ZMod m → ZMod n)
    (hinj : ∀ x : ZMod m, Function.Injective (fun k => δ k x))
    (hsum : ∀ k : ZMod n, (∑ x : ZMod m, δ k x) = 1) :
    HamDecomp.HasHamiltonDecomp (lexProd (cycZMod m) (⊥ : SimpleGraph (ZMod n))) n := by
  let A := ZMod m × ZMod n
  have hcardA : 3 ≤ Fintype.card A := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card]
    nlinarith
  rw [HamDecomp.perm_iff _ _ hcardA]
  let q : A →+ ZMod m := AddMonoidHom.fst (ZMod m) (ZMod n)
  let σ : Perm (ZMod m) := Equiv.addRight (1 : ZMod m)
  have hσ : σ.IsCycleOn Set.univ := cycZMod_shift_isCycle hm
  let step : Fin n → ZMod m → A := fun i x => (1, δ (i.val : ZMod n) x)
  have hp : ∀ i a, q (step i a) = σ a - a := by
    intro i a
    change (1 : ZMod m) = (a + 1) - a
    abel
  let π : Fin n → Perm A := fun i => HamDecomp.lifted q σ (step i) (hp i)
  refine ⟨π, ?_, ?_, ?_, ?_⟩
  · intro i
    apply HamDecomp.lift_cycle q σ (step i) (hp i) hσ
    rintro ⟨x, y⟩ hx
    change x = 0 at hx
    subst hx
    have hfs : finsum (step i) = ((0 : ZMod m), (1 : ZMod n)) := by
      rw [finsum_eq_sum_of_fintype]
      apply Prod.ext
      · rw [Prod.fst_sum]
        simp
      · rw [Prod.snd_sum]
        exact hsum _
    rw [hfs]
    have hy : ((0 : ZMod m), y) = y.val • ((0 : ZMod m), (1 : ZMod n)) := by
      ext <;> simp
    rw [hy]
    exact AddSubgroup.nsmul_mem _ (AddSubgroup.subset_closure (Set.mem_singleton _)) y.val
  · intro i ⟨x, y⟩
    change (lexProd (cycZMod m) ⊥).Adj (x, y) (x + 1, y + δ (i.val : ZMod n) x)
    rw [lexProd_adj, cycZMod_adj hm]
    exact Or.inl (Or.inl rfl)
  · intro i j hij ⟨x, y⟩
    constructor
    · intro heq
      have h2 : y + δ (j.val : ZMod n) x = y + δ (i.val : ZMod n) x :=
        congrArg Prod.snd heq
      have hk : (j.val : ZMod n) = (i.val : ZMod n) := hinj x (add_left_cancel h2)
      apply hij
      apply Fin.ext
      have hjv : ((j.val : ZMod n)).val = j.val := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt j.isLt]
      have hiv : ((i.val : ZMod n)).val = i.val := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]
      rw [← hiv, ← hjv, hk]
    · intro heq
      have h1 : x + 1 = x - 1 := congrArg Prod.fst heq
      have h20 : (2 : ZMod m) = 0 := by linear_combination h1
      exact zmod_two_ne_zero hm h20
  · intro ed hed
    induction ed using Sym2.inductionOn with
    | _ p1 p2 =>
      rcases p1 with ⟨x1, y1⟩
      rcases p2 with ⟨x2, y2⟩
      have hadj := (lexProd (cycZMod m) ⊥).mem_edgeSet.mp hed
      rw [lexProd_adj] at hadj
      rcases hadj with h1 | ⟨_, hbot⟩
      · rw [cycZMod_adj hm] at h1
        have hsurj : ∀ x : ZMod m, Function.Surjective (fun k => δ k x) :=
          fun x => Finite.surjective_of_injective (hinj x)
        rcases h1 with rfl | rfl
        · obtain ⟨k, hk⟩ := hsurj x1 (y2 - y1)
          dsimp only at hk
          let i : Fin n := ⟨k.val, ZMod.val_lt k⟩
          have hik : (i.val : ZMod n) = k := ZMod.natCast_zmod_val k
          refine ⟨i, (x1, y1), ?_⟩
          change s((x1, y1), (x1 + 1, y2)) = s((x1, y1), (x1 + 1, y1 + δ (i.val : ZMod n) x1))
          rw [hik, hk, add_sub_cancel]
        · obtain ⟨k, hk⟩ := hsurj x2 (y1 - y2)
          dsimp only at hk
          let i : Fin n := ⟨k.val, ZMod.val_lt k⟩
          have hik : (i.val : ZMod n) = k := ZMod.natCast_zmod_val k
          refine ⟨i, (x2, y2), ?_⟩
          rw [Sym2.eq_swap]
          change s((x2, y2), (x2 + 1, y1)) = s((x2, y2), (x2 + 1, y2 + δ (i.val : ZMod n) x2))
          rw [hik, hk, add_sub_cancel]
      · exact False.elim hbot

lemma empty_wreath_even_m {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n) (heven : Even m) :
    HamDecomp.HasHamiltonDecomp (lexProd (cycZMod m) (⊥ : SimpleGraph (ZMod n))) n := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  let f : ZMod n → ℕ → ZMod n := fun k t =>
    if t = 0 then k else if t = 1 then 1 - k else if t % 2 = 0 then k else -k
  refine empty_wreath_of_shift_table hm hn (fun k x => f k x.val) ?_ ?_
  · intro x k₁ k₂ h
    dsimp [f] at h
    split_ifs at h with h0 h1 h2
    · exact h
    · linear_combination -h
    · exact h
    · linear_combination -h
  · intro k
    rw [sum_zmod_eq_range (f k)]
    obtain ⟨p, hp⟩ := heven
    have hp2 : 2 ≤ p := by omega
    obtain ⟨r, rfl⟩ : ∃ r, m = 2 + 2 * r := ⟨p - 1, by omega⟩
    clear hm hp hp2 p
    induction r with
    | zero =>
      simp [Finset.sum_range_succ, f]
    | succ r ih =>
      have h1 : 2 + 2 * (r + 1) = (2 + 2 * r) + 1 + 1 := by omega
      rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, ih ⟨by omega⟩]
      have he1 : 2 + 2 * r ≠ 1 := by omega
      have he2 : (2 + 2 * r) % 2 = 0 := by omega
      have ho2 : (2 + 2 * r + 1) % 2 ≠ 0 := by omega
      simp [f, he1, he2, ho2]

lemma empty_wreath_odd_m_odd_n {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n)
    (hodd_m : Odd m) (hodd_n : Odd n) :
    HamDecomp.HasHamiltonDecomp (lexProd (cycZMod m) (⊥ : SimpleGraph (ZMod n))) n := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  let f : ZMod n → ℕ → ZMod n := fun k t =>
    if t = 0 then k
    else if t = 1 then k + 1
    else if t = 2 then -2 * k
    else if t % 2 = 1 then k
    else -k
  refine empty_wreath_of_shift_table hm hn (fun k x => f k x.val) ?_ ?_
  · intro x k₁ k₂ h
    dsimp [f] at h
    split_ifs at h with h0 h1 h2 h3
    · exact h
    · linear_combination h
    · obtain ⟨q, hq⟩ := hodd_n
      have hcast : ((2 * q + 1 : ℕ) : ZMod n) = 0 := by rw [← hq]; exact ZMod.natCast_self n
      have hinv : ((q : ZMod n) + 1) * (-2 : ZMod n) = -1 := by
        have hcast' : (2 : ZMod n) * (q : ZMod n) + 1 = 0 := by exact_mod_cast hcast
        linear_combination -hcast'
      have hmul : ((q : ZMod n) + 1) * (-2 * k₁) = ((q : ZMod n) + 1) * (-2 * k₂) :=
        congrArg (fun z : ZMod n => ((q : ZMod n) + 1) * z) h
      have h1' : -k₁ = -k₂ := by
        calc -k₁ = (-1 : ZMod n) * k₁ := by ring
          _ = ((q : ZMod n) + 1) * (-2 * k₁) := by rw [← mul_assoc, hinv]
          _ = ((q : ZMod n) + 1) * (-2 * k₂) := hmul
          _ = (-1 : ZMod n) * k₂ := by rw [← mul_assoc, hinv]
          _ = -k₂ := by ring
      linear_combination -h1'
    · exact h
    · linear_combination -h
  · intro k
    rw [sum_zmod_eq_range (f k)]
    obtain ⟨p, hp⟩ := hodd_m
    obtain ⟨r, rfl⟩ : ∃ r, m = 3 + 2 * r := ⟨p - 1, by omega⟩
    clear hm hp p
    induction r with
    | zero =>
      simp only [Nat.mul_zero, Nat.add_zero]
      rw [show (3 : ℕ) = 0 + 1 + 1 + 1 from rfl]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      dsimp [f]
      ring
    | succ r ih =>
      have h1 : 3 + 2 * (r + 1) = (3 + 2 * r) + 1 + 1 := by omega
      rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, ih ⟨by omega⟩]
      have ha1 : 3 + 2 * r ≠ 1 := by omega
      have ha2 : 3 + 2 * r ≠ 2 := by omega
      have ha3 : (3 + 2 * r) % 2 = 1 := by omega
      have hb2 : 3 + 2 * r + 1 ≠ 2 := by omega
      have hb3 : (3 + 2 * r + 1) % 2 ≠ 1 := by omega
      simp [f, ha1, ha2, ha3, hb2, hb3]

lemma empty_wreath_zmod2 {m : ℕ} (hm : 3 ≤ m) :
    HamDecomp.HasHamiltonDecomp (lexProd (cycZMod m) (⊥ : SimpleGraph (ZMod 2))) 2 := by
  have : NeZero m := ⟨by omega⟩
  have hcard : 3 ≤ Fintype.card (ZMod m × ZMod 2) := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card]; omega
  rw [HamDecomp.perm_iff _ _ hcard]
  let slabP : ZMod m → ZMod 2 → ZMod 2 → Prop := fun x y y' =>
    if x.val = 0 then y' = 0
    else if x.val = 1 then y = 1
    else y' = y
  let adjP : (ZMod m × ZMod 2) → (ZMod m × ZMod 2) → Prop := fun p q =>
    (q.1 = p.1 + 1 ∧ slabP p.1 p.2 q.2) ∨ (p.1 = q.1 + 1 ∧ slabP q.1 q.2 p.2)
  let adjQ : (ZMod m × ZMod 2) → (ZMod m × ZMod 2) → Prop := fun p q =>
    (q.1 = p.1 + 1 ∧ ¬ slabP p.1 p.2 q.2) ∨ (p.1 = q.1 + 1 ∧ ¬ slabP q.1 q.2 p.2)
  have h10 : (1 : ZMod m) ≠ 0 := by
    have : Fact (1 < m) := ⟨by omega⟩
    intro h; have hv := ZMod.val_one m; rw [h, ZMod.val_zero] at hv; omega
  have h20 : (2 : ZMod m) ≠ 0 := zmod_two_ne_zero hm
  have hrev : ∀ x y : ZMod m, y = x + 1 → x = y + 1 → False := by
    intro x y h1 h2
    apply h20
    linear_combination -h1 - h2
  have hz2_ne : (0 : ZMod 2) ≠ 1 := by decide
  have hz2_cases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hz2_pair_ne : ∀ a : ZMod m, ((a, (0 : ZMod 2)) : ZMod m × ZMod 2) ≠ (a, 1) :=
    fun _ h => hz2_ne (congrArg Prod.snd h)
  let P : SimpleGraph (ZMod m × ZMod 2) :=
    { Adj := adjP
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun ⟨x, _⟩ h => by
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
          exact h10 (add_left_cancel (h1.symm.trans (add_zero x).symm))⟩ }
  let Q : SimpleGraph (ZMod m × ZMod 2) :=
    { Adj := adjQ
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun ⟨x, _⟩ h => by
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
          exact h10 (add_left_cancel (h1.symm.trans (add_zero x).symm))⟩ }
  have hcov : ∀ p q, (lexProd (cycZMod m) (⊥ : SimpleGraph (ZMod 2))).Adj p q ↔
      P.Adj p q ∨ Q.Adj p q := by
    rintro ⟨x1, y1⟩ ⟨x2, y2⟩
    rw [lexProd_adj, cycZMod_adj hm]
    simp only [bot_adj, and_false, or_false]
    change (x2 = x1 + 1 ∨ x1 = x2 + 1) ↔ adjP (x1, y1) (x2, y2) ∨ adjQ (x1, y1) (x2, y2)
    dsimp [adjP, adjQ]
    by_cases hs1 : slabP x1 y1 y2 <;> by_cases hs2 : slabP x2 y2 y1 <;> tauto
  have hdis : ∀ p q, P.Adj p q → ¬ Q.Adj p q := by
    rintro ⟨x1, y1⟩ ⟨x2, y2⟩ hp hq
    change adjP _ _ at hp
    change adjQ _ _ at hq
    rcases hp with ⟨h1, hs1⟩ | ⟨h1, hs2⟩ <;> rcases hq with ⟨g1, gs1⟩ | ⟨g1, gs2⟩
    · exact gs1 hs1
    · exact hrev x1 x2 h1 g1
    · exact hrev x1 x2 g1 h1
    · exact gs2 hs2
  have hval0 : ((0 : ZMod m)).val = 0 := ZMod.val_zero
  have hval1 : ((1 : ZMod m)).val = 1 := by
    have : Fact (1 < m) := ⟨by omega⟩; exact ZMod.val_one m
  have hval2 : ((2 : ZMod m)).val = 2 := by
    have hv := ZMod.val_natCast (n := m) 2
    rw [Nat.cast_ofNat, Nat.mod_eq_of_lt (by omega)] at hv
    exact hv
  have hval_m1 : ((-1 : ZMod m)).val = m - 1 := by
    have heq : ((m - 1 : ℕ) : ZMod m) = -1 := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_one]
    rw [← heq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hm1_0 : m - 1 ≠ 0 := by omega
  have hm1_1 : m - 1 ≠ 1 := by omega
  have hTwoP : HamDecomp.Two P := by
    rintro ⟨x, y⟩
    by_cases hx0 : x.val = 0
    · have hx : x = 0 := ZMod.val_injective m (hx0.trans hval0.symm)
      subst hx
      refine ⟨(1, 0), (-1, y), fun h => h20 (by linear_combination congrArg Prod.fst h), ?_⟩
      rintro ⟨x', y'⟩
      change adjP (0, y) (x', y') ↔ _
      constructor
      · rintro (⟨hx', hs⟩ | ⟨hx', hs⟩)
        · have hx1' : x' = 1 := by linear_combination hx'
          subst hx1'
          dsimp [slabP] at hs; rw [hval0] at hs; simp at hs; subst hs; exact Or.inl rfl
        · have hx'' : x' = -1 := by linear_combination -hx'
          subst hx''
          dsimp [slabP] at hs; rw [hval_m1] at hs; simp [hm1_0, hm1_1] at hs
          subst hs; exact Or.inr rfl
      · rintro (h | h) <;> cases h
        · exact Or.inl ⟨by ring, by dsimp [slabP]; simp [hval0]⟩
        · exact Or.inr ⟨by ring, by dsimp [slabP]; rw [hval_m1]; simp [hm1_0, hm1_1]⟩
    by_cases hx1 : x.val = 1
    · have hx : x = 1 := ZMod.val_injective m (hx1.trans hval1.symm)
      subst hx
      fin_cases y
      · refine ⟨(0, 0), (0, 1), hz2_pair_ne 0, ?_⟩
        rintro ⟨x', y'⟩
        change adjP (1, 0) (x', y') ↔ _
        constructor
        · rintro (⟨_, hs⟩ | ⟨hx', _⟩)
          · dsimp [slabP] at hs; rw [hval1] at hs; simp at hs
          · have hx'' : x' = 0 := by linear_combination -hx'
            subst hx''
            rcases hz2_cases y' with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
        · rintro (h | h) <;> cases h <;>
            exact Or.inr ⟨by ring, by dsimp [slabP]; simp [hval0]⟩
      · refine ⟨(2, 0), (2, 1), hz2_pair_ne 2, ?_⟩
        rintro ⟨x', y'⟩
        change adjP (1, 1) (x', y') ↔ _
        constructor
        · rintro (⟨hx', _⟩ | ⟨hx', hs⟩)
          · have hx2' : x' = 2 := by linear_combination hx'
            subst hx2'
            rcases hz2_cases y' with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
          · have hx'' : x' = 0 := by linear_combination -hx'
            subst hx''
            dsimp [slabP] at hs; rw [hval0] at hs; simp at hs
        · rintro (h | h) <;> cases h <;>
            exact Or.inl ⟨by ring, by dsimp [slabP]; simp [hval1]⟩
    by_cases hx2 : x.val = 2
    · have hx : x = 2 := ZMod.val_injective m (hx2.trans hval2.symm)
      subst hx
      refine ⟨(3, y), (1, 1), fun h => h20 (by linear_combination congrArg Prod.fst h), ?_⟩
      rintro ⟨x', y'⟩
      change adjP (2, y) (x', y') ↔ _
      constructor
      · rintro (⟨hx', hs⟩ | ⟨hx', hs⟩)
        · have hx3 : x' = 3 := by linear_combination hx'
          subst hx3
          dsimp [slabP] at hs; rw [hval2] at hs; simp at hs; subst hs; exact Or.inl rfl
        · have hx1' : x' = 1 := by linear_combination -hx'
          subst hx1'
          dsimp [slabP] at hs; rw [hval1] at hs; simp at hs; subst hs; exact Or.inr rfl
      · rintro (h | h) <;> cases h
        · exact Or.inl ⟨by ring, by dsimp [slabP]; simp [hval2]⟩
        · exact Or.inr ⟨by ring, by dsimp [slabP]; simp [hval1]⟩
    · have hxv : 3 ≤ x.val := by omega
      have hxm1_val : (x - 1).val = x.val - 1 := by
        have hlt : x.val < m := ZMod.val_lt x
        have heq : ((x.val - 1 : ℕ) : ZMod m) = x - 1 := by
          rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val, Nat.cast_one]
        rw [← heq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have hm0 : (x - 1).val ≠ 0 := by omega
      have hm1 : (x - 1).val ≠ 1 := by omega
      refine ⟨(x + 1, y), (x - 1, y),
        fun h => h20 (by linear_combination congrArg Prod.fst h), ?_⟩
      rintro ⟨x', y'⟩
      change adjP (x, y) (x', y') ↔ _
      constructor
      · rintro (⟨rfl, hs⟩ | ⟨hx', hs⟩)
        · dsimp [slabP] at hs; simp [hx0, hx1] at hs; subst hs; exact Or.inl rfl
        · have hxx : x' = x - 1 := by linear_combination -hx'
          subst hxx
          dsimp [slabP] at hs; simp [hm0, hm1] at hs; subst hs; exact Or.inr rfl
      · rintro (h | h) <;> cases h
        · exact Or.inl ⟨rfl, by dsimp [slabP]; simp [hx0, hx1]⟩
        · exact Or.inr ⟨by ring, by dsimp [slabP]; simp [hm0, hm1]⟩
  have hTwoQ : HamDecomp.Two Q := by
    rintro ⟨x, y⟩
    by_cases hx0 : x.val = 0
    · have hx : x = 0 := ZMod.val_injective m (hx0.trans hval0.symm)
      subst hx
      refine ⟨(1, 1), (-1, y + 1), fun h => h20 (by linear_combination congrArg Prod.fst h), ?_⟩
      rintro ⟨x', y'⟩
      change adjQ (0, y) (x', y') ↔ _
      constructor
      · rintro (⟨hx', hs⟩ | ⟨hx', hs⟩)
        · have hx1' : x' = 1 := by linear_combination hx'
          subst hx1'
          dsimp [slabP] at hs; rw [hval0] at hs
          rcases hz2_cases y' with rfl | rfl
          · simp at hs
          · exact Or.inl rfl
        · have hx'' : x' = -1 := by linear_combination -hx'
          subst hx''
          dsimp [slabP] at hs; rw [hval_m1] at hs; simp only [hm1_0, hm1_1, ↓reduceIte] at hs
          rcases hz2_cases y with rfl | rfl <;> rcases hz2_cases y' with rfl | rfl
          · exact False.elim (hs rfl)
          · exact Or.inr rfl
          · exact Or.inr rfl
          · exact False.elim (hs rfl)
      · rintro (h | h) <;> cases h
        · refine Or.inl ⟨by ring, ?_⟩
          dsimp [slabP]; rw [hval0]; simp only [↓reduceIte]; exact hz2_ne.symm
        · refine Or.inr ⟨by ring, ?_⟩
          dsimp [slabP]; rw [hval_m1]; simp only [hm1_0, hm1_1, ↓reduceIte]
          rcases hz2_cases y with rfl | rfl <;> decide
    by_cases hx1 : x.val = 1
    · have hx : x = 1 := ZMod.val_injective m (hx1.trans hval1.symm)
      subst hx
      fin_cases y
      · refine ⟨(2, 0), (2, 1), hz2_pair_ne 2, ?_⟩
        rintro ⟨x', y'⟩
        change adjQ (1, 0) (x', y') ↔ _
        constructor
        · rintro (⟨hx', _⟩ | ⟨hx', hs⟩)
          · have hx2' : x' = 2 := by linear_combination hx'
            subst hx2'
            rcases hz2_cases y' with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
          · have hx'' : x' = 0 := by linear_combination -hx'
            subst hx''
            dsimp [slabP] at hs; rw [hval0] at hs; simp at hs
        · rintro (h | h) <;> cases h <;>
            exact Or.inl ⟨by ring, by dsimp [slabP]; rw [hval1]; simp only [one_ne_zero, ↓reduceIte]; exact hz2_ne⟩
      · refine ⟨(0, 0), (0, 1), hz2_pair_ne 0, ?_⟩
        rintro ⟨x', y'⟩
        change adjQ (1, 1) (x', y') ↔ _
        constructor
        · rintro (⟨_, hs⟩ | ⟨hx', _⟩)
          · dsimp [slabP] at hs; rw [hval1] at hs; simp at hs
          · have hx'' : x' = 0 := by linear_combination -hx'
            subst hx''
            rcases hz2_cases y' with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
        · rintro (h | h) <;> cases h <;>
            exact Or.inr ⟨by ring, by dsimp [slabP]; rw [hval0]; simp only [↓reduceIte]; exact hz2_ne.symm⟩
    by_cases hx2 : x.val = 2
    · have hx : x = 2 := ZMod.val_injective m (hx2.trans hval2.symm)
      subst hx
      refine ⟨(3, y + 1), (1, 0), fun h => h20 (by linear_combination congrArg Prod.fst h), ?_⟩
      rintro ⟨x', y'⟩
      change adjQ (2, y) (x', y') ↔ _
      constructor
      · rintro (⟨hx', hs⟩ | ⟨hx', hs⟩)
        · have hx3 : x' = 3 := by linear_combination hx'
          subst hx3
          dsimp [slabP] at hs; rw [hval2] at hs
          have h20' : (2 : ℕ) ≠ 0 := by decide
          have h21' : (2 : ℕ) ≠ 1 := by decide
          simp only [h20', h21', ↓reduceIte] at hs
          rcases hz2_cases y with rfl | rfl <;> rcases hz2_cases y' with rfl | rfl
          · exact False.elim (hs rfl)
          · exact Or.inl rfl
          · exact Or.inl rfl
          · exact False.elim (hs rfl)
        · have hx1' : x' = 1 := by linear_combination -hx'
          subst hx1'
          dsimp [slabP] at hs; rw [hval1] at hs; simp only [one_ne_zero, ↓reduceIte] at hs
          rcases hz2_cases y' with rfl | rfl
          · exact Or.inr rfl
          · exact False.elim (hs rfl)
      · rintro (h | h) <;> cases h
        · refine Or.inl ⟨by ring, ?_⟩
          dsimp [slabP]; rw [hval2]
          have h20' : (2 : ℕ) ≠ 0 := by decide
          have h21' : (2 : ℕ) ≠ 1 := by decide
          simp only [h20', h21', ↓reduceIte]
          rcases hz2_cases y with rfl | rfl <;> decide
        · refine Or.inr ⟨by ring, ?_⟩
          dsimp [slabP]; rw [hval1]; simp only [one_ne_zero, ↓reduceIte]; exact hz2_ne
    · have hxv : 3 ≤ x.val := by omega
      have hxm1_val : (x - 1).val = x.val - 1 := by
        have hlt : x.val < m := ZMod.val_lt x
        have heq : ((x.val - 1 : ℕ) : ZMod m) = x - 1 := by
          rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val, Nat.cast_one]
        rw [← heq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have hm0 : (x - 1).val ≠ 0 := by omega
      have hm1 : (x - 1).val ≠ 1 := by omega
      refine ⟨(x + 1, y + 1), (x - 1, y + 1),
        fun h => h20 (by linear_combination congrArg Prod.fst h), ?_⟩
      rintro ⟨x', y'⟩
      change adjQ (x, y) (x', y') ↔ _
      constructor
      · rintro (⟨hx', hs⟩ | ⟨hx', hs⟩)
        · change x' = x + 1 at hx'
          subst hx'
          dsimp [slabP] at hs; simp only [hx0, hx1, ↓reduceIte] at hs
          rcases hz2_cases y with rfl | rfl <;> rcases hz2_cases y' with rfl | rfl
          · exact False.elim (hs rfl)
          · exact Or.inl rfl
          · exact Or.inl rfl
          · exact False.elim (hs rfl)
        · have hxx : x' = x - 1 := by linear_combination -hx'
          subst hxx
          dsimp [slabP] at hs; simp only [hm0, hm1, ↓reduceIte] at hs
          rcases hz2_cases y with rfl | rfl <;> rcases hz2_cases y' with rfl | rfl
          · exact False.elim (hs rfl)
          · exact Or.inr rfl
          · exact Or.inr rfl
          · exact False.elim (hs rfl)
      · rintro (h | h) <;> cases h
        · refine Or.inl ⟨rfl, ?_⟩
          dsimp [slabP]; simp only [hx0, hx1, ↓reduceIte]
          rcases hz2_cases y with rfl | rfl <;> decide
        · refine Or.inr ⟨by ring, ?_⟩
          dsimp [slabP]; simp only [hm0, hm1, ↓reduceIte]
          rcases hz2_cases y with rfl | rfl <;> decide
  have hConnP : P.Connected := by
    have : Nonempty (ZMod m × ZMod 2) := ⟨(0, 0)⟩
    have hreach0 : ∀ p : ZMod m × ZMod 2, P.Reachable (0, 0) p := by
      have h00_10 : P.Adj (0, 0) (1, 0) := Or.inl ⟨by ring, by dsimp [slabP]; simp [hval0]⟩
      have h01_10 : P.Adj (0, 1) (1, 0) := Or.inl ⟨by ring, by dsimp [slabP]; simp [hval0]⟩
      have h00_01 : P.Reachable (0, 0) (0, 1) := h00_10.reachable.trans h01_10.symm.reachable
      have h0y : ∀ y : ZMod 2, P.Reachable (0, 0) (0, y) := by
        intro y
        rcases hz2_cases y with rfl | rfl
        · exact .rfl
        · exact h00_01
      have hchain : ∀ d : ℕ, d ≤ m - 2 → ∀ y : ZMod 2,
          P.Reachable (0, 0) (((m - d : ℕ) : ZMod m), y) := by
        intro d hd
        induction d with
        | zero =>
          intro y; simpa using h0y y
        | succ d ih =>
          intro y
          have ht_ge2 : 2 ≤ m - (d + 1) := by omega
          have ht_lt : m - (d + 1) < m := by omega
          let x : ZMod m := ((m - (d + 1) : ℕ) : ZMod m)
          have hxv : x.val = m - (d + 1) := by
            dsimp [x]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt ht_lt]
          have hstep : P.Adj (x, y) (((m - d : ℕ) : ZMod m), y) := by
            refine Or.inl ⟨?_, ?_⟩
            · dsimp [x]
              have hadd : m - d = (m - (d + 1)) + 1 := by omega
              rw [hadd, Nat.cast_add, Nat.cast_one]
            · dsimp [slabP]; rw [hxv]
              have hne0 : m - (d + 1) ≠ 0 := by omega
              have hne1 : m - (d + 1) ≠ 1 := by omega
              simp [hne0, hne1]
          exact (ih (by omega) y).trans hstep.symm.reachable
      have h2y : ∀ y : ZMod 2, P.Reachable (0, 0) (2, y) := by
        intro y
        have := hchain (m - 2) le_rfl y
        have hm2 : m - (m - 2) = 2 := by omega
        rwa [hm2, Nat.cast_ofNat] at this
      have h11_20 : P.Adj (1, 1) (2, 0) := Or.inl ⟨by ring, by dsimp [slabP]; simp [hval1]⟩
      rintro ⟨x, y⟩
      by_cases hx0 : x.val = 0
      · have hx : x = 0 := ZMod.val_injective m (hx0.trans hval0.symm)
        subst hx; exact h0y y
      by_cases hx1 : x.val = 1
      · have hx : x = 1 := ZMod.val_injective m (hx1.trans hval1.symm)
        subst hx
        rcases hz2_cases y with rfl | rfl
        · exact h00_10.reachable
        · exact (h2y 0).trans h11_20.symm.reachable
      · have hxlt : x.val < m := ZMod.val_lt x
        have := hchain (m - x.val) (by omega) y
        have hsub : m - (m - x.val) = x.val := by omega
        rw [hsub, ZMod.natCast_zmod_val] at this
        exact this
    exact ⟨fun a b => (hreach0 a).symm.trans (hreach0 b)⟩
  have hConnQ : Q.Connected := by
    have : Nonempty (ZMod m × ZMod 2) := ⟨(0, 0)⟩
    have hreach0 : ∀ p : ZMod m × ZMod 2, Q.Reachable (0, 0) p := by
      have h00_11 : Q.Adj (0, 0) (1, 1) :=
        Or.inl ⟨by ring, by dsimp [slabP]; rw [hval0]; simp only [↓reduceIte]; exact hz2_ne.symm⟩
      have h01_11 : Q.Adj (0, 1) (1, 1) :=
        Or.inl ⟨by ring, by dsimp [slabP]; rw [hval0]; simp only [↓reduceIte]; exact hz2_ne.symm⟩
      have h00_01 : Q.Reachable (0, 0) (0, 1) := h00_11.reachable.trans h01_11.symm.reachable
      have h0y : ∀ y : ZMod 2, Q.Reachable (0, 0) (0, y) := by
        intro y
        rcases hz2_cases y with rfl | rfl
        · exact .rfl
        · exact h00_01
      have hchain : ∀ d : ℕ, d ≤ m - 2 → ∀ y : ZMod 2,
          Q.Reachable (0, 0) (((m - d : ℕ) : ZMod m), y) := by
        intro d hd
        induction d with
        | zero =>
          intro y; simpa using h0y y
        | succ d ih =>
          intro y
          have ht_ge2 : 2 ≤ m - (d + 1) := by omega
          have ht_lt : m - (d + 1) < m := by omega
          let x : ZMod m := ((m - (d + 1) : ℕ) : ZMod m)
          have hxv : x.val = m - (d + 1) := by
            dsimp [x]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt ht_lt]
          have hstep : Q.Adj (x, y) (((m - d : ℕ) : ZMod m), y + 1) := by
            refine Or.inl ⟨?_, ?_⟩
            · dsimp [x]
              have hadd : m - d = (m - (d + 1)) + 1 := by omega
              rw [hadd, Nat.cast_add, Nat.cast_one]
            · dsimp [slabP]; rw [hxv]
              have hne0 : m - (d + 1) ≠ 0 := by omega
              have hne1 : m - (d + 1) ≠ 1 := by omega
              simp only [hne0, hne1, ↓reduceIte]
              rcases hz2_cases y with rfl | rfl <;> decide
          exact (ih (by omega) (y + 1)).trans hstep.symm.reachable
      have h20_reach : Q.Reachable (0, 0) (2, 0) := by
        have := hchain (m - 2) le_rfl 0
        have hm2 : m - (m - 2) = 2 := by omega
        rwa [hm2, Nat.cast_ofNat] at this
      have h10_20 : Q.Adj (1, 0) (2, 0) :=
        Or.inl ⟨by ring, by dsimp [slabP]; rw [hval1]; simp only [one_ne_zero, ↓reduceIte]; exact hz2_ne⟩
      rintro ⟨x, y⟩
      by_cases hx0 : x.val = 0
      · have hx : x = 0 := ZMod.val_injective m (hx0.trans hval0.symm)
        subst hx; exact h0y y
      by_cases hx1 : x.val = 1
      · have hx : x = 1 := ZMod.val_injective m (hx1.trans hval1.symm)
        subst hx
        rcases hz2_cases y with rfl | rfl
        · exact h20_reach.trans h10_20.symm.reachable
        · exact h00_11.reachable
      · have hxlt : x.val < m := ZMod.val_lt x
        have := hchain (m - x.val) (by omega) y
        have hsub : m - (m - x.val) = x.val := by omega
        rw [hsub, ZMod.natCast_zmod_val] at this
        exact this
    exact ⟨fun a b => (hreach0 a).symm.trans (hreach0 b)⟩
  exact HamDecomp.twoDecomp hConnP hConnQ hTwoP hTwoQ hcov hdis

/-- Full Lemma A: for any `m ≥ 3` and any finite nonempty `V₂`, `lexProd (cycZMod m) ⊥`
decomposes into `Fintype.card V₂` Hamiltonian cycles. -/
theorem lemma_A_empty_wreath {m : ℕ} (hm : 3 ≤ m)
    (V₂ : Type) [Fintype V₂] [DecidableEq V₂] (hn : 1 ≤ Fintype.card V₂) :
    HamDecomp.HasHamiltonDecomp (lexProd (cycZMod m) (⊥ : SimpleGraph V₂)) (Fintype.card V₂) := by
  let n := Fintype.card V₂
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  have eV2 : ZMod n ≃ V₂ :=
    (Fintype.equivFin (ZMod n)).trans (Fin.castOrderIso (ZMod.card n)).toEquiv |>.trans
      (Fintype.equivFin V₂).symm
  let isoV2 : (⊥ : SimpleGraph (ZMod n)) ≃g (⊥ : SimpleGraph V₂) :=
    { toEquiv := eV2, map_rel_iff' := by simp }
  rcases Nat.even_or_odd m with hm_even | hm_odd
  · exact hd_of_iso (lexProdCongrIso Iso.refl isoV2) (empty_wreath_even_m hm hn hm_even)
  · rcases Nat.even_or_odd n with hn_even | hn_odd
    · obtain ⟨q, hq⟩ := hn_even
      have hq1 : 1 ≤ q := by omega
      have : NeZero q := ⟨by omega⟩
      -- Decompose lexProd (cycZMod m) (⊥ : SimpleGraph (ZMod 2)) into 2 cycles of length 2*m
      have hd2 := empty_wreath_zmod2 hm
      obtain ⟨hcard2m, P, hisoP, hcovP, hdisP⟩ := decomp_into_cycles (by decide : 1 ≤ 2) hd2
      have hcard_eq : Fintype.card (ZMod m × ZMod 2) = 2 * m := by
        rw [Fintype.card_prod, ZMod.card, ZMod.card]; ring
      let Qpart : Fin 2 → SimpleGraph ((ZMod m × ZMod 2) × ZMod q) :=
        fun i => lexProd (P i) (⊥ : SimpleGraph (ZMod q))
      have hQ_hd : ∀ i : Fin 2, HamDecomp.HasHamiltonDecomp (Qpart i) q := by
        intro i
        obtain ⟨ei⟩ := hisoP i
        have hm2_ge : 3 ≤ Fintype.card (ZMod m × ZMod 2) := hcard2m
        have hm2_even : Even (Fintype.card (ZMod m × ZMod 2)) := by
          rw [hcard_eq]; exact even_two_mul m
        exact hd_of_iso (lexProdCongrIso ei Iso.refl)
          (empty_wreath_even_m hm2_ge hq1 hm2_even)
      have hsup : HamDecomp.HasHamiltonDecomp
          (lexProd (lexProd (cycZMod m) (⊥ : SimpleGraph (ZMod 2))) (⊥ : SimpleGraph (ZMod q)))
          (∑ _i : Fin 2, q) := by
        refine hd_fin_sup Qpart (fun _ => q) ?_ ?_ hQ_hd
        · rintro ⟨a1, a2⟩ ⟨b1, b2⟩
          have hc := hcovP a1 b1
          simp only [Qpart, lexProd_adj, bot_adj, and_false, or_false] at hc ⊢
          exact hc
        · intro i j hij ⟨a1, a2⟩ ⟨b1, b2⟩ hi hj
          simp only [Qpart, lexProd_adj, bot_adj, and_false, or_false] at hi hj
          exact hdisP i j hij a1 b1 hi hj
      have hsum_q : (∑ _i : Fin 2, q) = Fintype.card V₂ := by
        change q + q = n; omega
      rw [hsum_q] at hsup
      have h_assoc := hd_of_iso (lexProdAssocIso (cycZMod m)
        (⊥ : SimpleGraph (ZMod 2)) (⊥ : SimpleGraph (ZMod q))) hsup
      rw [lexProd_bot_bot] at h_assoc
      have eqv2q : ZMod 2 × ZMod q ≃ V₂ :=
        Fintype.equivOfCardEq (by
          rw [Fintype.card_prod, ZMod.card, ZMod.card]
          change 2 * q = n; omega)
      let iso2q : (⊥ : SimpleGraph (ZMod 2 × ZMod q)) ≃g (⊥ : SimpleGraph V₂) :=
        { toEquiv := eqv2q, map_rel_iff' := by simp }
      exact hd_of_iso (lexProdCongrIso Iso.refl iso2q) h_assoc
    · exact hd_of_iso (lexProdCongrIso Iso.refl isoV2)
        (empty_wreath_odd_m_odd_n hm hn hm_odd hn_odd)

/-! ### Section 3: Part 2 (Complete Equipartite Graphs `lexProd ⊤ ⊥`) -/

lemma walecki_cocktail_party {m : ℕ} (hm : 2 ≤ m) :
    HamDecomp.HasHamiltonDecomp
      (lexProd (⊤ : SimpleGraph (Fin m)) (⊥ : SimpleGraph (Fin 2))) (m - 1) := by
  let N := 2 * m - 1
  have hN3 : 3 ≤ N := by omega
  have : NeZero N := ⟨by omega⟩
  have h2m1 : (2 : ZMod N) * (m : ZMod N) = 1 := by
    have h1 : 2 * m = N + 1 := by omega
    have h2 : ((2 * m : ℕ) : ZMod N) = ((N + 1 : ℕ) : ZMod N) := congrArg Nat.cast h1
    push_cast at h2
    rw [ZMod.natCast_self, zero_add] at h2
    exact h2
  have h2_ne0 : (2 : ZMod N) ≠ 0 := zmod_two_ne_zero hN3
  have h2_inj : ∀ a b : ZMod N, 2 * a = 2 * b → a = b := by
    intro a b h
    calc a = 1 * a := (one_mul a).symm
      _ = ((2 : ZMod N) * (m : ZMod N)) * a := by rw [h2m1]
      _ = (m : ZMod N) * (2 * a) := by ring
      _ = (m : ZMod N) * (2 * b) := by rw [h]
      _ = ((2 : ZMod N) * (m : ZMod N)) * b := by ring
      _ = 1 * b := by rw [h2m1]
      _ = b := one_mul b
  let W := Option (ZMod N)
  let M : ZMod N → W → W → Prop := fun j w1 w2 =>
    match w1, w2 with
    | none, none => False
    | none, some u => u = j
    | some u, none => u = j
    | some u, some v => u ≠ v ∧ u + v = 2 * j
  have M_symm : ∀ j w1 w2, M j w1 w2 → M j w2 w1 := by
    intro j w1 w2 h
    cases w1 <;> cases w2
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, by rw [add_comm]; exact h.2⟩
  have M_irrefl : ∀ j w, ¬ M j w w := by
    intro j w h
    cases w
    · exact h
    · exact h.1 rfl
  let jOf : W → W → ZMod N := fun w1 w2 =>
    match w1, w2 with
    | none, none => 0
    | none, some u => u
    | some u, none => u
    | some u, some v => (m : ZMod N) * (u + v)
  have M_iff_jOf : ∀ {w1 w2 : W}, w1 ≠ w2 → ∀ j, M j w1 w2 ↔ j = jOf w1 w2 := by
    intro w1 w2 hne j
    cases w1 with
    | none =>
      cases w2 with
      | none => exact False.elim (hne rfl)
      | some u => dsimp [M, jOf]; exact eq_comm
    | some u =>
      cases w2 with
      | none => dsimp [M, jOf]; exact eq_comm
      | some v =>
        have huv : u ≠ v := fun h => hne (congrArg some h)
        dsimp [M, jOf]
        constructor
        · rintro ⟨_, h⟩
          apply h2_inj
          calc 2 * j = u + v := h.symm
            _ = 1 * (u + v) := (one_mul _).symm
            _ = ((2 : ZMod N) * (m : ZMod N)) * (u + v) := by rw [h2m1]
            _ = 2 * ((m : ZMod N) * (u + v)) := by ring
        · rintro rfl
          refine ⟨huv, ?_⟩
          calc u + v = 1 * (u + v) := (one_mul _).symm
            _ = ((2 : ZMod N) * (m : ZMod N)) * (u + v) := by rw [h2m1]
            _ = 2 * ((m : ZMod N) * (u + v)) := by ring
  let partner : ZMod N → W → W := fun j w =>
    match w with
    | none => some j
    | some u => if u = j then none else some (2 * j - u)
  have M_iff_partner : ∀ j w1 w2, M j w1 w2 ↔ w2 = partner j w1 := by
    intro j w1 w2
    cases w1 with
    | none =>
      cases w2 with
      | none => dsimp [M, partner]; simp
      | some v => dsimp [M, partner]; exact Option.some_inj.symm
    | some u =>
      cases w2 with
      | none =>
        dsimp [M, partner]
        split_ifs with h
        · simp [h]
        · simp [h]
      | some v =>
        change (u ≠ v ∧ u + v = 2 * j) ↔
          (some v : Option (ZMod N)) = if u = j then none else some (2 * j - u)
        split_ifs with h
        · subst h
          simp only [iff_false, not_and]
          intro hne hsum
          exact hne (by linear_combination -hsum)
        · simp only [Option.some.injEq]
          constructor
          · rintro ⟨_, hsum⟩; linear_combination hsum
          · rintro rfl
            refine ⟨fun heq => h (h2_inj u j (by linear_combination heq)), by ring⟩
  let j0 : Fin (m - 1) → ZMod N := fun i => ((2 * i.val : ℕ) : ZMod N)
  let j1 : Fin (m - 1) → ZMod N := fun i => ((2 * i.val + 1 : ℕ) : ZMod N)
  have hj0_val : ∀ i : Fin (m - 1), (j0 i).val = 2 * i.val := by
    intro i; dsimp [j0]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hj1_val : ∀ i : Fin (m - 1), (j1 i).val = 2 * i.val + 1 := by
    intro i; dsimp [j1]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  let P : Fin (m - 1) → SimpleGraph W := fun i =>
    { Adj := fun w1 w2 => M (j0 i) w1 w2 ∨ M (j1 i) w1 w2
      symm := ⟨fun _ _ h => h.elim (fun h0 => Or.inl (M_symm _ _ _ h0))
        (fun h1 => Or.inr (M_symm _ _ _ h1))⟩
      loopless := ⟨fun w h => h.elim (M_irrefl _ w) (M_irrefl _ w)⟩ }
  have hTwo : ∀ i, HamDecomp.Two (P i) := by
    intro i w
    refine ⟨partner (j0 i) w, partner (j1 i) w, ?_, ?_⟩
    · intro heq
      have hm0 : M (j0 i) w (partner (j0 i) w) := (M_iff_partner _ _ _).mpr rfl
      have hm1 : M (j1 i) w (partner (j0 i) w) := (M_iff_partner _ _ _).mpr heq
      have hne : w ≠ partner (j0 i) w := by
        intro h; rw [← h] at hm0; exact M_irrefl (j0 i) w hm0
      have e0 := (M_iff_jOf hne (j0 i)).mp hm0
      have e1 := (M_iff_jOf hne (j1 i)).mp hm1
      have hjeq : (j0 i).val = (j1 i).val := congrArg ZMod.val (e0.trans e1.symm)
      rw [hj0_val, hj1_val] at hjeq
      omega
    · intro y
      change M (j0 i) w y ∨ M (j1 i) w y ↔ _
      rw [M_iff_partner, M_iff_partner]
  have hConn : ∀ i, (P i).Connected := by
    intro i
    have : Nonempty W := ⟨none⟩
    have hj1_eq : j1 i = j0 i + 1 := by
      dsimp [j0, j1]; push_cast; ring
    have hreach_d : ∀ d : ℕ, d ≤ m - 1 →
        (P i).Reachable none (some (j0 i + (d : ZMod N))) ∧
        (P i).Reachable none (some (j0 i - (d : ZMod N))) := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro hd
        by_cases hd0 : d = 0
        · subst hd0
          have hadj : (P i).Adj none (some (j0 i)) := Or.inl rfl
          have hr0 : (P i).Reachable none (some (j0 i + ((0 : ℕ) : ZMod N))) := by
            simpa using hadj.reachable
          have hr0' : (P i).Reachable none (some (j0 i - ((0 : ℕ) : ZMod N))) := by
            simpa using hadj.reachable
          exact ⟨hr0, hr0'⟩
        by_cases hd1 : d = 1
        · subst hd1
          have hadj1 : (P i).Adj none (some (j0 i + 1)) := by
            rw [← hj1_eq]; exact Or.inr rfl
          have hne_pm1 : j0 i + 1 ≠ j0 i - 1 := by
            intro h
            exact h2_ne0 (by linear_combination h)
          have hadj_m1 : (P i).Adj (some (j0 i + 1)) (some (j0 i - 1)) :=
            Or.inl ⟨hne_pm1, by ring⟩
          have hr1 : (P i).Reachable none (some (j0 i + ((1 : ℕ) : ZMod N))) := by
            simpa using hadj1.reachable
          have hr1' : (P i).Reachable none (some (j0 i - ((1 : ℕ) : ZMod N))) := by
            simpa using hadj1.reachable.trans hadj_m1.reachable
          exact ⟨hr1, hr1'⟩
        · have hd2 : 2 ≤ d := by omega
          obtain ⟨_, h_prev_neg⟩ := ih (d - 2) (by omega) (by omega)
          have hcast_d2 : ((d - 2 : ℕ) : ZMod N) = (d : ZMod N) - 2 := by
            rw [Nat.cast_sub hd2, Nat.cast_ofNat]
          have hne_pos : j0 i - ((d - 2 : ℕ) : ZMod N) ≠ j0 i + (d : ZMod N) := by
            intro h
            have hdiff : ((2 * d - 2 : ℕ) : ZMod N) = 0 := by
              have hc : ((2 * d - 2 : ℕ) : ZMod N) = 2 * (d : ZMod N) - 2 := by
                rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
              rw [hc, hcast_d2] at *
              linear_combination -h
            have hv := congrArg ZMod.val hdiff
            rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
            omega
          have hadj_pos : (P i).Adj (some (j0 i - ((d - 2 : ℕ) : ZMod N)))
              (some (j0 i + (d : ZMod N))) := by
            refine Or.inr ⟨hne_pos, ?_⟩
            rw [hcast_d2, hj1_eq]
            ring
          have hr_pos : (P i).Reachable none (some (j0 i + (d : ZMod N))) :=
            h_prev_neg.trans hadj_pos.reachable
          have hne_neg : j0 i + (d : ZMod N) ≠ j0 i - (d : ZMod N) := by
            intro h
            have hdiff : ((2 * d : ℕ) : ZMod N) = 0 := by
              push_cast
              linear_combination h
            have hv := congrArg ZMod.val hdiff
            rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
            omega
          have hadj_neg : (P i).Adj (some (j0 i + (d : ZMod N)))
              (some (j0 i - (d : ZMod N))) :=
            Or.inl ⟨hne_neg, by ring⟩
          exact ⟨hr_pos, hr_pos.trans hadj_neg.reachable⟩
    have hreach_all : ∀ w : W, (P i).Reachable none w := by
      rintro (_ | u)
      · exact .rfl
      · let t := (u - j0 i).val
        have ht_lt : t < 2 * m - 1 := ZMod.val_lt (u - j0 i)
        by_cases ht_le : t ≤ m - 1
        · have hu : u = j0 i + (t : ZMod N) := by
            dsimp [t]; rw [ZMod.natCast_zmod_val]; abel
          rw [hu]
          exact (hreach_d t ht_le).1
        · let d := N - t
          have hd_le : d ≤ m - 1 := by omega
          have hu : u = j0 i - (d : ZMod N) := by
            have hd_cast : (d : ZMod N) = -(u - j0 i) := by
              dsimp [d, t]
              rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
            rw [hd_cast]; abel
          rw [hu]
          exact (hreach_d d hd_le).2
    exact ⟨fun a b => (hreach_all a).symm.trans (hreach_all b)⟩
  let Gcp : SimpleGraph W :=
    { Adj := fun w1 w2 => w1 ≠ w2 ∧ ¬ M (-1) w1 w2
      symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, fun hm => h2 (M_symm _ _ _ hm)⟩⟩
      loopless := ⟨fun _ ⟨h1, _⟩ => h1 rfl⟩ }
  have hval_neg1 : ((-1 : ZMod N)).val = 2 * m - 2 := by
    have heq : ((2 * m - 2 : ℕ) : ZMod N) = -1 := by
      have hsub : 2 * m - 2 = N - 1 := by omega
      rw [hsub, Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_one]
    rw [← heq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hcov : ∀ w1 w2, Gcp.Adj w1 w2 ↔ ∃ i, (P i).Adj w1 w2 := by
    intro w1 w2
    constructor
    · rintro ⟨hne, hnot⟩
      let j := jOf w1 w2
      have hjM : M j w1 w2 := (M_iff_jOf hne j).mpr rfl
      have hj_ne : j ≠ -1 := fun h => hnot (h ▸ hjM)
      have hj_lt : j.val < 2 * m - 2 := by
        have hlt : j.val < N := ZMod.val_lt j
        have hne_val : j.val ≠ 2 * m - 2 := fun h =>
          hj_ne (ZMod.val_injective N (h.trans hval_neg1.symm))
        omega
      let i : Fin (m - 1) := ⟨j.val / 2, by omega⟩
      refine ⟨i, ?_⟩
      change M (j0 i) w1 w2 ∨ M (j1 i) w1 w2
      by_cases hmod : j.val % 2 = 0
      · left
        have hjeq : j0 i = j := ZMod.val_injective N (by rw [hj0_val]; dsimp [i]; omega)
        rwa [hjeq]
      · right
        have hjeq : j1 i = j := ZMod.val_injective N (by rw [hj1_val]; dsimp [i]; omega)
        rwa [hjeq]
    · rintro ⟨i, hi | hi⟩
      · have hne : w1 ≠ w2 := fun h => M_irrefl (j0 i) w1 (h ▸ hi)
        refine ⟨hne, fun hm1 => ?_⟩
        have e1 := (M_iff_jOf hne (j0 i)).mp hi
        have e2 := (M_iff_jOf hne (-1)).mp hm1
        have hv := congrArg ZMod.val (e1.trans e2.symm)
        rw [hj0_val, hval_neg1] at hv
        have := i.isLt; omega
      · have hne : w1 ≠ w2 := fun h => M_irrefl (j1 i) w1 (h ▸ hi)
        refine ⟨hne, fun hm1 => ?_⟩
        have e1 := (M_iff_jOf hne (j1 i)).mp hi
        have e2 := (M_iff_jOf hne (-1)).mp hm1
        have hv := congrArg ZMod.val (e1.trans e2.symm)
        rw [hj1_val, hval_neg1] at hv
        have := i.isLt; omega
  have hdis : ∀ i1 i2, i1 ≠ i2 → ∀ w1 w2, (P i1).Adj w1 w2 → ¬ (P i2).Adj w1 w2 := by
    intro i1 i2 hne_i w1 w2 h1 h2
    have hne_w : w1 ≠ w2 := by
      intro heq; subst heq
      rcases h1 with h | h <;> exact M_irrefl _ w1 h
    have hval1 : (jOf w1 w2).val / 2 = i1.val := by
      rcases h1 with h | h
      · have e := (M_iff_jOf hne_w (j0 i1)).mp h
        rw [← e, hj0_val]; omega
      · have e := (M_iff_jOf hne_w (j1 i1)).mp h
        rw [← e, hj1_val]; omega
    have hval2 : (jOf w1 w2).val / 2 = i2.val := by
      rcases h2 with h | h
      · have e := (M_iff_jOf hne_w (j0 i2)).mp h
        rw [← e, hj0_val]; omega
      · have e := (M_iff_jOf hne_w (j1 i2)).mp h
        rw [← e, hj1_val]; omega
    exact hne_i (Fin.ext (hval1.symm.trans hval2))
  have hcardW : 3 ≤ Fintype.card W := by
    dsimp [W]; rw [Fintype.card_option, ZMod.card]; omega
  have hhd_Gcp : HamDecomp.HasHamiltonDecomp Gcp (m - 1) :=
    (HamDecomp.perm_iff Gcp (m - 1) hcardW).mpr (HamDecomp.factorDecomp P hConn hTwo hcov hdis)
  -- Build explicit isomorphism Gcp ≃g lexProd (⊤ : SimpleGraph (Fin m)) (⊥ : SimpleGraph (Fin 2))
  let φ : Fin m × Fin 2 → W := fun ⟨i, b⟩ =>
    if i.val = m - 1 then
      if b.val = 0 then none else some (-1)
    else
      if b.val = 0 then some (i.val : ZMod N) else some (-2 - (i.val : ZMod N))
  have hval_neg2_sub : ∀ t : ℕ, t < m - 1 → ((-2 - (t : ZMod N))).val = 2 * m - 3 - t := by
    intro t ht
    have heq : ((2 * m - 3 - t : ℕ) : ZMod N) = -2 - (t : ZMod N) := by
      have hsub : 2 * m - 3 - t + (t + 2) = N := by omega
      have hc : ((2 * m - 3 - t + (t + 2) : ℕ) : ZMod N) = (N : ZMod N) := congrArg Nat.cast hsub
      rw [ZMod.natCast_self] at hc
      push_cast at hc
      linear_combination hc
    rw [← heq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hφ_inj : Function.Injective φ := by
    rintro ⟨i1, b1⟩ ⟨i2, b2⟩ h
    have hb1 : b1.val = 0 ∨ b1.val = 1 := by omega
    have hb2 : b2.val = 0 ∨ b2.val = 1 := by omega
    dsimp [W, φ] at h
    by_cases hi1 : i1.val = m - 1 <;> by_cases hi2 : i2.val = m - 1
    · simp only [hi1, hi2, ↓reduceIte] at h
      rcases hb1 with h1 | h1 <;> rcases hb2 with h2 | h2 <;> simp [h1, h2] at h
      · exact Prod.ext (Fin.ext (hi1.trans hi2.symm)) (Fin.ext (h1.trans h2.symm))
      · exact Prod.ext (Fin.ext (hi1.trans hi2.symm)) (Fin.ext (h1.trans h2.symm))
    · simp only [hi1, hi2, ↓reduceIte] at h
      have hi2_lt : i2.val < m - 1 := by omega
      rcases hb1 with h1 | h1 <;> rcases hb2 with h2 | h2 <;>
        simp only [h1, h2, ↓reduceIte, Nat.reduceEqDiff] at h
      · cases h
      · cases h
      · have hv := congrArg ZMod.val (Option.some.inj h)
        rw [hval_neg1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hv; omega
      · have hv := congrArg ZMod.val (Option.some.inj h)
        rw [hval_neg1, hval_neg2_sub i2.val hi2_lt] at hv; omega
    · simp only [hi1, hi2, ↓reduceIte] at h
      have hi1_lt : i1.val < m - 1 := by omega
      rcases hb1 with h1 | h1 <;> rcases hb2 with h2 | h2 <;>
        simp only [h1, h2, ↓reduceIte, Nat.reduceEqDiff] at h
      · cases h
      · have hv := congrArg ZMod.val (Option.some.inj h)
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), hval_neg1] at hv; omega
      · cases h
      · have hv := congrArg ZMod.val (Option.some.inj h)
        rw [hval_neg2_sub i1.val hi1_lt, hval_neg1] at hv; omega
    · simp only [hi1, hi2, ↓reduceIte] at h
      have hi1_lt : i1.val < m - 1 := by omega
      have hi2_lt : i2.val < m - 1 := by omega
      rcases hb1 with h1 | h1 <;> rcases hb2 with h2 | h2 <;>
        simp only [h1, h2, ↓reduceIte, Nat.reduceEqDiff] at h
      · have hv := congrArg ZMod.val (Option.some.inj h)
        rw [ZMod.val_natCast, ZMod.val_natCast,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
        exact Prod.ext (Fin.ext hv) (Fin.ext (h1.trans h2.symm))
      · have hv := congrArg ZMod.val (Option.some.inj h)
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), hval_neg2_sub i2.val hi2_lt] at hv
        omega
      · have hv := congrArg ZMod.val (Option.some.inj h)
        rw [hval_neg2_sub i1.val hi1_lt, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hv
        omega
      · have hv : i1.val = i2.val := by
          have hv' := congrArg ZMod.val (Option.some.inj h)
          rw [hval_neg2_sub i1.val hi1_lt, hval_neg2_sub i2.val hi2_lt] at hv'
          omega
        exact Prod.ext (Fin.ext hv) (Fin.ext (h1.trans h2.symm))
  have hφ_bij : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hφ_inj, ?_⟩
    dsimp [W]
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_option, ZMod.card]
    omega
  have hφ_partner : ∀ (i : Fin m) (b : Fin 2),
      partner (-1) (φ (i, b)) = φ (i, ⟨1 - b.val, by omega⟩) := by
    intro i b
    have hb : b.val = 0 ∨ b.val = 1 := by omega
    by_cases hi : i.val = m - 1
    · rcases hb with h | h <;> dsimp [φ, partner] <;> simp [hi, h]
    · have hi_lt : i.val < m - 1 := by omega
      rcases hb with h | h
      · dsimp [φ, partner]
        simp only [hi, h, ↓reduceIte, Nat.sub_zero, one_ne_zero]
        have hne : ((i.val : ZMod N)) ≠ -1 := by
          intro heq
          have hv := congrArg ZMod.val heq
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), hval_neg1] at hv
          omega
        simp only [hne, ↓reduceIte]
        congr 1; ring
      · dsimp [φ, partner]
        simp only [hi, h, one_ne_zero, ↓reduceIte, Nat.sub_self]
        have hne : (-2 - (i.val : ZMod N)) ≠ -1 := by
          intro heq
          have hv := congrArg ZMod.val heq
          rw [hval_neg2_sub i.val hi_lt, hval_neg1] at hv
          omega
        simp only [hne, ↓reduceIte]
        congr 1; ring
  let eqv := Equiv.ofBijective φ hφ_bij
  let iso : lexProd (⊤ : SimpleGraph (Fin m)) (⊥ : SimpleGraph (Fin 2)) ≃g Gcp :=
    { toEquiv := eqv
      map_rel_iff' := by
        rintro ⟨i1, b1⟩ ⟨i2, b2⟩
        change Gcp.Adj (φ (i1, b1)) (φ (i2, b2)) ↔ _
        simp only [Gcp, lexProd_adj, top_adj, bot_adj, and_false, or_false]
        rw [M_iff_partner, hφ_partner]
        constructor
        · rintro ⟨hne1, hne2⟩ h_eq
          subst h_eq
          have hb1 : b1.val = 0 ∨ b1.val = 1 := by omega
          have hb2 : b2.val = 0 ∨ b2.val = 1 := by omega
          rcases hb1 with h1 | h1 <;> rcases hb2 with h2 | h2
          · have hp : (i1, b1) = (i1, b2) := Prod.ext rfl (Fin.ext (h1.trans h2.symm))
            exact hne1 (congrArg φ hp)
          · have hp : (i1, b2) = (i1, ⟨1 - b1.val, by omega⟩) :=
              Prod.ext rfl (Fin.ext (by dsimp; omega))
            exact hne2 (congrArg φ hp)
          · have hp : (i1, b2) = (i1, ⟨1 - b1.val, by omega⟩) :=
              Prod.ext rfl (Fin.ext (by dsimp; omega))
            exact hne2 (congrArg φ hp)
          · have hp : (i1, b1) = (i1, b2) := Prod.ext rfl (Fin.ext (h1.trans h2.symm))
            exact hne1 (congrArg φ hp)
        · intro hi_ne
          refine ⟨fun h => ?_, fun h => ?_⟩
          · have h' := congrArg Prod.fst (@hφ_inj (i1, b1) (i2, b2) h)
            exact hi_ne h'
          · have h' := congrArg Prod.fst (@hφ_inj (i2, b2) (i1, ⟨1 - b1.val, by omega⟩) h)
            exact hi_ne h'.symm }
  exact hd_of_iso iso.symm hhd_Gcp

lemma walecki_odd {r : ℕ} (hr : 1 ≤ r) :
    HamDecomp.HasHamiltonDecomp (⊤ : SimpleGraph (Option (ZMod (2 * r)))) r := by
  let N := 2 * r
  have hN2 : 2 ≤ N := by omega
  have : NeZero N := ⟨by omega⟩
  let W := Option (ZMod N)
  let adj0 : W → W → Prop := fun w1 w2 =>
    match w1, w2 with
    | none, none => False
    | none, some u => u = 0 ∨ u = (r : ZMod N)
    | some u, none => u = 0 ∨ u = (r : ZMod N)
    | some u, some v => u ≠ v ∧ (u + v = 0 ∨ u + v = 1)
  have adj0_symm : ∀ w1 w2, adj0 w1 w2 → adj0 w2 w1 := by
    intro w1 w2 h
    cases w1 <;> cases w2
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, by rw [add_comm]; exact h.2⟩
  have adj0_irrefl : ∀ w, ¬ adj0 w w := by
    intro w h
    cases w
    · exact h
    · exact h.1 rfl
  let P0 : SimpleGraph W :=
    { Adj := adj0
      symm := ⟨adj0_symm⟩
      loopless := ⟨adj0_irrefl⟩ }
  have hval0 : ((0 : ZMod N)).val = 0 := ZMod.val_zero
  have hval1 : ((1 : ZMod N)).val = 1 := by
    have : Fact (1 < N) := ⟨by omega⟩; exact ZMod.val_one N
  have h1_ne0 : (1 : ZMod N) ≠ 0 := by
    intro h; have hv := congrArg ZMod.val h; rw [hval1, hval0] at hv; omega
  have hval_r : ((r : ZMod N)).val = r := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hr_ne0 : (r : ZMod N) ≠ 0 := by
    intro h; have hv := congrArg ZMod.val h; rw [hval_r, hval0] at hv; omega
  have hr_add_r : (r : ZMod N) + (r : ZMod N) = 0 := by
    have h2r : ((2 * r : ℕ) : ZMod N) = 0 := ZMod.natCast_self N
    have h2r' : (r + r : ℕ) = 2 * r := by omega
    rw [← h2r', Nat.cast_add] at h2r
    exact h2r
  have h2u_ne_1 : ∀ u : ZMod N, u + u ≠ 1 := by
    intro u h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_add, hval1] at hv
    have hlt : u.val < 2 * r := ZMod.val_lt u
    by_cases hu : u.val < r
    · rw [Nat.mod_eq_of_lt (by omega : u.val + u.val < N)] at hv; omega
    · have hmod : (u.val + u.val) % N = u.val + u.val - 2 * r := by
        have hsub : u.val + u.val = 2 * r + (u.val + u.val - 2 * r) := by omega
        conv_lhs => rw [hsub]
        change (N + (u.val + u.val - 2 * r)) % N = _
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at hv; omega
  have h2u_eq_0 : ∀ u : ZMod N, u + u = 0 ↔ u = 0 ∨ u = (r : ZMod N) := by
    intro u
    constructor
    · intro h
      have hv := congrArg ZMod.val h
      rw [ZMod.val_add, hval0] at hv
      have hlt : u.val < 2 * r := ZMod.val_lt u
      by_cases hu : u.val < r
      · rw [Nat.mod_eq_of_lt (by omega : u.val + u.val < N)] at hv
        left; exact ZMod.val_injective N (by rw [hval0]; omega)
      · have hmod : (u.val + u.val) % N = u.val + u.val - 2 * r := by
          have hsub : u.val + u.val = 2 * r + (u.val + u.val - 2 * r) := by omega
          conv_lhs => rw [hsub]
          change (N + (u.val + u.val - 2 * r)) % N = _
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at hv
        right; exact ZMod.val_injective N (by rw [hval_r]; omega)
    · rintro (rfl | rfl)
      · ring
      · exact hr_add_r
  have hTwo0 : HamDecomp.Two P0 := by
    rintro (_ | u)
    · refine ⟨some 0, some (r : ZMod N), fun h => hr_ne0 (Option.some.inj h).symm, ?_⟩
      rintro (_ | v)
      · change False ↔ (none : Option (ZMod N)) = some 0 ∨ (none : Option (ZMod N)) = some (r : ZMod N)
        simp
      · change (v = 0 ∨ v = (r : ZMod N)) ↔
          (some v : Option (ZMod N)) = some 0 ∨ (some v : Option (ZMod N)) = some (r : ZMod N)
        simp
    · by_cases hu0 : u = 0
      · subst hu0
        refine ⟨none, some 1, by simp, ?_⟩
        rintro (_ | v)
        · simp [P0, adj0]
        · change (0 : ZMod N) ≠ v ∧ ((0 : ZMod N) + v = 0 ∨ (0 : ZMod N) + v = 1) ↔
            some v = none ∨ some v = some 1
          simp only [zero_add, reduceCtorEq, Option.some.injEq, false_or]
          constructor
          · rintro ⟨hne, rfl | rfl⟩
            · exact False.elim (hne rfl)
            · rfl
          · rintro rfl
            exact ⟨h1_ne0.symm, Or.inr rfl⟩
      by_cases hur : u = (r : ZMod N)
      · subst hur
        refine ⟨none, some (1 - (r : ZMod N)), by simp, ?_⟩
        rintro (_ | v)
        · simp [P0, adj0]
        · change (r : ZMod N) ≠ v ∧ ((r : ZMod N) + v = 0 ∨ (r : ZMod N) + v = 1) ↔
            some v = none ∨ some v = some (1 - (r : ZMod N))
          simp only [reduceCtorEq, Option.some.injEq, false_or]
          constructor
          · rintro ⟨hne, h0 | h1⟩
            · exfalso; apply hne
              have : v = -(r : ZMod N) := by linear_combination h0
              have hr_neg : -(r : ZMod N) = (r : ZMod N) := by linear_combination -hr_add_r
              rw [this, hr_neg]
            · linear_combination h1
          · rintro rfl
            refine ⟨fun h => h2u_ne_1 (r : ZMod N) (by linear_combination h), Or.inr (by ring)⟩
      · refine ⟨some (-u), some (1 - u), fun h => h1_ne0 (by linear_combination -(Option.some.inj h)), ?_⟩
        rintro (_ | v)
        · simp [P0, adj0, hu0, hur]
        · change u ≠ v ∧ (u + v = 0 ∨ u + v = 1) ↔ some v = some (-u) ∨ some v = some (1 - u)
          simp only [Option.some.injEq]
          constructor
          · rintro ⟨_, h0 | h1⟩
            · exact Or.inl (by linear_combination h0)
            · exact Or.inr (by linear_combination h1)
          · rintro (rfl | rfl)
            · refine ⟨fun h => ?_, Or.inl (by ring)⟩
              have : u + u = 0 := by linear_combination h
              rcases (h2u_eq_0 u).mp this with h0 | hr'
              · exact hu0 h0
              · exact hur hr'
            · exact ⟨fun h => h2u_ne_1 u (by linear_combination h), Or.inr (by ring)⟩
  have hConn0 : P0.Connected := by
    have : Nonempty W := ⟨none⟩
    have hreach_d : ∀ d : ℕ, d ≤ r →
        P0.Reachable none (some (d : ZMod N)) ∧
        (d < r → P0.Reachable none (some (-(d : ZMod N)))) := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro hd
        by_cases hd0 : d = 0
        · subst hd0
          have hadj : P0.Adj none (some 0) := Or.inl rfl
          simpa using ⟨hadj.reachable, fun _ => hadj.reachable⟩
        · obtain ⟨_, hprev⟩ := ih (d - 1) (by omega) (by omega)
          have hprev_neg : P0.Reachable none (some (-(((d - 1 : ℕ) : ZMod N)))) := hprev (by omega)
          have hcast_d1 : ((d - 1 : ℕ) : ZMod N) = (d : ZMod N) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          have hne_pos : -(((d - 1 : ℕ) : ZMod N)) ≠ (d : ZMod N) := by
            intro h
            have h2d : (d : ZMod N) + (d : ZMod N) = 1 := by
              rw [hcast_d1] at h; linear_combination -h
            exact h2u_ne_1 (d : ZMod N) h2d
          have hadj_pos : P0.Adj (some (-(((d - 1 : ℕ) : ZMod N)))) (some (d : ZMod N)) := by
            refine ⟨hne_pos, Or.inr ?_⟩
            rw [hcast_d1]; ring
          have hr_pos : P0.Reachable none (some (d : ZMod N)) :=
            hprev_neg.trans hadj_pos.reachable
          refine ⟨hr_pos, fun hlt => ?_⟩
          have hne_neg : (d : ZMod N) ≠ -(d : ZMod N) := by
            intro h
            have h2d : (d : ZMod N) + (d : ZMod N) = 0 := by linear_combination h
            have hdv : ((d : ZMod N)).val = d := by
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
            rcases (h2u_eq_0 (d : ZMod N)).mp h2d with h0 | hr'
            · have := congrArg ZMod.val h0; rw [hdv, hval0] at this; omega
            · have := congrArg ZMod.val hr'; rw [hdv, hval_r] at this; omega
          have hadj_neg : P0.Adj (some (d : ZMod N)) (some (-(d : ZMod N))) :=
            ⟨hne_neg, Or.inl (by ring)⟩
          exact hr_pos.trans hadj_neg.reachable
    have hreach_all : ∀ w : W, P0.Reachable none w := by
      rintro (_ | u)
      · exact .rfl
      · have hlt : u.val < 2 * r := ZMod.val_lt u
        by_cases hle : u.val ≤ r
        · have hu : u = ((u.val : ℕ) : ZMod N) := (ZMod.natCast_zmod_val u).symm
          rw [hu]
          exact (hreach_d u.val hle).1
        · let d := 2 * r - u.val
          have hd_lt : d < r := by omega
          have hu : u = -((d : ℕ) : ZMod N) := by
            dsimp [d]
            rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val, neg_neg]
          rw [hu]
          exact (hreach_d d (by omega)).2 hd_lt
    exact ⟨fun a b => (hreach_all a).symm.trans (hreach_all b)⟩
  let rot : ZMod N → W ≃ W := fun c =>
    { toFun := fun w => match w with | none => none | some u => some (u + c)
      invFun := fun w => match w with | none => none | some u => some (u - c)
      left_inv := fun w => by cases w <;> simp
      right_inv := fun w => by cases w <;> simp }
  let P : Fin r → SimpleGraph W := fun i =>
    { Adj := fun w1 w2 => P0.Adj (rot (-(i.val : ZMod N)) w1) (rot (-(i.val : ZMod N)) w2)
      symm := ⟨fun _ _ h => P0.adj_symm h⟩
      loopless := ⟨fun _ h => P0.irrefl h⟩ }
  have hIsoP : ∀ i : Fin r, P0 ≃g P i := fun i =>
    { toEquiv := rot (i.val : ZMod N)
      map_rel_iff' := by
        intro w1 w2
        change P0.Adj (rot (-(i.val : ZMod N)) (rot (i.val : ZMod N) w1))
          (rot (-(i.val : ZMod N)) (rot (i.val : ZMod N) w2)) ↔ P0.Adj w1 w2
        have hcancel : ∀ w : W, rot (-(i.val : ZMod N)) (rot (i.val : ZMod N) w) = w := by
          rintro (_ | u) <;> simp [rot]
        rw [hcancel, hcancel] }
  have hTwo : ∀ i, HamDecomp.Two (P i) := by
    intro i w
    obtain ⟨a, b, hab, hiff⟩ := hTwo0 ((hIsoP i).symm w)
    refine ⟨(hIsoP i) a, (hIsoP i) b, (hIsoP i).injective.ne hab, ?_⟩
    intro y
    have hy : y = (hIsoP i) ((hIsoP i).symm y) := ((hIsoP i).apply_symm_apply y).symm
    conv_lhs => rw [hy]
    have hw : w = (hIsoP i) ((hIsoP i).symm w) := ((hIsoP i).apply_symm_apply w).symm
    conv_lhs => rw [hw]
    rw [(hIsoP i).map_adj_iff, hiff]
    constructor
    · rintro (h | h)
      · exact Or.inl (by simpa using congrArg (hIsoP i) h)
      · exact Or.inr (by simpa using congrArg (hIsoP i) h)
    · rintro (h | h)
      · exact Or.inl (by simpa using congrArg (hIsoP i).symm h)
      · exact Or.inr (by simpa using congrArg (hIsoP i).symm h)
  have hConn : ∀ i, (P i).Connected := by
    intro i
    have : Nonempty W := ⟨none⟩
    refine ⟨fun a b => ?_⟩
    obtain ⟨w⟩ := hConn0.preconnected ((hIsoP i).symm a) ((hIsoP i).symm b)
    exact ⟨(w.map (hIsoP i).toHom).copy ((hIsoP i).apply_symm_apply a) ((hIsoP i).apply_symm_apply b)⟩
  -- Check coverage and disjointness of P i on ⊤
  have hmod_r : ∀ (u : ZMod N) (i : Fin r),
      (u - (i.val : ZMod N) = 0 ∨ u - (i.val : ZMod N) = (r : ZMod N)) ↔ u.val % r = i.val := by
    intro u i
    have hu_lt : u.val < 2 * r := ZMod.val_lt u
    have hi_lt : i.val < r := i.isLt
    constructor
    · rintro (h | h)
      · have heq : u = (i.val : ZMod N) := sub_eq_zero.mp h
        have hv := congrArg ZMod.val heq
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hv
        rw [hv, Nat.mod_eq_of_lt hi_lt]
      · have heq : u = ((i.val + r : ℕ) : ZMod N) := by
          push_cast; linear_combination h
        have hv := congrArg ZMod.val heq
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hv
        rw [hv, Nat.add_mod_right, Nat.mod_eq_of_lt hi_lt]
    · intro hmod
      by_cases hlt : u.val < r
      · left
        have hv : u.val = i.val := by rw [Nat.mod_eq_of_lt hlt] at hmod; exact hmod
        have heq : u = (i.val : ZMod N) :=
          ZMod.val_injective N (by rw [hv, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)])
        exact sub_eq_zero.mpr heq
      · right
        have hv : u.val = i.val + r := by
          have hsub : u.val = r + (u.val - r) := by omega
          rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hmod
          omega
        have heq : u = ((i.val + r : ℕ) : ZMod N) :=
          ZMod.val_injective N (by rw [hv, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)])
        rw [heq]; push_cast; ring
  have hdiv2 : ∀ (s : ZMod N) (i : Fin r),
      (s - 2 * (i.val : ZMod N) = 0 ∨ s - 2 * (i.val : ZMod N) = 1) ↔ s.val / 2 = i.val := by
    intro s i
    have hs_lt : s.val < 2 * r := ZMod.val_lt s
    have hi_lt : i.val < r := i.isLt
    constructor
    · rintro (h | h)
      · have heq : s = ((2 * i.val : ℕ) : ZMod N) := by push_cast; linear_combination h
        have hv := congrArg ZMod.val heq
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hv
        rw [hv]; omega
      · have heq : s = ((2 * i.val + 1 : ℕ) : ZMod N) := by push_cast; linear_combination h
        have hv := congrArg ZMod.val heq
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hv
        rw [hv]; omega
    · intro hdiv
      by_cases hmod : s.val % 2 = 0
      · left
        have hv : s.val = 2 * i.val := by omega
        have heq : s = ((2 * i.val : ℕ) : ZMod N) :=
          ZMod.val_injective N (by rw [hv, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)])
        rw [heq]; push_cast; ring
      · right
        have hv : s.val = 2 * i.val + 1 := by omega
        have heq : s = ((2 * i.val + 1 : ℕ) : ZMod N) :=
          ZMod.val_injective N (by rw [hv, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)])
        rw [heq]; push_cast; ring
  have hP_iff : ∀ (i : Fin r) (w1 w2 : W),
      (P i).Adj w1 w2 ↔
        match w1, w2 with
        | none, none => False
        | none, some u => u.val % r = i.val
        | some u, none => u.val % r = i.val
        | some u, some v => u ≠ v ∧ (u + v).val / 2 = i.val := by
    intro i w1 w2
    cases w1 with
    | none =>
      cases w2 with
      | none => rfl
      | some u =>
        change u + -(i.val : ZMod N) = 0 ∨ u + -(i.val : ZMod N) = (r : ZMod N) ↔ _
        rw [← sub_eq_add_neg]
        exact hmod_r u i
    | some u =>
      cases w2 with
      | none =>
        change u + -(i.val : ZMod N) = 0 ∨ u + -(i.val : ZMod N) = (r : ZMod N) ↔ _
        rw [← sub_eq_add_neg]
        exact hmod_r u i
      | some v =>
        change (u + -(i.val : ZMod N) ≠ v + -(i.val : ZMod N)) ∧
          ((u + -(i.val : ZMod N)) + (v + -(i.val : ZMod N)) = 0 ∨
           (u + -(i.val : ZMod N)) + (v + -(i.val : ZMod N)) = 1) ↔ _
        have hne_iff : (u + -(i.val : ZMod N) ≠ v + -(i.val : ZMod N)) ↔ u ≠ v :=
          (add_left_injective _).ne_iff
        have hsum_eq : (u + -(i.val : ZMod N)) + (v + -(i.val : ZMod N)) =
            (u + v) - 2 * (i.val : ZMod N) := by ring
        rw [hne_iff, hsum_eq, hdiv2 (u + v) i]
  have hcov : ∀ w1 w2, (⊤ : SimpleGraph W).Adj w1 w2 ↔ ∃ i, (P i).Adj w1 w2 := by
    intro w1 w2
    simp only [top_adj, hP_iff]
    cases w1 with
    | none =>
      cases w2 with
      | none => simp
      | some u =>
        exact ⟨fun _ => ⟨⟨u.val % r, Nat.mod_lt _ hr⟩, rfl⟩, by intro _ h; cases h⟩
    | some u =>
      cases w2 with
      | none =>
        exact ⟨fun _ => ⟨⟨u.val % r, Nat.mod_lt _ hr⟩, rfl⟩, by intro _ h; cases h⟩
      | some v =>
        constructor
        · intro huv
          have hlt : (u + v).val < 2 * r := ZMod.val_lt (u + v)
          exact ⟨⟨(u + v).val / 2, by omega⟩, fun h => huv (congrArg some h), rfl⟩
        · rintro ⟨_, huv, _⟩; exact fun h => huv (Option.some.inj h)
  have hdis : ∀ i1 i2, i1 ≠ i2 → ∀ w1 w2, (P i1).Adj w1 w2 → ¬ (P i2).Adj w1 w2 := by
    intro i1 i2 hne w1 w2 h1 h2
    rw [hP_iff] at h1 h2
    cases w1 <;> cases w2
    · exact h1
    · exact hne (Fin.ext (h1.symm.trans h2))
    · exact hne (Fin.ext (h1.symm.trans h2))
    · exact hne (Fin.ext (h1.2.symm.trans h2.2))
  have hcardW : 3 ≤ Fintype.card W := by
    dsimp [W]; rw [Fintype.card_option, ZMod.card]; omega
  exact (HamDecomp.perm_iff _ r hcardW).mpr (HamDecomp.factorDecomp P hConn hTwo hcov hdis)

theorem part2_equipartite (V₁ V₂ : Type) [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (k : ℕ)
    (hm : 2 ≤ Fintype.card V₁) (hn : 1 ≤ Fintype.card V₂)
    (hk : (Fintype.card V₁ - 1) * Fintype.card V₂ = 2 * k) :
    HamDecomp.HasHamiltonDecomp (lexProd (⊤ : SimpleGraph V₁) (⊥ : SimpleGraph V₂)) k := by
  rcases Nat.even_or_odd (Fintype.card V₁) with hm_even | hm_odd
  · have hodd_m1 : Odd (Fintype.card V₁ - 1) := by
      obtain ⟨p, hp⟩ := hm_even
      exact ⟨p - 1, by omega⟩
    rcases Nat.even_or_odd (Fintype.card V₂) with hn_even | hn_odd
    · obtain ⟨q, hq⟩ := hn_even
      have hq1 : 1 ≤ q := by omega
      have hhd_cp := walecki_cocktail_party hm
      have hm1_ge1 : 1 ≤ Fintype.card V₁ - 1 := by omega
      obtain ⟨hcard2m, P, hisoP, hcovP, hdisP⟩ := decomp_into_cycles hm1_ge1 hhd_cp
      have : NeZero (Fintype.card (Fin (Fintype.card V₁) × Fin 2)) := ⟨by omega⟩
      let Qpart : Fin (Fintype.card V₁ - 1) →
          SimpleGraph ((Fin (Fintype.card V₁) × Fin 2) × Fin q) :=
        fun i => lexProd (P i) (⊥ : SimpleGraph (Fin q))
      have hQ_hd : ∀ i : Fin (Fintype.card V₁ - 1),
          HamDecomp.HasHamiltonDecomp (Qpart i) q := by
        intro i
        obtain ⟨ei⟩ := hisoP i
        have hA := lemma_A_empty_wreath hcard2m (Fin q) (by rw [Fintype.card_fin]; exact hq1)
        rw [Fintype.card_fin] at hA
        exact hd_of_iso (lexProdCongrIso ei Iso.refl) hA
      have hsup : HamDecomp.HasHamiltonDecomp
          (lexProd (lexProd (⊤ : SimpleGraph (Fin (Fintype.card V₁))) (⊥ : SimpleGraph (Fin 2)))
            (⊥ : SimpleGraph (Fin q)))
          (∑ _i : Fin (Fintype.card V₁ - 1), q) := by
        refine hd_fin_sup Qpart (fun _ => q) ?_ ?_ hQ_hd
        · rintro ⟨a1, a2⟩ ⟨b1, b2⟩
          have hc := hcovP a1 b1
          simp only [Qpart, lexProd_adj, bot_adj, and_false, or_false] at hc ⊢
          exact hc
        · intro i j hij ⟨a1, a2⟩ ⟨b1, b2⟩ hi hj
          simp only [Qpart, lexProd_adj, bot_adj, and_false, or_false] at hi hj
          exact hdisP i j hij a1 b1 hi hj
      have hsum_eq : (∑ _i : Fin (Fintype.card V₁ - 1), q) = k := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        have hk' : (Fintype.card V₁ - 1) * (2 * q) = 2 * k := by
          rw [show 2 * q = Fintype.card V₂ by omega]; exact hk
        nlinarith
      rw [hsum_eq] at hsup
      have h_assoc := hd_of_iso (lexProdAssocIso (⊤ : SimpleGraph (Fin (Fintype.card V₁)))
        (⊥ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph (Fin q))) hsup
      rw [lexProd_bot_bot] at h_assoc
      have eV1 : Fin (Fintype.card V₁) ≃ V₁ := (Fintype.equivFin V₁).symm
      have eV2 : Fin 2 × Fin q ≃ V₂ :=
        Fintype.equivOfCardEq (by
          rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
      let iso1 : (⊤ : SimpleGraph (Fin (Fintype.card V₁))) ≃g (⊤ : SimpleGraph V₁) :=
        { toEquiv := eV1, map_rel_iff' := by simp [eV1.injective.ne_iff] }
      let iso2 : (⊥ : SimpleGraph (Fin 2 × Fin q)) ≃g (⊥ : SimpleGraph V₂) :=
        { toEquiv := eV2, map_rel_iff' := by simp }
      exact hd_of_iso (lexProdCongrIso iso1 iso2) h_assoc
    · exfalso
      obtain ⟨a, ha⟩ := hodd_m1.mul hn_odd
      omega
  · obtain ⟨r, hr_eq⟩ := hm_odd
    have hr1 : 1 ≤ r := by omega
    have : NeZero (2 * r) := ⟨by omega⟩
    have : NeZero (Fintype.card V₁) := ⟨by omega⟩
    have hhd_w := walecki_odd hr1
    have eV1 : Option (ZMod (2 * r)) ≃ V₁ :=
      Fintype.equivOfCardEq (by
        rw [Fintype.card_option, ZMod.card]; omega)
    let iso1 : (⊤ : SimpleGraph (Option (ZMod (2 * r)))) ≃g (⊤ : SimpleGraph V₁) :=
      { toEquiv := eV1, map_rel_iff' := by simp [eV1.injective.ne_iff] }
    have hhd_top : HamDecomp.HasHamiltonDecomp (⊤ : SimpleGraph V₁) r :=
      hd_of_iso iso1 hhd_w
    obtain ⟨hcardV1, P, hisoP, hcovP, hdisP⟩ := decomp_into_cycles hr1 hhd_top
    let Qpart : Fin r → SimpleGraph (V₁ × V₂) :=
      fun i => lexProd (P i) (⊥ : SimpleGraph V₂)
    have hQ_hd : ∀ i : Fin r, HamDecomp.HasHamiltonDecomp (Qpart i) (Fintype.card V₂) := by
      intro i
      obtain ⟨ei⟩ := hisoP i
      exact hd_of_iso (lexProdCongrIso ei Iso.refl) (lemma_A_empty_wreath hcardV1 V₂ hn)
    have hsup : HamDecomp.HasHamiltonDecomp
        (lexProd (⊤ : SimpleGraph V₁) (⊥ : SimpleGraph V₂))
        (∑ _i : Fin r, Fintype.card V₂) := by
      refine hd_fin_sup Qpart (fun _ => Fintype.card V₂) ?_ ?_ hQ_hd
      · rintro ⟨a1, a2⟩ ⟨b1, b2⟩
        have hc := hcovP a1 b1
        simp only [Qpart, lexProd_adj, bot_adj, and_false, or_false] at hc ⊢
        exact hc
      · intro i j hij ⟨a1, a2⟩ ⟨b1, b2⟩ hi hj
        simp only [Qpart, lexProd_adj, bot_adj, and_false, or_false] at hi hj
        exact hdisP i j hij a1 b1 hi hj
    have hsum_eq : (∑ _i : Fin r, Fintype.card V₂) = k := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hm1_eq : Fintype.card V₁ - 1 = 2 * r := by omega
      rw [hm1_eq] at hk
      nlinarith
    rwa [hsum_eq] at hsup

end LexEquipartiteProof
