import Conjectures.AbelianCayleyHamilton.ProductAndQuotientEngine

namespace HamDecomp.StongProp2
open SimpleGraph

/-- Stong (1991), Definition 3 (p. 175): an orthogonal collection for a Hamilton decomposition
`π : Fin t → Equiv.Perm V` of `H`. -/
def HasOrthogonalCollection {V : Type} [Fintype V] [DecidableEq V] {t : ℕ}
    (π : Fin t → Equiv.Perm V) : Prop :=
  ∃ (last : Fin t) (ctr : Fin t → V) (e1 e2 : V),
    let P : Fin t → Finset V := fun i => {(π i)⁻¹ (ctr i), ctr i, π i (ctr i)}
    let E : Finset V :=
      if Odd (Fintype.card V) then {e1, π last e1}
      else {e1, π last e1, e2, π last e2}
    (Even (Fintype.card V) → Disjoint ({e1, π last e1} : Finset V) {e2, π last e2}) ∧
    (∀ i, i ≠ last → Disjoint (P i) E) ∧
    (∀ i j, i ≠ last → j ≠ last → i ≠ j → Disjoint (P i) (P j))

open HamDecomp.Extend (TwoAt pair except_edge)

/-- A colouring of the pattern on three layer types: `κ τ u v` is the colour of a
horizontal edge in layer type `τ`, `col γ v` that of the vertical edge at gap type `γ`. -/
structure Pat (k : ℕ) (V : Type) where
  κ : Fin 3 → V → V → Fin (k + 1)
  col : Fin 3 → V → Fin (k + 1)

section
variable {k : ℕ} {V : Type} (H : SimpleGraph V) (s : Pat k V) (d : Fin (k + 1))

def slot (τ : Fin 3) (v : V) : V ⊕ Fin 3 → Prop
  | .inl u => H.Adj v u ∧ s.κ τ v u = d
  | .inr γ => (τ = γ ∨ τ = γ + 1) ∧ s.col γ v = d

def TwoAll : Prop := ∀ d τ v, TwoAt (slot H s d τ v)

def Closed (p : Fin 3 → V → Prop) : Prop :=
  (∀ τ u v, H.Adj u v → s.κ τ u v = d → (p τ u ↔ p τ v)) ∧
  (∀ γ v, s.col γ v = d → (p γ v ↔ p (γ + 1) v))

def Conn : Prop := ∀ p, Closed H s d p → ∀ τ v τ' v', p τ v → p τ' v'

def Link : Prop := ∀ γ : Fin 3, γ ≠ 2 → ∀ q : V → Prop,
  (∀ u v, H.Adj u v → s.κ 1 u v = d → (q u ↔ q v)) →
  (∀ u, s.col γ u = d → q u) → ∀ v, q v

def Symm : Prop := ∀ τ u v, H.Adj u v → s.κ τ u v = s.κ τ v u

end

section lift
variable {k : ℕ} {V : Type} {H : SimpleGraph V} {s : Pat k V} {d : Fin (k + 1)} {m : ℕ}

def lay (m i : ℕ) : Fin 3 := if i = 0 then 0 else if i + 1 = m then 2 else 1
def gp (m i : ℕ) : Fin 3 := if i + 1 = m then 2 else if i % 2 = 0 then 0 else 1

lemma lay_mid {i : ℕ} (h0 : i ≠ 0) (h1 : i + 1 ≠ m) : lay m i = 1 := by simp [lay, h0, h1]
lemma lay_last {i : ℕ} (h0 : i ≠ 0) (h1 : i + 1 = m) : lay m i = 2 := by simp [lay, h0, h1]
lemma gp_last {i : ℕ} (h1 : i + 1 = m) : gp m i = 2 := by simp [gp, h1]
lemma gp_even {i : ℕ} (h1 : i + 1 ≠ m) (h : i % 2 = 0) : gp m i = 0 := by simp [gp, h1, h]
lemma gp_odd {i : ℕ} (h1 : i + 1 ≠ m) (h : i % 2 = 1) : gp m i = 1 := by simp [gp, h1, h]
lemma gp_ne {i : ℕ} (h1 : i + 1 ≠ m) : gp m i ≠ 2 := by
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · rw [gp_even h1 h]; decide
  · rw [gp_odd h1 h]; decide

lemma spread (hm : 3 ≤ m) (ho : m % 2 = 1) (hc : Conn H s d) (hl : Link H s d)
    (f : ℕ → V → Prop)
    (hh : ∀ i, i < m → ∀ u v, H.Adj u v → s.κ (lay m i) u v = d → (f i u ↔ f i v))
    (hv : ∀ i, i + 1 < m → ∀ v, s.col (gp m i) v = d → (f i v ↔ f (i + 1) v))
    (hw : ∀ v, s.col 2 v = d → (f (m - 1) v ↔ f 0 v)) :
    ∀ i v i' v', i < m → i' < m → f i v → f i' v' := by
  have mid : ∀ k, k + 2 < m → ∀ v, f (k + 1) v ↔ f 1 v := by
    intro k
    induction k with
    | zero => intro _ v; exact Iff.rfl
    | succ k ih =>
      intro hk v
      rw [← ih (by omega) v]
      have hg : gp m (k + 1) ≠ 2 := gp_ne (by omega)
      refine (hl (gp m (k + 1)) hg (fun v => f (k + 1) v ↔ f (k + 1 + 1) v) ?_ ?_ v).symm
      · intro u w huw hκ
        have h1 := hh (k + 1) (by omega) u w huw (by
          rwa [lay_mid (by omega) (by omega)])
        have h2 := hh (k + 1 + 1) (by omega) u w huw (by
          rwa [lay_mid (by omega) (by omega)])
        change (_ ↔ _) ↔ (_ ↔ _)
        rw [h1, h2]
      · intro u hu
        exact hv (k + 1) (by omega) u hu
  let P : Fin 3 → V → Prop := fun τ => ![f 0, f 1, f (m - 1)] τ
  have hP : Closed H s d P := by
    constructor
    · intro τ u v huv hκ
      fin_cases τ
      · exact hh 0 (by omega) u v huv hκ
      · refine hh 1 (by omega) u v huv ?_
        rwa [lay_mid (by omega) (by omega)]
      · refine hh (m - 1) (by omega) u v huv ?_
        rwa [lay_last (by omega) (by omega)]
    · intro γ v hγ
      fin_cases γ
      · refine hv 0 (by omega) v ?_
        rwa [gp_even (by omega) (by omega)]
      · change f 1 v ↔ f (m - 1) v
        have h1 := mid (m - 3) (by omega) v
        have h2 := hv (m - 3 + 1) (by omega) v (by
          rwa [gp_odd (by omega) (by omega)])
        rw [show m - 3 + 1 + 1 = m - 1 by omega] at h2
        exact h1.symm.trans h2
      · exact hw v hγ
  have hall := hc P hP
  have hrep : ∀ i, i < m → ∃ τ, ∀ v, f i v ↔ P τ v := by
    intro i hi
    by_cases h0 : i = 0
    · subst h0; exact ⟨0, fun v => Iff.rfl⟩
    · by_cases h2 : i + 1 = m
      · obtain rfl : i = m - 1 := by omega
        exact ⟨2, fun v => Iff.rfl⟩
      · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
        exact ⟨1, fun v => mid k (by omega) v⟩
  intro i v i' v' hi hi' hf
  obtain ⟨τ, h1⟩ := hrep i hi
  obtain ⟨τ', h2⟩ := hrep i' hi'
  exact (h2 v').2 (hall τ v τ' v' ((h1 v).1 hf))

def up (m : ℕ) (i j : Fin m) : Prop := i.val + 1 = j.val ∨ (i.val + 1 = m ∧ j.val = 0)

/-- the colour class `d` in the product with a cycle of length `m` -/
def fac (H : SimpleGraph V) (s : Pat k V) (hs : Symm H s) (d : Fin (k + 1)) (m : ℕ) (hm : 3 ≤ m) :
    SimpleGraph (Fin m × V) where
  Adj a b := (a.1 = b.1 ∧ H.Adj a.2 b.2 ∧ s.κ (lay m a.1) a.2 b.2 = d) ∨
    (a.2 = b.2 ∧ ((up m a.1 b.1 ∧ s.col (gp m a.1) a.2 = d) ∨
      (up m b.1 a.1 ∧ s.col (gp m b.1) a.2 = d)))
  symm := ⟨by
    rintro ⟨i, u⟩ ⟨j, v⟩ h
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · left
      dsimp only at h1 h2 h3 ⊢
      subst h1
      exact ⟨rfl, h2.symm, by rw [← hs _ _ _ h2]; exact h3⟩
    · right
      dsimp only at h1 h2 ⊢
      subst h1
      exact ⟨rfl, h2.symm⟩⟩
  loopless := ⟨by
    rintro ⟨i, u⟩ h
    rcases h with ⟨_, h2, _⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩
    · exact h2.ne rfl
    · unfold up at h; dsimp only at h; omega
    · unfold up at h; dsimp only at h; omega⟩

lemma two_transfer {I W : Type} (p : I → Prop) (q : W → Prop) (f : I → W) (h : TwoAt p)
    (inj : ∀ a b, p a → p b → f a = f b → a = b) (eqv : ∀ y, q y ↔ ∃ i, p i ∧ y = f i) :
    TwoAt q := by
  obtain ⟨a, b, hab, he⟩ := h
  have pa := (he a).2 (Or.inl rfl)
  have pb := (he b).2 (Or.inr rfl)
  refine ⟨f a, f b, fun e => hab (inj a b pa pb e), ?_⟩
  intro y
  rw [eqv]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rcases (he i).1 hi with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨a, pa, rfl⟩
    · exact ⟨b, pb, rfl⟩

lemma fac_two (hm : 3 ≤ m) (ho : m % 2 = 1) (hs : Symm H s) (h2 : TwoAll H s) :
    Two (fac H s hs d m hm) := by
  rintro ⟨i, v⟩
  let nx : Fin m := ⟨if i.val + 1 = m then 0 else i.val + 1, by split_ifs <;> omega⟩
  let pr : Fin m := ⟨if i.val = 0 then m - 1 else i.val - 1, by split_ifs <;> omega⟩
  have hnx : ∀ j : Fin m, up m i j ↔ j = nx := by
    intro j; unfold up; rw [Fin.ext_iff]; simp only [nx]; split_ifs <;> omega
  have hpr : ∀ j : Fin m, up m j i ↔ j = pr := by
    intro j; unfold up; rw [Fin.ext_iff]; simp only [pr]; split_ifs <;> omega
  have hne : nx ≠ pr := by
    intro h; rw [Fin.ext_iff] at h; simp only [nx, pr] at h; split_ifs at h <;> omega
  have hix : i ≠ nx := by
    intro h; rw [Fin.ext_iff] at h; simp only [nx] at h; split_ifs at h <;> omega
  have hip : i ≠ pr := by
    intro h; rw [Fin.ext_iff] at h; simp only [pr] at h; split_ifs at h <;> omega
  have hgg : gp m i ≠ gp m pr := by
    unfold gp; simp only [pr]; split_ifs <;> omega
  have ht : ∀ γ : Fin 3, (lay m i = γ ∨ lay m i = γ + 1) ↔ (γ = gp m i ∨ γ = gp m pr) := by
    unfold gp lay; simp only [pr]
    split_ifs <;> omega
  refine two_transfer (slot H s d (lay m i) v) _
    (fun r => match r with
      | .inl u => (i, u)
      | .inr γ => (if γ = gp m i then nx else pr, v)) (h2 d (lay m i) v) ?_ ?_
  · rintro (u | γ) (w | δ) ha hb hab
    · simp only [Prod.mk.injEq, true_and] at hab; rw [hab]
    · simp only [Prod.mk.injEq] at hab
      exfalso
      split_ifs at hab
      · exact hix hab.1
      · exact hip hab.1
    · simp only [Prod.mk.injEq] at hab
      exfalso
      split_ifs at hab
      · exact hix hab.1.symm
      · exact hip hab.1.symm
    · simp only [Prod.mk.injEq, and_true] at hab
      have h1 := (ht γ).1 ha.1
      have h3 := (ht δ).1 hb.1
      congr 1
      split_ifs at hab with e1 e2 e2
      · rw [e1, e2]
      · exact absurd hab hne
      · exact absurd hab.symm hne
      · rw [h1.resolve_left e1, h3.resolve_left e2]
  · rintro ⟨j, u⟩
    constructor
    · rintro (⟨h1, h3, h4⟩ | ⟨h1, h3⟩)
      · dsimp only at h1 h3 h4
        subst h1
        exact ⟨.inl u, ⟨h3, h4⟩, rfl⟩
      · dsimp only at h1 h3
        subst h1
        rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · refine ⟨.inr (gp m i), ⟨(ht _).2 (Or.inl rfl), h4⟩, ?_⟩
          simp only [↓reduceIte]
          rw [(hnx j).1 h3]
        · obtain rfl := (hpr j).1 h3
          refine ⟨.inr (gp m pr), ⟨(ht _).2 (Or.inr rfl), h4⟩, ?_⟩
          simp only [hgg.symm, ↓reduceIte]
    · rintro ⟨u' | γ, h1, h3⟩
      · simp only [Prod.mk.injEq] at h3
        obtain ⟨rfl, rfl⟩ := h3
        exact Or.inl ⟨rfl, h1.1, h1.2⟩
      · simp only [Prod.mk.injEq] at h3
        obtain ⟨h3, rfl⟩ := h3
        right
        refine ⟨rfl, ?_⟩
        dsimp only
        rcases (ht γ).1 h1.1 with h4 | h4
        · left
          rw [h4] at h3
          simp only [↓reduceIte] at h3
          exact ⟨(hnx j).2 h3, by rw [← h4]; exact h1.2⟩
        · right
          rw [h4] at h3
          simp only [hgg.symm, ↓reduceIte] at h3
          subst h3
          exact ⟨(hpr pr).2 rfl, by rw [← h4]; exact h1.2⟩

lemma fac_connected [Nonempty V] (hm : 3 ≤ m) (ho : m % 2 = 1) (hs : Symm H s)
    (hc : Conn H s d) (hl : Link H s d) : (fac H s hs d m hm).Connected := by
  have key : ∀ a b, (fac H s hs d m hm).Reachable a b := by
    intro a b
    let f : ℕ → V → Prop := fun i v => ∃ h : i < m, (fac H s hs d m hm).Reachable a (⟨i, h⟩, v)
    have adj : ∀ i j u v (hi : i < m) (hj : j < m),
        (fac H s hs d m hm).Adj (⟨i, hi⟩, u) (⟨j, hj⟩, v) → (f i u ↔ f j v) := by
      intro i j u v hi hj h
      constructor
      · rintro ⟨_, h1⟩; exact ⟨hj, h1.trans h.reachable⟩
      · rintro ⟨_, h1⟩; exact ⟨hi, h1.trans h.symm.reachable⟩
    have := spread hm ho hc hl f
      (fun i hi u v huv hκ => adj i i u v hi hi (Or.inl ⟨rfl, huv, hκ⟩))
      (fun i hi v hv => adj i (i + 1) v v (by omega) hi
        (Or.inr ⟨rfl, Or.inl ⟨Or.inl rfl, hv⟩⟩))
      (fun v hv => adj (m - 1) 0 v v (by omega) (by omega)
        (Or.inr ⟨rfl, Or.inl ⟨Or.inr ⟨(by omega : m - 1 + 1 = m), rfl⟩, by
          change s.col (gp m (m - 1)) v = d; rwa [gp_last (by omega)]⟩⟩))
      a.1 a.2 b.1 b.2 a.1.isLt b.1.isLt ⟨a.1.isLt, Reachable.refl _⟩
    exact this.2
  have : Nonempty (Fin m × V) := ⟨(⟨0, by omega⟩, Classical.arbitrary V)⟩
  exact ⟨key⟩

/-- three layers suffice: the pattern gives a decomposition for every odd `m` -/
theorem lift [Fintype V] [Nonempty V] (hm : 3 ≤ m) (ho : m % 2 = 1) (hs : Symm H s)
    (h2 : TwoAll H s) (hc : ∀ d, Conn H s d) (hl : ∀ d, Link H s d) :
    PermDecomp (boxProd (cycleGraph m) H) (k + 1) := by
  refine factorDecomp (fun d => fac H s hs d m hm)
    (fun d => fac_connected hm ho hs (hc d) (hl d)) (fun d => fac_two hm ho hs h2) ?_ ?_
  · rintro ⟨i, u⟩ ⟨j, v⟩
    rw [boxProd_adj, HamDecomp.Extend.cycle_iff hm]
    dsimp only
    constructor
    · rintro (⟨h1, h3⟩ | ⟨h1, h3⟩)
      · subst h3
        by_cases h : up m i j
        · exact ⟨s.col (gp m i) u, Or.inr ⟨rfl, Or.inl ⟨h, rfl⟩⟩⟩
        · refine ⟨s.col (gp m j) u, Or.inr ⟨rfl, Or.inr ⟨?_, rfl⟩⟩⟩
          unfold up at h ⊢
          dsimp only
          omega
      · subst h3
        exact ⟨s.κ (lay m i) u v, Or.inl ⟨rfl, h1, rfl⟩⟩
    · rintro ⟨d, ⟨h1, h3, _⟩ | ⟨h1, ⟨h3, _⟩ | ⟨h3, _⟩⟩⟩
      · exact Or.inr ⟨h3, h1⟩
      · refine Or.inl ⟨?_, h1⟩
        unfold up at h3; dsimp only at h3; omega
      · refine Or.inl ⟨?_, h1⟩
        unfold up at h3; dsimp only at h3; omega
  · rintro d e hde ⟨i, u⟩ ⟨j, v⟩ h h'
    rcases h with ⟨h1, h3, h4⟩ | ⟨h1, h3⟩
    · rcases h' with ⟨_, _, h5⟩ | ⟨h5, _⟩
      · exact hde (h4.symm.trans h5)
      · exact h3.ne h5
    · rcases h' with ⟨_, h5, _⟩ | ⟨_, h5⟩
      · exact h5.ne h1
      · rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rcases h5 with ⟨h5, h6⟩ | ⟨h5, h6⟩
        · exact hde (h4.symm.trans h6)
        · unfold up at h3 h5; dsimp only at h3 h5; omega
        · unfold up at h3 h5; dsimp only at h3 h5; omega
        · exact hde (h4.symm.trans h6)

end lift

section swap
variable {k : ℕ} {V : Type} {H : SimpleGraph V}

open Classical in
/-- exchange colours `0` and `c` on the 4-cycle over the edge `ab` at gap type `γ` -/
noncomputable def sw (γ : Fin 3) (c : Fin (k + 1)) (a b : V) (s : Pat k V) : Pat k V where
  κ τ u v := if (τ = γ ∨ τ = γ + 1) ∧ pair a b u v then 0 else s.κ τ u v
  col δ v := if δ = γ ∧ (v = a ∨ v = b) then c else s.col δ v

noncomputable def psw (c : Fin (k + 1)) (x y z : V) (s : Pat k V) : Pat k V := sw 1 c y z (sw 0 c x y s)

open Classical in
lemma sw_comm (γ : Fin 3) (c : Fin (k + 1)) (a b : V) (s : Pat k V) : sw γ c a b s = sw γ c b a s := by
  refine congrArg₂ Pat.mk ?_ ?_
  · funext τ u v
    have h1 : pair a b u v ↔ pair b a u v := by unfold pair; tauto
    exact ite_congr (propext (and_congr_right fun _ => h1)) (fun _ => rfl) fun _ => rfl
  · funext δ v
    exact ite_congr (propext (and_congr_right fun _ => or_comm)) (fun _ => rfl) fun _ => rfl

/-- the 4-cycle can be exchanged -/
def Sq (s : Pat k V) (γ : Fin 3) (c : Fin (k + 1)) (a b : V) : Prop :=
  s.col γ a = 0 ∧ s.col γ b = 0 ∧ ∀ τ, (τ = γ ∨ τ = γ + 1) → s.κ τ a b = c ∧ s.κ τ b a = c

lemma Sq.comm {s : Pat k V} {γ c a b} (h : Sq s γ c a b) : Sq s γ c b a :=
  ⟨h.2.1, h.1, fun τ hτ => ⟨(h.2.2 τ hτ).2, (h.2.2 τ hτ).1⟩⟩

lemma two_congr {W : Type} {p q : W → Prop} (e : W ≃ W) (hp : TwoAt p)
    (h : ∀ r, q r ↔ p (e r)) : TwoAt q := by
  obtain ⟨a, b, hab, he⟩ := hp
  refine ⟨e.symm a, e.symm b, fun h => hab (e.symm.injective h), ?_⟩
  intro r
  rw [h, he, Equiv.eq_symm_apply, Equiv.eq_symm_apply]

open Classical in
lemma sw_symm {s : Pat k V} (hs : Symm H s) (γ : Fin 3) (c : Fin (k + 1)) (a b : V) :
    Symm H (sw γ c a b s) := by
  intro τ u v huv
  have h1 : pair a b u v ↔ pair a b v u := by unfold pair; tauto
  exact ite_congr (propext (and_congr_right fun _ => h1)) (fun _ => rfl) fun _ => hs τ u v huv

lemma sw_two_aux {s : Pat k V} (h2 : TwoAll H s) {γ : Fin 3} {c : Fin (k + 1)} {a b : V}
    (hab : H.Adj a b) (h : Sq s γ c a b) (d : Fin (k + 1)) (τ : Fin 3) (hτ : τ = γ ∨ τ = γ + 1) :
    TwoAt (slot H (sw γ c a b s) d τ a) := by
  classical
  refine two_congr (Equiv.swap (Sum.inl b) (Sum.inr γ)) (h2 d τ a) ?_
  have hne := hab.ne
  rintro (u | δ)
  · by_cases hu : u = b
    · subst hu
      rw [Equiv.swap_apply_left]
      simp only [slot, sw, pair, hτ, hab, h.1, true_and, and_self, true_or, ↓reduceIte]
    · rw [Equiv.swap_apply_of_ne_of_ne (by simpa using hu) (by simp)]
      simp only [slot, sw, pair, hu, hne, and_false, false_and, or_self, ↓reduceIte]
  · by_cases hu : δ = γ
    · subst hu
      rw [Equiv.swap_apply_right]
      simp only [slot, sw, hτ, hab, (h.2.2 τ hτ).1, true_and, true_or, ↓reduceIte]
    · rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using hu)]
      simp only [slot, sw, hu, false_and, ↓reduceIte]

lemma sw_two {s : Pat k V} (h2 : TwoAll H s) {γ : Fin 3} {c : Fin (k + 1)} {a b : V}
    (hab : H.Adj a b) (h : Sq s γ c a b) : TwoAll H (sw γ c a b s) := by
  intro d τ v
  by_cases hτ : τ = γ ∨ τ = γ + 1
  · by_cases ha : v = a
    · subst ha; exact sw_two_aux h2 hab h d τ hτ
    · by_cases hb : v = b
      · subst hb
        rw [sw_comm]
        exact sw_two_aux h2 hab.symm h.comm d τ hτ
      · refine two_congr (Equiv.refl _) (h2 d τ v) ?_
        rintro (u | δ)
        · simp only [slot, sw, pair, ha, hb, false_and, or_self, and_false, ↓reduceIte,
            Equiv.refl_apply]
        · simp only [slot, sw, ha, hb, or_self, and_false, ↓reduceIte, Equiv.refl_apply]
  · refine two_congr (Equiv.refl _) (h2 d τ v) ?_
    rintro (u | δ)
    · simp only [slot, sw, hτ, false_and, ↓reduceIte, Equiv.refl_apply]
    · by_cases hδ : δ = γ
      · subst hδ
        simp only [slot, hτ, false_and, Equiv.refl_apply]
      · simp only [slot, sw, hδ, false_and, ↓reduceIte, Equiv.refl_apply]

/-- colour class `d` is the same in `s` and `t` -/
def SameC (H : SimpleGraph V) (s t : Pat k V) (d : Fin (k + 1)) : Prop :=
  (∀ τ u v, H.Adj u v → (t.κ τ u v = d ↔ s.κ τ u v = d)) ∧ ∀ γ v, (t.col γ v = d ↔ s.col γ v = d)

lemma SameC.trans {s t r : Pat k V} {d} (h : SameC H s t d) (h' : SameC H t r d) : SameC H s r d :=
  ⟨fun τ u v e => (h'.1 τ u v e).trans (h.1 τ u v e), fun γ v => (h'.2 γ v).trans (h.2 γ v)⟩

lemma SameC.conn {s t : Pat k V} {d} (h : SameC H s t d) (hc : Conn H s d) : Conn H t d := by
  intro p hp
  exact hc p ⟨fun τ u v e hκ => hp.1 τ u v e ((h.1 τ u v e).2 hκ),
    fun γ v hv => hp.2 γ v ((h.2 γ v).2 hv)⟩

lemma SameC.link {s t : Pat k V} {d} (h : SameC H s t d) (hc : Link H s d) : Link H t d := by
  intro γ hγ q h1 h2
  exact hc γ hγ q (fun u v e hκ => h1 u v e ((h.1 1 u v e).2 hκ)) fun u hu => h2 u ((h.2 γ u).2 hu)

lemma sw_same {s : Pat k V} {γ : Fin 3} {c d : Fin (k + 1)} {a b : V} (h : Sq s γ c a b)
    (h0 : d ≠ 0) (hc : d ≠ c) : SameC H s (sw γ c a b s) d := by
  constructor
  · intro τ u v _
    simp only [sw]
    split_ifs with h1
    · obtain ⟨h1, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h1
      · rw [(h.2.2 τ h1).1]
        exact ⟨fun e => (h0 e.symm).elim, fun e => (hc e.symm).elim⟩
      · rw [(h.2.2 τ h1).2]
        exact ⟨fun e => (h0 e.symm).elim, fun e => (hc e.symm).elim⟩
    · exact Iff.rfl
  · intro δ v
    simp only [sw]
    split_ifs with h1
    · obtain ⟨rfl, rfl | rfl⟩ := h1
      · rw [h.1]
        exact ⟨fun e => (hc e.symm).elim, fun e => (h0 e.symm).elim⟩
      · rw [h.2.1]
        exact ⟨fun e => (hc e.symm).elim, fun e => (h0 e.symm).elim⟩
    · exact Iff.rfl

/-- a path of `K` ready for two exchanges -/
structure Ready (s : Pat k V) (K : SimpleGraph V) (c : Fin (k + 1)) (x y z : V) : Prop where
  xy : K.Adj x y
  yz : K.Adj y z
  xz : x ≠ z
  hor : ∀ τ u v, K.Adj u v → s.κ τ u v = c
  ex : s.col 0 x = 0
  ey : s.col 0 y = 0
  oy : s.col 1 y = 0
  oz : s.col 1 z = 0

lemma Ready.sq0 {s : Pat k V} {K c x y z} (h : Ready s K c x y z) : Sq s 0 c x y :=
  ⟨h.ex, h.ey, fun τ _ => ⟨h.hor τ _ _ h.xy, h.hor τ _ _ h.xy.symm⟩⟩

lemma Ready.sq1 {s : Pat k V} {K c x y z} (h : Ready s K c x y z) : Sq (sw 0 c x y s) 1 c y z := by
  have h1 := h.xy.ne
  have h2 := h.yz.ne
  have h3 := h.xz
  refine ⟨?_, ?_, fun τ _ => ?_⟩
  · simpa only [sw, Fin.isValue, one_ne_zero, false_and, ↓reduceIte] using h.oy
  · simpa only [sw, Fin.isValue, one_ne_zero, false_and, ↓reduceIte] using h.oz
  · simp only [sw, pair, h1.symm, h3.symm, h2.symm, and_false, false_and, or_self, ↓reduceIte,
      h.hor τ _ _ h.yz, h.hor τ _ _ h.yz.symm, and_self]

lemma psw_symm {s : Pat k V} (hs : Symm H s) (c : Fin (k + 1)) (x y z : V) : Symm H (psw c x y z s) :=
  sw_symm (sw_symm hs _ _ _ _) _ _ _ _

lemma Ready.two {s : Pat k V} {K c x y z} (h : Ready s K c x y z) (hK : ∀ u v, K.Adj u v → H.Adj u v)
    (h2 : TwoAll H s) : TwoAll H (psw c x y z s) :=
  sw_two (sw_two h2 (hK _ _ h.xy) h.sq0) (hK _ _ h.yz) h.sq1

lemma Ready.same {s : Pat k V} {K c x y z} (h : Ready s K c x y z) {d : Fin (k + 1)} (h0 : d ≠ 0)
    (hc : d ≠ c) : SameC H s (psw c x y z s) d :=
  (sw_same h.sq0 h0 hc).trans (sw_same h.sq1 h0 hc)

open Classical in
/-- explicit form of the exchanged pattern -/
lemma psw_κ_zero {s : Pat k V} {c x y z τ u v} : (psw c x y z s).κ τ u v =
    if (τ ≠ 0 ∧ pair y z u v) ∨ (τ ≠ 2 ∧ pair x y u v) then 0 else s.κ τ u v := by
  simp only [psw, sw]
  fin_cases τ <;> by_cases h1 : pair y z u v <;> by_cases h2 : pair x y u v <;> simp [h1, h2]

open Classical in
lemma psw_col {s : Pat k V} {c x y z γ v} : (psw c x y z s).col γ v =
    if (γ = 1 ∧ (v = y ∨ v = z)) ∨ (γ = 0 ∧ (v = x ∨ v = y)) then c else s.col γ v := by
  simp only [psw, sw]
  fin_cases γ <;> simp

variable [Fintype V] {K : SimpleGraph V}

lemma new_colour {s : Pat k V} {c : Fin (k + 1)} {x y z : V} (h : Ready s K c x y z)
    (hK : ∀ u v, K.Adj u v → H.Adj u v) (kc : K.Connected) (kt : Two K) :
    Conn H (psw c x y z s) c ∧ Link H (psw c x y z s) c := by
  have h1 := h.xy.ne
  have h2 := h.yz.ne
  have h3 := h.xz
  have hN : ∀ v, K.Adj y v ↔ v = x ∨ v = z := kt.neighbors h.xy.symm h.yz h3
  have hor : ∀ τ u v, K.Adj u v → ¬ ((τ ≠ 0 ∧ pair y z u v) ∨ (τ ≠ 2 ∧ pair x y u v)) →
      (psw c x y z s).κ τ u v = c := by
    intro τ u v e hn
    rw [psw_κ_zero, ite_eq_right_of_eq_false _ _ (eq_false hn)]
    exact h.hor τ u v e
  -- middle layer: everything but `y` is joined
  have mid : ∀ q : V → Prop, (∀ u v, K.Adj u v → ¬ pair x y u v → ¬ pair y z u v → (q u ↔ q v)) →
      ∀ u v, u ≠ y → v ≠ y → q u → q v := by
    intro q hq u v hu hv hqu
    classical
    have := except_edge kc kt y z (fun w => if w = y then q x else q w)
      ⟨u, by simpa only [hu, ↓reduceIte] using hqu⟩ (by
        intro a b hab hn ha
        by_cases hay : a = y
        · subst hay
          rcases (hN b).1 hab with rfl | rfl
          · simpa only [h1, ↓reduceIte] using ha
          · exact (hn (Or.inl ⟨rfl, rfl⟩)).elim
        · by_cases hby : b = y
          · subst hby
            rcases (hN a).1 hab.symm with rfl | rfl
            · simpa only [h1, ↓reduceIte] using ha
            · exact (hn (Or.inr ⟨rfl, rfl⟩)).elim
          · simp only [hay, hby, ↓reduceIte] at ha ⊢
            refine (hq a b hab ?_ hn).1 ha
            rintro (⟨_, e⟩ | ⟨e, _⟩)
            · exact hby e
            · exact hay e) v
    simpa only [hv, ↓reduceIte] using this
  constructor
  · intro p hp
    have p0 : ∀ u v, p 0 u → p 0 v := fun u v hu =>
      except_edge kc kt x y (p 0) ⟨u, hu⟩ (fun a b hab hn ha =>
        (hp.1 0 a b (hK _ _ hab) (hor 0 a b hab (by
          rintro (⟨e, _⟩ | ⟨_, e⟩)
          · exact e rfl
          · exact hn e))).1 ha) v
    have p2 : ∀ u v, p 2 u → p 2 v := fun u v hu =>
      except_edge kc kt y z (p 2) ⟨u, hu⟩ (fun a b hab hn ha =>
        (hp.1 2 a b (hK _ _ hab) (hor 2 a b hab (by
          rintro (⟨_, e⟩ | ⟨e, _⟩)
          · exact hn e
          · exact e rfl))).1 ha) v
    have p1 := mid (p 1) (fun a b hab e1 e2 => hp.1 1 a b (hK _ _ hab) (hor 1 a b hab (by
      rintro (⟨_, e⟩ | ⟨_, e⟩)
      · exact e2 e
      · exact e1 e)))
    have vx : p 0 x ↔ p 1 x := hp.2 0 x (by rw [psw_col]; simp)
    have vy : p 0 y ↔ p 1 y := hp.2 0 y (by rw [psw_col]; simp)
    have wy : p 1 y ↔ p 2 y := hp.2 1 y (by rw [psw_col]; simp)
    have wz : p 1 z ↔ p 2 z := hp.2 1 z (by rw [psw_col]; simp)
    have key : ∀ τ v, p τ v ↔ p 0 y := by
      have k0 : ∀ v, p 0 v ↔ p 0 y := fun v => ⟨p0 v y, p0 y v⟩
      have k2 : ∀ v, p 2 v ↔ p 0 y := fun v => by
        rw [vy, wy]; exact ⟨p2 v y, p2 y v⟩
      intro τ v
      fin_cases τ
      · exact k0 v
      · change p 1 v ↔ _
        by_cases hv : v = y
        · rw [hv, vy]
        · rw [← k0 x, vx]
          exact ⟨p1 v x hv h1, p1 x v h1 hv⟩
      · exact k2 v
    intro τ v τ' v' hh
    exact (key τ' v').2 ((key τ v).1 hh)
  · intro γ hγ q h4 h5 v
    have m1 := mid q (fun a b hab e1 e2 => h4 a b (hK _ _ hab) (hor 1 a b hab (by
      rintro (⟨_, e⟩ | ⟨_, e⟩)
      · exact e2 e
      · exact e1 e)))
    have hy : q y := h5 y (by rw [psw_col]; fin_cases γ <;> simp at hγ ⊢)
    by_cases hv : v = y
    · rw [hv]; exact hy
    · fin_cases γ
      · exact m1 x v h1 hv (h5 x (by rw [psw_col]; simp))
      · exact m1 z v h2.symm hv (h5 z (by rw [psw_col]; simp))
      · exact (hγ rfl).elim

end swap

/-! ### the base pattern in numbers -/

def nxt (n c : ℕ) : ℕ := if c + 1 = n then 0 else c + 1

/-- vertical edges of colour `0` -/
def vA (j : ℕ) (γ : Fin 3) (c : ℕ) : Prop :=
  (γ = 0 ∧ c ≠ 1 ∧ c ≠ j + 1) ∨ (γ = 1 ∧ c ≠ 0 ∧ c ≠ j) ∨ (γ = 2 ∧ (c = j ∨ c = j + 1))

/-- horizontal edges `c → c + 1` of colour `0` -/
def hA (j : ℕ) (τ : Fin 3) (c : ℕ) : Prop :=
  c = 0 ∨ (τ = 1 ∧ c = j) ∨ (τ = 0 ∧ ((c < j ∧ c % 2 = 1) ∨ (j < c ∧ c % 2 = 0))) ∨
    (τ = 2 ∧ ((c < j ∧ c % 2 = 0) ∨ (j < c ∧ c % 2 = 1)))

def Par (n j : ℕ) : Prop := (n % 2 = 1 ∧ j = n) ∨ (n % 2 = 0 ∧ j % 2 = 1 ∧ j + 2 < n)

lemma vA0 {j c} : vA j 0 c ↔ c ≠ 1 ∧ c ≠ j + 1 := by simp [vA]
lemma vA1 {j c} : vA j 1 c ↔ c ≠ 0 ∧ c ≠ j := by simp [vA]
lemma vA2 {j c} : vA j 2 c ↔ c = j ∨ c = j + 1 := by simp [vA]
lemma hA0 {j c} : hA j 0 c ↔ c = 0 ∨ (c < j ∧ c % 2 = 1) ∨ (j < c ∧ c % 2 = 0) := by simp [hA]
lemma hA1 {j c} : hA j 1 c ↔ c = 0 ∨ c = j := by simp [hA]
lemma hA2 {j c} : hA j 2 c ↔ c = 0 ∨ (c < j ∧ c % 2 = 0) ∨ (j < c ∧ c % 2 = 1) := by simp [hA]

lemma nxt_lt {n c : ℕ} (h : c + 1 < n) : nxt n c = c + 1 := by unfold nxt; split_ifs <;> omega
lemma nxt_last {n c : ℕ} (h : c + 1 = n) : nxt n c = 0 := by unfold nxt; split_ifs; rfl

section numbers
variable {n j : ℕ}

lemma up3 {a b c r : Prop} (h : a ↔ r) (e : a ↔ b) (o : b ↔ c) :
    (a ↔ r) ∧ (b ↔ r) ∧ (c ↔ r) := ⟨h, e.symm.trans h, o.symm.trans (e.symm.trans h)⟩
lemma dn3 {a b c r : Prop} (h : c ↔ r) (e : a ↔ b) (o : b ↔ c) :
    (a ↔ r) ∧ (b ↔ r) ∧ (c ↔ r) := ⟨e.trans (o.trans h), o.trans h, h⟩
lemma all3 {P : Fin 3 → ℕ → Prop} {c : ℕ} {r : Prop}
    (h : (P 0 c ↔ r) ∧ (P 1 c ↔ r) ∧ (P 2 c ↔ r)) (τ : Fin 3) : P τ c ↔ r := by
  fin_cases τ
  · exact h.1
  · exact h.2.1
  · exact h.2.2

lemma connA (hn : 4 ≤ n) (hp : Par n j) (P : Fin 3 → ℕ → Prop)
    (h : ∀ τ c, c < n → hA j τ c → (P τ c ↔ P τ (nxt n c)))
    (v : ∀ γ c, c < n → vA j γ c → (P γ c ↔ P (γ + 1) c)) :
    ∀ c, c < n → ∀ τ, (P τ c ↔ P 0 1) := by
  have E : ∀ c, c < n → c ≠ 1 → c ≠ j + 1 → (P 0 c ↔ P 1 c) := fun c h1 h2 h3 =>
    v 0 c h1 (vA0.2 ⟨h2, h3⟩)
  have O : ∀ c, c < n → c ≠ 0 → c ≠ j → (P 1 c ↔ P 2 c) := fun c h1 h2 h3 =>
    v 1 c h1 (vA1.2 ⟨h2, h3⟩)
  have W : ∀ c, c < n → (c = j ∨ c = j + 1) → (P 2 c ↔ P 0 c) := fun c h1 h2 =>
    v 2 c h1 (vA2.2 h2)
  have key : ∀ c, 1 ≤ c → c < n → (P 0 c ↔ P 0 1) ∧ (P 1 c ↔ P 0 1) ∧ (P 2 c ↔ P 0 1) := by
    have z : ∀ τ, P τ 0 ↔ P τ 1 := fun τ => by
      have := h τ 0 (by omega) (Or.inl rfl)
      rwa [nxt_lt (by omega)] at this
    have e0 := E 0 (by omega) (by omega) (by omega)
    have z0 := z 0
    have z1 := z 1
    intro c hc
    induction c, hc using Nat.le_induction with
    | base =>
      intro h1
      by_cases hj : j = 1
      · have w := W 1 h1 (by omega)
        exact ⟨Iff.rfl, z1.symm.trans (e0.symm.trans z0), w⟩
      · have o := O 1 h1 (by omega) (by omega)
        have t := z1.symm.trans (e0.symm.trans z0)
        exact ⟨Iff.rfl, t, o.symm.trans t⟩
    | succ c hc ih =>
      intro h1
      have ih := ih (by omega)
      have hh : ∀ τ, hA j τ c → (P τ c ↔ P τ (c + 1)) := fun τ hτ => by
        have := h τ c (by omega) hτ
        rwa [nxt_lt h1] at this
      by_cases h2 : c + 1 = j
      · have a1 := hh 2 (hA2.2 (by unfold Par at hp; omega))
        have a2 := W (c + 1) h1 (by omega)
        have a3 := E (c + 1) h1 (by omega) (by omega)
        have t2 := a1.symm.trans ih.2.2
        have t0 := a2.symm.trans t2
        exact ⟨t0, a3.symm.trans t0, t2⟩
      · by_cases h3 : c = j
        · have a1 := hh 1 (hA1.2 (by omega))
          have a2 := W (c + 1) h1 (by omega)
          have a3 := O (c + 1) h1 (by omega) (by omega)
          have t1 := a1.symm.trans ih.2.1
          have t2 := a3.symm.trans t1
          exact ⟨a2.symm.trans t2, t1, t2⟩
        · have a2 := E (c + 1) h1 (by omega) (by omega)
          have a3 := O (c + 1) h1 (by omega) (by omega)
          by_cases h4 : hA j 0 c
          · exact up3 ((hh 0 h4).symm.trans ih.1) a2 a3
          · exact dn3 ((hh 2 (hA2.2 (by rw [hA0] at h4; omega))).symm.trans ih.2.2) a2 a3
  intro c hc τ
  by_cases h0 : c = 0
  · subst h0
    have := h τ 0 (by omega) (Or.inl rfl)
    rw [nxt_lt (by omega)] at this
    rw [this]
    exact all3 (key 1 (by omega) (by omega)) τ
  · exact all3 (key c (by omega) hc) τ

/-- the middle layer of colour `1` -/
lemma runs (hn : 4 ≤ n) (hp : Par n j) (b : ℕ → Prop)
    (h : ∀ c, c < n → c ≠ 0 → c ≠ j → (b c ↔ b (nxt n c))) :
    (∀ c, 1 ≤ c → c ≤ j → c < n → (b c ↔ b 1)) ∧
    (∀ c, j + 1 ≤ c → c < n → (b c ↔ b (j + 1))) ∧
    (j < n → (b 0 ↔ b (j + 1))) ∧ (n ≤ j → (b 0 ↔ b 1)) := by
  have r1 : ∀ c, 1 ≤ c → c ≤ j → c < n → (b c ↔ b 1) := by
    intro c hc
    induction c, hc using Nat.le_induction with
    | base => intro _ _; exact Iff.rfl
    | succ c hc ih =>
      intro h1 h2
      have := h c (by omega) (by omega) (by omega)
      rw [nxt_lt h2] at this
      exact this.symm.trans (ih (by omega) (by omega))
  have r2 : ∀ c, j + 1 ≤ c → c < n → (b c ↔ b (j + 1)) := by
    intro c hc
    induction c, hc using Nat.le_induction with
    | base => intro _; exact Iff.rfl
    | succ c hc ih =>
      intro h2
      have := h c (by omega) (by omega) (by omega)
      rw [nxt_lt h2] at this
      exact this.symm.trans (ih (by omega))
  unfold Par at hp
  refine ⟨r1, r2, fun hj => ?_, fun hj => ?_⟩
  · have := h (n - 1) (by omega) (by omega) (by omega)
    rw [nxt_last (by omega)] at this
    exact this.symm.trans (r2 (n - 1) (by omega) (by omega))
  · have := h (n - 1) (by omega) (by omega) (by omega)
    rw [nxt_last (by omega)] at this
    exact this.symm.trans (r1 (n - 1) (by omega) (by omega) (by omega))

lemma connB (hn : 4 ≤ n) (hp : Par n j) (P : Fin 3 → ℕ → Prop)
    (h : ∀ τ c, c < n → ¬ hA j τ c → (P τ c ↔ P τ (nxt n c)))
    (v : ∀ γ c, c < n → ¬ vA j γ c → (P γ c ↔ P (γ + 1) c)) :
    ∀ c, c < n → ∀ τ, (P τ c ↔ P 0 1) := by
  have E : ∀ c, c < n → (c = 1 ∨ c = j + 1) → (P 0 c ↔ P 1 c) := fun c h1 h2 =>
    v 0 c h1 (by rw [vA0]; omega)
  have O : ∀ c, c < n → (c = 0 ∨ c = j) → (P 1 c ↔ P 2 c) := fun c h1 h2 =>
    v 1 c h1 (by rw [vA1]; omega)
  have W : ∀ c, c < n → c ≠ j → c ≠ j + 1 → (P 2 c ↔ P 0 c) := fun c h1 h2 h3 =>
    v 2 c h1 (by rw [vA2]; omega)
  have H0 : ∀ c, c < n → ¬ hA j 0 c → (P 0 c ↔ P 0 (nxt n c)) := fun c h1 h2 => h 0 c h1 h2
  have H2 : ∀ c, c < n → ¬ hA j 2 c → (P 2 c ↔ P 2 (nxt n c)) := fun c h1 h2 => h 2 c h1 h2
  obtain ⟨r1, r2, r3, r4⟩ := runs hn hp (P 1) (fun c h1 h2 h3 => h 1 c h1 (by rw [hA1]; omega))
  have e1 := E 1 (by omega) (by omega)
  have a1 : ∀ c, 1 ≤ c → c < j → c < n → (P 0 c ↔ P 0 1) ∧ (P 2 c ↔ P 0 1) := by
    intro c hc
    induction c, hc using Nat.le_induction with
    | base =>
      intro h1 h2
      exact ⟨Iff.rfl, W 1 h2 (by omega) (by omega)⟩
    | succ c hc ih =>
      intro h1 h2
      have ih := ih (by omega) (by omega)
      have w := W (c + 1) h2 (by omega) (by omega)
      by_cases h4 : hA j 0 c
      · have a1 := H2 c (by omega) (by rw [hA2]; rw [hA0] at h4; omega)
        rw [nxt_lt h2] at a1
        have t := a1.symm.trans ih.2
        exact ⟨w.symm.trans t, t⟩
      · have a1 := H0 c (by omega) h4
        rw [nxt_lt h2] at a1
        have t := a1.symm.trans ih.1
        exact ⟨t, w.trans t⟩
  rcases hp with ⟨hp, hj⟩ | ⟨hp, hj, hjn⟩
  · subst hj
    have z1 := H0 (j - 1) (by omega) (by rw [hA0]; omega)
    rw [nxt_last (by omega)] at z1
    have z2 := a1 (j - 1) (by omega) (by omega) (by omega)
    have z3 := W 0 (by omega) (by omega) (by omega)
    have z4 := r4 le_rfl
    intro c hc τ
    refine all3 ?_ τ
    by_cases h0 : c = 0
    · rw [h0]
      have t := z1.symm.trans z2.1
      exact ⟨t, z4.trans e1.symm, z3.trans t⟩
    · have z5 := a1 c (by omega) hc hc
      have z6 := r1 c (by omega) hc.le hc
      exact ⟨z5.1, z6.trans e1.symm, z5.2⟩
  · have b1 : P 0 j ↔ P 0 1 := by
      by_cases h1 : j = 1
      · rw [h1]
      · have := H0 (j - 1) (by omega) (by rw [hA0]; omega)
        rw [nxt_lt (by omega), show j - 1 + 1 = j by omega] at this
        exact this.symm.trans (a1 (j - 1) (by omega) (by omega) (by omega)).1
    have b2 := H0 j (by omega) (by rw [hA0]; omega)
    have b3 := H2 j (by omega) (by rw [hA2]; omega)
    rw [nxt_lt (by omega)] at b2 b3
    have b4 : ∀ c, j + 2 ≤ c → c < n → (P 0 c ↔ P 2 j) ∧ (P 2 c ↔ P 2 j) := by
      intro c hc
      induction c, hc using Nat.le_induction with
      | base =>
        intro h1
        have w := W (j + 2) h1 (by omega) (by omega)
        have := H2 (j + 1) (by omega) (by rw [hA2]; omega)
        rw [nxt_lt (by omega)] at this
        have t := this.symm.trans b3.symm
        exact ⟨w.symm.trans t, t⟩
      | succ c hc ih =>
        intro h2
        have ih := ih (by omega)
        have w := W (c + 1) h2 (by omega) (by omega)
        by_cases h4 : hA j 0 c
        · have a1 := H2 c (by omega) (by rw [hA2]; rw [hA0] at h4; omega)
          rw [nxt_lt h2] at a1
          have t := a1.symm.trans ih.2
          exact ⟨w.symm.trans t, t⟩
        · have a1 := H0 c (by omega) h4
          rw [nxt_lt h2] at a1
          have t := a1.symm.trans ih.1
          exact ⟨t, w.trans t⟩
    have b5 := H0 (n - 1) (by omega) (by rw [hA0]; omega)
    rw [nxt_last (by omega)] at b5
    have b6 := b4 (n - 1) (by omega) (by omega)
    have b7 := W 0 (by omega) (by omega) (by omega)
    have b8 := E (j + 1) (by omega) (by omega)
    have b9 := O 0 (by omega) (by omega)
    have b10 := O j (by omega) (by omega)
    have b11 := r1 j (by omega) le_rfl (by omega)
    have b12 := r3 (by omega)
    have b13 : P 2 j ↔ P 0 1 := b10.symm.trans (b11.trans e1.symm)
    have b15 : P 0 (j + 1) ↔ P 0 1 := b2.symm.trans b1
    have b16 : P 1 (j + 1) ↔ P 0 1 := b8.symm.trans b15
    intro c hc τ
    refine all3 ?_ τ
    by_cases h0 : c = 0
    · rw [h0]
      have t := (b5.symm.trans b6.1).trans b13
      exact ⟨t, b12.trans b16, b7.trans t⟩
    · by_cases h1 : c < j
      · have z5 := a1 c (by omega) h1 hc
        have z6 := r1 c (by omega) h1.le hc
        exact ⟨z5.1, z6.trans e1.symm, z5.2⟩
      · by_cases h2 : c = j
        · rw [h2]
          exact ⟨b1, b11.trans e1.symm, b13⟩
        · have z6 := r2 c (by omega) hc
          by_cases h3 : c = j + 1
          · rw [h3]
            exact ⟨b15, b16, b3.symm.trans b13⟩
          · have z5 := b4 c (by omega) hc
            exact ⟨z5.1.trans b13, z6.trans b16, z5.2.trans b13⟩

lemma linkA (hn : 4 ≤ n) (hp : Par n j) {γ : Fin 3} (hγ : γ ≠ 2) (q : ℕ → Prop)
    (h : ∀ c, c < n → hA j 1 c → (q c ↔ q (nxt n c)))
    (v : ∀ c, c < n → vA j γ c → q c) : ∀ c, c < n → q c := by
  unfold Par at hp
  have h0 := h 0 (by omega) (hA1.2 (by omega))
  rw [nxt_lt (by omega)] at h0
  have h1 : j < n → (q j ↔ q (j + 1)) := fun hj => by
    have := h j hj (hA1.2 (by omega))
    rwa [nxt_lt (by omega)] at this
  intro c hc
  fin_cases γ
  · have v' : ∀ c, c < n → c ≠ 1 → c ≠ j + 1 → q c := fun c h1 h2 h3 => v c h1 (vA0.2 ⟨h2, h3⟩)
    have w1 : q 1 := h0.1 (v' 0 (by omega) (by omega) (by omega))
    by_cases c1 : c = 1
    · rw [c1]; exact w1
    · by_cases c2 : c = j + 1
      · rw [c2]
        refine (h1 (by omega)).1 ?_
        by_cases c3 : j = 1
        · rw [c3]; exact w1
        · exact v' j (by omega) c3 (by omega)
      · exact v' c hc c1 c2
  · have v' : ∀ c, c < n → c ≠ 0 → c ≠ j → q c := fun c h1 h2 h3 => v c h1 (vA1.2 ⟨h2, h3⟩)
    have w1 : j < n → q j := fun hj => (h1 hj).2 (v' (j + 1) (by omega) (by omega) (by omega))
    by_cases c1 : c = j
    · rw [c1]; exact w1 (by omega)
    · by_cases c2 : c = 0
      · rw [c2]
        refine h0.2 ?_
        by_cases c3 : j = 1
        · have w2 := w1 (by omega)
          rwa [c3] at w2
        · exact v' 1 (by omega) (by omega) (by omega)
      · exact v' c hc c2 c1
  · exact (hγ rfl).elim

lemma linkB (hn : 4 ≤ n) (hp : Par n j) {γ : Fin 3} (hγ : γ ≠ 2) (q : ℕ → Prop)
    (h : ∀ c, c < n → ¬ hA j 1 c → (q c ↔ q (nxt n c)))
    (v : ∀ c, c < n → ¬ vA j γ c → q c) : ∀ c, c < n → q c := by
  obtain ⟨r1, r2, r3, r4⟩ := runs hn hp q (fun c h1 h2 h3 => h c h1 (by rw [hA1]; omega))
  unfold Par at hp
  have w : q 1 ∧ (j < n → q (j + 1)) := by
    fin_cases γ
    · have v' : ∀ c, c < n → (c = 1 ∨ c = j + 1) → q c := fun c h1 h2 =>
        v c h1 (by change ¬ vA j 0 c; rw [vA0]; omega)
      exact ⟨v' 1 (by omega) (by omega), fun hj => v' (j + 1) (by omega) (by omega)⟩
    · have v' : ∀ c, c < n → (c = 0 ∨ c = j) → q c := fun c h1 h2 =>
        v c h1 (by change ¬ vA j 1 c; rw [vA1]; omega)
      have w0 := v' 0 (by omega) (by omega)
      by_cases hj : j < n
      · exact ⟨(r1 j (by omega) le_rfl hj).1 (v' j hj (by omega)), fun _ => (r3 hj).1 w0⟩
      · exact ⟨(r4 (by omega)).1 w0, fun h => (hj h).elim⟩
    · exact (hγ rfl).elim
  intro c hc
  by_cases c0 : c = 0
  · rw [c0]
    by_cases hj : j < n
    · exact (r3 hj).2 (w.2 hj)
    · exact (r4 (by omega)).2 w.1
  · by_cases c1 : c ≤ j
    · exact (r1 c (by omega) c1 hc).2 w.1
    · exact (r2 c (by omega) hc).2 (w.2 (by omega))

end numbers

def Ex2 (A B C D : Prop) : Prop :=
  (A ∧ B ∧ ¬C ∧ ¬D) ∨ (A ∧ ¬B ∧ C ∧ ¬D) ∨ (A ∧ ¬B ∧ ¬C ∧ D) ∨
  (¬A ∧ B ∧ C ∧ ¬D) ∨ (¬A ∧ B ∧ ¬C ∧ D) ∨ (¬A ∧ ¬B ∧ C ∧ D)

lemma Ex2.neg {A B C D : Prop} (h : Ex2 A B C D) : Ex2 (¬A) (¬B) (¬C) (¬D) := by
  unfold Ex2 at *
  by_cases a : A <;> by_cases b : B <;> by_cases c : C <;> by_cases d : D <;> simp_all

lemma ex2_of {A B C D : Prop} (h1 : A → B → C → False) (h2 : A → B → D → False)
    (h3 : A → C → D → False) (h4 : B → C → D → False) (h5 : ¬A → ¬B → ¬C → False)
    (h6 : ¬A → ¬B → ¬D → False) (h7 : ¬A → ¬C → ¬D → False) (h8 : ¬B → ¬C → ¬D → False) :
    Ex2 A B C D := by
  unfold Ex2
  by_cases a : A <;> by_cases b : B <;> by_cases c : C <;> by_cases d : D <;> simp_all

lemma two_of_four {W : Type} {a b c d : W} {A B C D : Prop} {q : W → Prop}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h : Ex2 A B C D)
    (hq : ∀ r, q r ↔ (r = a ∧ A) ∨ (r = b ∧ B) ∨ (r = c ∧ C) ∨ (r = d ∧ D)) : TwoAt q := by
  rcases h with h | h | h | h | h | h
  · exact ⟨a, b, hab, fun r => by rw [hq]; tauto⟩
  · exact ⟨a, c, hac, fun r => by rw [hq]; tauto⟩
  · exact ⟨a, d, had, fun r => by rw [hq]; tauto⟩
  · exact ⟨b, c, hbc, fun r => by rw [hq]; tauto⟩
  · exact ⟨b, d, hbd, fun r => by rw [hq]; tauto⟩
  · exact ⟨c, d, hcd, fun r => by rw [hq]; tauto⟩

/-- the predecessor on the cycle -/
def prv (n c : ℕ) : ℕ := if c = 0 then n - 1 else c - 1

lemma ex2_base {n j c : ℕ} (hn : 4 ≤ n) (hp : Par n j) (hc : c < n) (τ : Fin 3) :
    Ex2 (hA j τ c) (hA j τ (prv n c)) (vA j τ c) (vA j (τ + 2) c) := by
  have e0 : ∀ c, vA j (0 + 2) c ↔ c = j ∨ c = j + 1 := fun c => vA2
  have e1 : ∀ c, vA j (1 + 2) c ↔ c ≠ 1 ∧ c ≠ j + 1 := fun c => vA0
  have e2 : ∀ c, vA j (2 + 2) c ↔ c ≠ 0 ∧ c ≠ j := fun c => vA1
  unfold Par at hp
  unfold prv
  fin_cases τ
  · change Ex2 (hA j 0 c) (hA j 0 _) (vA j 0 c) (vA j (0 + 2) c)
    rw [e0, hA0, hA0, vA0]
    split_ifs <;> apply ex2_of <;> intro h1 h2 h3 <;> omega
  · change Ex2 (hA j 1 c) (hA j 1 _) (vA j 1 c) (vA j (1 + 2) c)
    rw [e1, hA1, hA1, vA1]
    split_ifs <;> apply ex2_of <;> intro h1 h2 h3 <;> omega
  · change Ex2 (hA j 2 c) (hA j 2 _) (vA j 2 c) (vA j (2 + 2) c)
    rw [e2, hA2, hA2, vA2]
    split_ifs <;> apply ex2_of <;> intro h1 h2 h3 <;> omega

/-- the cycles `K i`; the cycle `K last` is labelled by `L` -/
structure Fam {V : Type} (n : ℕ) (H : SimpleGraph V) {k : ℕ} (K : Fin k → SimpleGraph V)
    (last : Fin k) (L : V ≃ Fin n) : Prop where
  hH : ∀ u v, H.Adj u v ↔ ∃ i, (K i).Adj u v
  h1 : ∀ u v, (K last).Adj u v ↔ nxt n (L u) = L v ∨ nxt n (L v) = L u
  dis : ∀ i i' u v, (K i).Adj u v → (K i').Adj u v → i = i'

section base
variable {k : ℕ} {V : Type} {n j : ℕ} {H : SimpleGraph V} {K : Fin k → SimpleGraph V}
  {last : Fin k} {L : V ≃ Fin n}

def hE (n j : ℕ) (τ : Fin 3) (a b : ℕ) : Prop :=
  (nxt n a = b ∧ hA j τ a) ∨ (nxt n b = a ∧ hA j τ b)

open Classical in
noncomputable def base (n j : ℕ) (K : Fin k → SimpleGraph V) (last : Fin k) (L : V ≃ Fin n) :
    Pat k V where
  κ τ u v := if h : ∃ i, i ≠ last ∧ (K i).Adj u v then (Classical.choose h).succ else
    if hE n j τ (L u) (L v) then 0 else last.succ
  col γ v := if vA j γ (L v) then 0 else last.succ

lemma base_col0 {γ : Fin 3} {v : V} : (base n j K last L).col γ v = 0 ↔ vA j γ (L v) := by
  unfold base; dsimp only; split_ifs with h <;> simp [h]

lemma base_col1 {γ : Fin 3} {v : V} :
    (base n j K last L).col γ v = last.succ ↔ ¬ vA j γ (L v) := by
  unfold base; dsimp only
  split_ifs with h
  · simp [h, (Fin.succ_ne_zero last).symm]
  · simp [h]

lemma base_col_ne {γ : Fin 3} {v : V} {i : Fin k} (hi : i ≠ last) :
    (base n j K last L).col γ v ≠ i.succ := by
  unfold base; dsimp only; split_ifs with h
  · exact (Fin.succ_ne_zero i).symm
  · exact fun e => hi (Fin.succ_injective _ e).symm

lemma base_old (ht : Fam n H K last L) {i : Fin k} (hi : i ≠ last) {τ : Fin 3} {u v : V} :
    (base n j K last L).κ τ u v = i.succ ↔ (K i).Adj u v := by
  unfold base; dsimp only; split_ifs with h h2
  · have c := Classical.choose_spec h
    constructor
    · intro e
      have e' := Fin.succ_injective _ e
      have c2 := c.2
      rwa [e'] at c2
    · intro e
      exact congrArg Fin.succ (ht.dis _ _ u v c.2 e)
  · exact ⟨fun e => absurd e (Fin.succ_ne_zero i).symm, fun e => absurd ⟨i, hi, e⟩ h⟩
  · exact ⟨fun e => absurd (Fin.succ_injective _ e).symm hi, fun e => absurd ⟨i, hi, e⟩ h⟩

lemma base_κ01 (ht : Fam n H K last L) {τ : Fin 3} {u v : V} (h : (K last).Adj u v) :
    ((base n j K last L).κ τ u v = 0 ↔ hE n j τ (L u) (L v)) ∧
    ((base n j K last L).κ τ u v = last.succ ↔ ¬ hE n j τ (L u) (L v)) := by
  have hn : ¬ ∃ i, i ≠ last ∧ (K i).Adj u v :=
    fun ⟨i, hi, e⟩ => hi (ht.dis _ _ u v e h)
  unfold base; dsimp only
  simp only [hn, ↓reduceDIte]
  split_ifs with h4
  · simp [h4, (Fin.succ_ne_zero last).symm]
  · simp [h4]

lemma base_K1 (ht : Fam n H K last L) {τ : Fin 3} {u v : V} (h : H.Adj u v)
    (h0 : (base n j K last L).κ τ u v = 0 ∨ (base n j K last L).κ τ u v = last.succ) :
    (K last).Adj u v := by
  obtain ⟨i, e⟩ := (ht.hH u v).1 h
  by_cases hi : i = last
  · rwa [hi] at e
  · rw [(base_old ht hi).2 e] at h0
    rcases h0 with h0 | h0
    · exact absurd h0 (Fin.succ_ne_zero i)
    · exact absurd (Fin.succ_injective _ h0) hi

lemma base_symm (ht : Fam n H K last L) : Symm H (base n j K last L) := by
  intro τ u v h
  obtain ⟨i, e⟩ := (ht.hH u v).1 h
  by_cases hi : i = last
  · rw [hi] at e
    have h1 := base_κ01 (j := j) ht (τ := τ) e
    have h2 := base_κ01 (j := j) ht (τ := τ) e.symm
    have h3 : hE n j τ (L u) (L v) ↔ hE n j τ (L v) (L u) := or_comm
    by_cases h4 : hE n j τ (L u) (L v)
    · rw [h1.1.2 h4, h2.1.2 (h3.1 h4)]
    · rw [h1.2.2 h4, h2.2.2 (fun h5 => h4 (h3.2 h5))]
  · rw [(base_old ht hi).2 e, (base_old ht hi).2 e.symm]

lemma nxt_prv {c : ℕ} (hn : 4 ≤ n) (hc : c < n) : nxt n (prv n c) = c := by
  unfold nxt prv; split_ifs <;> omega

lemma nxt_inj {a b : ℕ} :
    nxt n a = nxt n b → a = b := by
  unfold nxt; intro h; split_ifs at h <;> omega

lemma nxt_mem {a : ℕ} (ha : a < n) : nxt n a < n := by unfold nxt; split_ifs <;> omega

lemma nxt_ne {a : ℕ} (hn : 4 ≤ n) : nxt n (nxt n a) ≠ a := by
  unfold nxt; split_ifs <;> omega

lemma hE_nxt {a : ℕ} (hn : 4 ≤ n) (τ : Fin 3) :
    hE n j τ a (nxt n a) ↔ hA j τ a := by
  unfold hE
  constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩)
    · exact h
    · exact absurd h (nxt_ne hn)
  · exact fun h => Or.inl ⟨rfl, h⟩

lemma base_two (hn : 4 ≤ n) (hp : Par n j) (ht : Fam n H K last L) (t2 : ∀ i, Two (K i)) :
    TwoAll H (base n j K last L) := by
  intro d τ v
  have c01 : ∀ (A : Fin 3 → ℕ → Prop) (B : Fin 3 → ℕ → Prop) (e : Fin (k + 1)), (e = 0 ∨ e = last.succ) →
      (Ex2 (A τ (L v)) (A τ (prv n (L v))) (B τ (L v)) (B (τ + 2) (L v))) →
      (∀ γ, (base n j K last L).col γ v = e ↔ B γ (L v)) →
      (∀ u, (K last).Adj v u → nxt n (L v) = L u → ((base n j K last L).κ τ v u = e ↔ A τ (L v))) →
      (∀ u, (K last).Adj v u → nxt n (L u) = L v → ((base n j K last L).κ τ v u = e ↔ A τ (L u))) →
      TwoAt (slot H (base n j K last L) e τ v) := by
    intro A B e he h1 h2 h3 h4
    have hv := (L v).isLt
    let a : V := L.symm ⟨nxt n (L v), nxt_mem hv⟩
    have hb' : prv n (L v) < n := by unfold prv; split_ifs <;> omega
    let b : V := L.symm ⟨prv n (L v), hb'⟩
    have La : (L a : ℕ) = nxt n (L v) := by simp [a]
    have Lb : (L b : ℕ) = prv n (L v) := by simp [b]
    have hab : a ≠ b := by
      intro h
      have h5 := congrArg (fun u => nxt n (L u)) h
      simp only [La, Lb] at h5
      rw [nxt_prv hn hv] at h5
      exact nxt_ne hn h5
    have ea : ∀ u, nxt n (L v) = L u ↔ u = a := by
      intro u
      rw [← La, ← L.apply_eq_iff_eq, Fin.ext_iff, eq_comm]
    have eb : ∀ u, nxt n (L u) = L v ↔ u = b := by
      intro u
      rw [← L.apply_eq_iff_eq, Fin.ext_iff, Lb]
      constructor
      · intro h; rw [← nxt_prv hn hv] at h; exact nxt_inj h
      · intro h; rw [h]; exact nxt_prv hn hv
    have ka : (K last).Adj v a := (ht.h1 v a).2 (Or.inl ((ea a).2 rfl))
    have kb : (K last).Adj v b := (ht.h1 v b).2 (Or.inr ((eb b).2 rfl))
    refine two_of_four (a := Sum.inl a) (b := Sum.inl b) (c := Sum.inr τ) (d := Sum.inr (τ + 2))
      (fun h => hab (Sum.inl.inj h)) Sum.inl_ne_inr Sum.inl_ne_inr Sum.inl_ne_inr Sum.inl_ne_inr
      (fun h => ?_) h1 ?_
    · have := Sum.inr.inj h
      revert this; clear * -; revert τ; decide
    · rintro (u | γ)
      · have i1 := h3 a ka ((ea a).2 rfl)
        have i2 := h4 b kb ((eb b).2 rfl)
        rw [Lb] at i2
        rw [← i1, ← i2]
        constructor
        · rintro ⟨h5, h6⟩
          have h7 := base_K1 ht h5 (by rw [h6]; exact he)
          rcases (ht.h1 v u).1 h7 with h8 | h8
          · obtain rfl := (ea u).1 h8; exact Or.inl ⟨rfl, h6⟩
          · obtain rfl := (eb u).1 h8; exact Or.inr (Or.inl ⟨rfl, h6⟩)
        · rintro (⟨h5, h6⟩ | ⟨h5, h6⟩ | ⟨h5, _⟩ | ⟨h5, _⟩)
          · obtain rfl := Sum.inl.inj h5; exact ⟨(ht.hH _ _).2 ⟨last, ka⟩, h6⟩
          · obtain rfl := Sum.inl.inj h5; exact ⟨(ht.hH _ _).2 ⟨last, kb⟩, h6⟩
          · exact (Sum.inl_ne_inr h5).elim
          · exact (Sum.inl_ne_inr h5).elim
      · have i1 : (τ = γ ∨ τ = γ + 1) ↔ (γ = τ ∨ γ = τ + 2) := by
          clear * -; revert τ γ; decide
        change (_ ∧ _) ↔ _
        rw [i1, h2 γ]
        simp only [reduceCtorEq, false_and, false_or, Sum.inr.injEq]
        constructor
        · rintro ⟨rfl | rfl, h⟩
          · exact Or.inl ⟨rfl, h⟩
          · exact Or.inr ⟨rfl, h⟩
        · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
          · exact ⟨Or.inl rfl, h⟩
          · exact ⟨Or.inr rfl, h⟩
  have eA : ∀ u, nxt n (L v) = L u → (hE n j τ (L v) (L u) ↔ hA j τ (L v)) := by
    intro u h; rw [← h]; exact hE_nxt hn τ
  have eB : ∀ u, nxt n (L u) = L v → (hE n j τ (L v) (L u) ↔ hA j τ (L u)) := by
    intro u h; rw [← h]
    exact (or_comm : hE n j τ _ _ ↔ hE n j τ _ _).trans (hE_nxt hn τ)
  have old : ∀ (K₀ : SimpleGraph V) (e : Fin (k + 1)), Two K₀ → (∀ u v, K₀.Adj u v → H.Adj u v) →
      (∀ u, (base n j K last L).κ τ v u = e ↔ K₀.Adj v u) →
      (∀ γ, (base n j K last L).col γ v ≠ e) → TwoAt (slot H (base n j K last L) e τ v) := by
    intro K₀ e hK hKH h1 h2
    obtain ⟨a, b, hab, h3⟩ := hK v
    refine ⟨Sum.inl a, Sum.inl b, fun h => hab (Sum.inl.inj h), ?_⟩
    rintro (u | γ)
    · change (_ ∧ _) ↔ _
      rw [h1, h3, Sum.inl.injEq, Sum.inl.injEq, ← h3]
      exact ⟨fun h => h.2, fun h => ⟨hKH _ _ h, h⟩⟩
    · constructor
      · exact fun h => (h2 γ h.2).elim
      · rintro (h | h) <;> cases h
  have hx := ex2_base hn hp (L v).isLt τ
  refine Fin.cases ?_ (fun i => ?_) d
  · exact c01 (hA j) (vA j) 0 (Or.inl rfl) hx (fun γ => base_col0)
      (fun u h1 h2 => (base_κ01 ht h1).1.trans (eA u h2))
      (fun u h1 h2 => (base_κ01 ht h1).1.trans (eB u h2))
  · by_cases hi : i = last
    · rw [hi]
      exact c01 (fun a b => ¬ hA j a b) (fun a b => ¬ vA j a b) last.succ (Or.inr rfl) hx.neg
        (fun γ => base_col1)
        (fun u h1 h2 => (base_κ01 ht h1).2.trans (not_congr (eA u h2)))
        (fun u h1 h2 => (base_κ01 ht h1).2.trans (not_congr (eB u h2)))
    · exact old (K i) i.succ (t2 i) (fun u v h => (ht.hH u v).2 ⟨i, h⟩)
        (fun u => base_old ht hi) (fun γ => base_col_ne hi)

/-- read a predicate through the labels -/
def rd (L : V ≃ Fin n) (q : V → Prop) (c : ℕ) : Prop := ∀ h : c < n, q (L.symm ⟨c, h⟩)

lemma rd_iff {q : V → Prop} {c : ℕ} (h : c < n) : rd L q c ↔ q (L.symm ⟨c, h⟩) :=
  ⟨fun k => k h, fun k _ => k⟩

lemma rd_L {q : V → Prop} (v : V) : rd L q (L v) ↔ q v := by
  rw [rd_iff (L v).isLt]; simp

lemma base_edge (hn : 4 ≤ n) (ht : Fam n H K last L) {c : ℕ} (hc : c < n) (τ : Fin 3) :
    let u := L.symm ⟨c, hc⟩
    let v := L.symm ⟨nxt n c, nxt_mem hc⟩
    H.Adj u v ∧ ((base n j K last L).κ τ u v = 0 ↔ hA j τ c) ∧
      ((base n j K last L).κ τ u v = last.succ ↔ ¬ hA j τ c) := by
  intro u v
  have k : (K last).Adj u v := (ht.h1 u v).2 (Or.inl (by simp [u, v]))
  refine ⟨(ht.hH u v).2 ⟨last, k⟩, ?_⟩
  have h1 := base_κ01 (j := j) ht (τ := τ) k
  have h2 : hE n j τ (L u) (L v) ↔ hA j τ c := by
    simp only [u, v, Equiv.apply_symm_apply]
    exact hE_nxt hn τ
  exact ⟨h1.1.trans h2, h1.2.trans (not_congr h2)⟩

lemma base_conn0 (hn : 4 ≤ n) (hp : Par n j) (ht : Fam n H K last L) :
    Conn H (base n j K last L) 0 := by
  intro p hcl τ v τ' v' h
  have key := connA hn hp (fun τ => rd L (p τ))
    (fun τ c hc h1 => by
      have e := base_edge (j := j) hn ht hc τ
      rw [rd_iff hc, rd_iff (nxt_mem hc)]
      exact hcl.1 τ _ _ e.1 (e.2.1.2 h1))
    (fun γ c hc h1 => by
      rw [rd_iff hc, rd_iff hc]
      exact hcl.2 γ _ (base_col0.2 (by simpa using h1)))
  exact (rd_L v').1 ((key _ (L v').isLt τ').2 ((key _ (L v).isLt τ).1 ((rd_L v).2 h)))

lemma base_conn1 (hn : 4 ≤ n) (hp : Par n j) (ht : Fam n H K last L) :
    Conn H (base n j K last L) last.succ := by
  intro p hcl τ v τ' v' h
  have key := connB hn hp (fun τ => rd L (p τ))
    (fun τ c hc h1 => by
      have e := base_edge (j := j) hn ht hc τ
      rw [rd_iff hc, rd_iff (nxt_mem hc)]
      exact hcl.1 τ _ _ e.1 (e.2.2.2 h1))
    (fun γ c hc h1 => by
      rw [rd_iff hc, rd_iff hc]
      exact hcl.2 γ _ (base_col1.2 (by simpa using h1)))
  exact (rd_L v').1 ((key _ (L v').isLt τ').2 ((key _ (L v).isLt τ).1 ((rd_L v).2 h)))

lemma base_link0 (hn : 4 ≤ n) (hp : Par n j) (ht : Fam n H K last L) :
    Link H (base n j K last L) 0 := by
  intro γ hγ q h1 h2 v
  refine (rd_L v).1 (linkA hn hp hγ (rd L q) (fun c hc h3 => ?_) (fun c hc h3 => ?_) _ (L v).isLt)
  · have e := base_edge (j := j) hn ht hc 1
    rw [rd_iff hc, rd_iff (nxt_mem hc)]
    exact h1 _ _ e.1 (e.2.1.2 h3)
  · rw [rd_iff hc]
    exact h2 _ (base_col0.2 (by simpa using h3))

lemma base_link1 (hn : 4 ≤ n) (hp : Par n j) (ht : Fam n H K last L) :
    Link H (base n j K last L) last.succ := by
  intro γ hγ q h1 h2 v
  refine (rd_L v).1 (linkB hn hp hγ (rd L q) (fun c hc h3 => ?_) (fun c hc h3 => ?_) _ (L v).isLt)
  · have e := base_edge (j := j) hn ht hc 1
    rw [rd_iff hc, rd_iff (nxt_mem hc)]
    exact h1 _ _ e.1 (e.2.2.2 h3)
  · rw [rd_iff hc]
    exact h2 _ (base_col1.2 (by simpa using h3))

end base

/-- a cyclic order seen from three marked steps -/
lemma arcs {W : Type} [Fintype W] {σ : Equiv.Perm W} (hσ : σ.IsCycleOn Set.univ) {a b c : W}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ o : Bool, ∀ p : W → Prop, (∀ w, w ≠ a → w ≠ b → w ≠ c → (p w ↔ p (σ w))) →
      (p (σ a) ↔ p (cond o b c)) ∧ (p (σ (cond o b c)) ↔ p (cond o c b)) ∧
      (p (σ (cond o c b)) ↔ p a) ∧ ∀ w, (p w ↔ p a) ∨ (p w ↔ p b) ∨ (p w ↔ p c) := by
  have hs : σ.IsCycleOn ((Finset.univ : Finset W) : Set W) := by simpa
  have main : ∀ b c : W, a ≠ b → a ≠ c → b ≠ c → ∀ i j : ℕ, i < j → j < Fintype.card W →
      (σ ^ i) a = b → (σ ^ j) a = c → ∀ p : W → Prop,
      (∀ w, w ≠ a → w ≠ b → w ≠ c → (p w ↔ p (σ w))) →
      (p (σ a) ↔ p b) ∧ (p (σ b) ↔ p c) ∧ (p (σ c) ↔ p a) ∧
        ∀ w, (p w ↔ p a) ∨ (p w ↔ p b) ∨ (p w ↔ p c) := by
    intro b c hab hac hbc i j hij hj hi hjc p hp
    have inj : ∀ k l, k < Fintype.card W → l < Fintype.card W → (σ ^ k) a = (σ ^ l) a → k = l := by
      intro k l hk hl h
      have := (hs.pow_apply_eq_pow_apply (Finset.mem_univ a)).1 h
      rw [Finset.card_univ] at this
      exact Nat.ModEq.eq_of_lt_of_lt this hk hl
    have i0 : 0 < i := by
      rcases Nat.eq_zero_or_pos i with h | h
      · rw [h] at hi; exact absurd hi hab
      · exact h
    have walk : ∀ l k, l ≤ k → k ≤ Fintype.card W → 0 < l →
        (∀ r, l ≤ r → r < k → r ≠ i ∧ r ≠ j) → (p ((σ ^ l) a) ↔ p ((σ ^ k) a)) := by
      intro l k hlk
      induction k, hlk using Nat.le_induction with
      | base => intro _ _ _; exact Iff.rfl
      | succ k hlk ih =>
        intro hk hl hr
        have h1 := ih (by omega) hl (fun r h1 h2 => hr r h1 (by omega))
        have h2 := hr k hlk (by omega)
        rw [h1, pow_succ', Equiv.Perm.mul_apply]
        refine hp _ (fun h => ?_) (fun h => ?_) (fun h => ?_)
        · have := inj k 0 (by omega) (by omega) (by simpa using h); omega
        · exact h2.1 (inj k i (by omega) (by omega) (h.trans hi.symm))
        · exact h2.2 (inj k j (by omega) (by omega) (h.trans hjc.symm))
    have full : (σ ^ Fintype.card W) a = a := by
      have := hs.pow_card_apply (Finset.mem_univ a)
      rwa [Finset.card_univ] at this
    have w1 : ∀ k, 1 ≤ k → k ≤ i → (p ((σ ^ k) a) ↔ p b) := fun k h1 h2 => by
      rw [← hi]; exact walk k i h2 (by omega) h1 (fun r h3 h4 => by omega)
    have w2 : ∀ k, i + 1 ≤ k → k ≤ j → (p ((σ ^ k) a) ↔ p c) := fun k h1 h2 => by
      rw [← hjc]; exact walk k j h2 (by omega) (by omega) (fun r h3 h4 => by omega)
    have w3 : ∀ k, j + 1 ≤ k → k ≤ Fintype.card W → (p ((σ ^ k) a) ↔ p a) := fun k h1 h2 => by
      have := walk k _ h2 le_rfl (by omega) (fun r h3 h4 => by omega)
      rwa [full] at this
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := w1 1 le_rfl i0
      rwa [pow_one] at this
    · have := w2 (i + 1) le_rfl hij
      rwa [pow_succ', Equiv.Perm.mul_apply, hi] at this
    · have := w3 (j + 1) le_rfl hj
      rwa [pow_succ', Equiv.Perm.mul_apply, hjc] at this
    · intro w
      obtain ⟨k, hk, rfl⟩ := hs.exists_pow_eq (Finset.mem_univ a) (Finset.mem_univ w)
      rw [Finset.card_univ] at hk
      by_cases h0 : k = 0
      · left; rw [h0, pow_zero, Equiv.Perm.one_apply]
      · by_cases h1 : k ≤ i
        · exact Or.inr (Or.inl (w1 k (by omega) h1))
        · by_cases h2 : k ≤ j
          · exact Or.inr (Or.inr (w2 k (by omega) h2))
          · exact Or.inl (w3 k (by omega) hk.le)
  obtain ⟨i, hi, ib⟩ := hs.exists_pow_eq (Finset.mem_univ a) (Finset.mem_univ b)
  obtain ⟨j, hj, jc⟩ := hs.exists_pow_eq (Finset.mem_univ a) (Finset.mem_univ c)
  rw [Finset.card_univ] at hi hj
  rcases lt_trichotomy i j with h | h | h
  · exact ⟨true, main b c hab hac hbc i j h hj ib jc⟩
  · exact absurd (by rw [← ib, ← jc, h]) hbc
  · refine ⟨false, fun p hp => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := main c b hac hab hbc.symm j i h hi jc ib p
      (fun w u1 u2 u3 => hp w u1 u3 u2)
    exact ⟨h1, h2, h3, fun w => (h4 w).imp_right Or.symm⟩

def arcRel (o dx dy dz : Bool) (x0 y0 z0 x2 y2 z2 : Bool) : Bool :=
  let sx := cond dx x0 x2
  let tx := cond dx x2 x0
  let sy := cond dy y0 y2
  let ty := cond dy y2 y0
  let sz := cond dz z0 z2
  let tz := cond dz z2 z0
  cond o (tx == sy && ty == sz && tz == sx) (tx == sz && tz == sy && ty == sx)

lemma finite_check (o dx dy dz : Bool) :
    (∀ x0 y0 z0 x2 y2 z2 : Bool, arcRel o dx dy dz x0 y0 z0 x2 y2 z2 = true →
      x0 = y0 → y2 = z2 → z0 = x2 → y0 = x0 ∧ z0 = x0 ∧ x2 = x0 ∧ y2 = x0 ∧ z2 = x0) ∨
    (∀ x0 y0 z0 x2 y2 z2 : Bool, arcRel o dx dy dz x0 y0 z0 x2 y2 z2 = true →
      z0 = y0 → y2 = x2 → x0 = z2 → y0 = x0 ∧ z0 = x0 ∧ x2 = x0 ∧ y2 = x0 ∧ z2 = x0) := by
  cases o <;> cases dx <;> cases dy <;> cases dz <;> first
    | (left; intro x0 y0 z0 x2 y2 z2 h h1 h2 h3; subst h1 h2 h3; revert h
       cases x0 <;> cases y2 <;> cases z0 <;> decide)
    | (right; intro x0 y0 z0 x2 y2 z2 h h1 h2 h3; subst h1 h2 h3; revert h
       cases x0 <;> cases y2 <;> cases z0 <;> decide)

section triple
variable {k : ℕ} {V : Type} [Fintype V] [Nonempty V] {H K : SimpleGraph V} {s : Pat k V} {x y z : V}

open Classical in
lemma arcs_apply (hs : Symm H s) (h2 : TwoAll H s) (c0 : Conn H s 0) (l0 : Link H s 0)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hf : ∀ u, (u = x ∨ u = y ∨ u = z) → s.col 0 u = 0 ∧ s.col 1 u = 0) :
    ∃ o dx dy dz : Bool, ∀ t : Pat k V,
      (∀ τ u v, H.Adj u v → s.κ τ u v = 0 → t.κ τ u v = 0) →
      (∀ γ u, ¬ (u = x ∨ u = y ∨ u = z) → s.col γ u = 0 → t.col γ u = 0) →
      (∀ u, s.col 2 u = 0 → t.col 2 u = 0) → ∀ p, Closed H t 0 p →
      arcRel o dx dy dz (p 0 x) (p 0 y) (p 0 z) (p 2 x) (p 2 y) (p 2 z) = true ∧
      ∀ τ v, ¬ (τ = 1 ∧ (v = x ∨ v = y ∨ v = z)) →
        ∃ u, (u = x ∨ u = y ∨ u = z) ∧ ((p τ v ↔ p 0 u) ∨ (p τ v ↔ p 2 u)) := by
  let G := fac H s hs 0 3 le_rfl
  have g2 : Two G := fac_two le_rfl rfl hs h2
  have gc : G.Connected := fac_connected le_rfl rfl hs c0 l0
  obtain ⟨σ, hσ, he⟩ := g2.orient gc
  have lay3 : ∀ i : Fin 3, lay 3 i = i := by decide
  have gp3 : ∀ i : Fin 3, gp 3 i = i := by decide
  have up3 : ∀ i j : Fin 3, up 3 i j ↔ j = i + 1 := by unfold up; decide
  have nn : ∀ w, σ (σ w) ≠ w := by
    intro w h
    obtain ⟨a, b, hab, h3⟩ := g2 w
    have h4 : σ⁻¹ w = σ w := by rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]; exact h.symm
    have ha := (he w a).1 ((h3 a).2 (Or.inl rfl))
    have hb := (he w b).1 ((h3 b).2 (Or.inr rfl))
    rw [h4, or_self] at ha hb
    exact hab (ha.trans hb.symm)
  have e01 : ∀ u, (u = x ∨ u = y ∨ u = z) → G.Adj (0, u) (1, u) := fun u hu =>
    Or.inr ⟨rfl, Or.inl ⟨(up3 0 1).2 rfl, by rw [gp3]; exact (hf u hu).1⟩⟩
  have e12 : ∀ u, (u = x ∨ u = y ∨ u = z) → G.Adj (1, u) (2, u) := fun u hu =>
    Or.inr ⟨rfl, Or.inl ⟨(up3 1 2).2 rfl, by rw [gp3]; exact (hf u hu).2⟩⟩
  have mid : ∀ u, (u = x ∨ u = y ∨ u = z) → ∀ w, G.Adj (1, u) w ↔ w = (0, u) ∨ w = (2, u) :=
    fun u hu => g2.neighbors (e01 u hu).symm (e12 u hu) (by simp)
  have dir : ∀ u, (u = x ∨ u = y ∨ u = z) → ∃ d : Bool,
      σ (cond d 0 1, u) = (cond d 1 0, u) := by
    intro u hu
    rcases (he _ _).1 (e01 u hu) with h | h
    · exact ⟨true, h.symm⟩
    · refine ⟨false, ?_⟩
      change σ (1, u) = (0, u)
      rw [h]; simp
  obtain ⟨dx, hdx⟩ := dir x (Or.inl rfl)
  obtain ⟨dy, hdy⟩ := dir y (Or.inr (Or.inl rfl))
  obtain ⟨dz, hdz⟩ := dir z (Or.inr (Or.inr rfl))
  obtain ⟨o, ho⟩ := arcs hσ (a := ((cond dx 0 1 : Fin 3), x)) (b := ((cond dy 0 1 : Fin 3), y))
    (c := ((cond dz 0 1 : Fin 3), z)) (fun h => hxy (congrArg Prod.snd h))
    (fun h => hxz (congrArg Prod.snd h)) (fun h => hyz (congrArg Prod.snd h))
  refine ⟨o, dx, dy, dz, ?_⟩
  intro t t1 t2 t3 p hp
  let M : V → Prop := fun u => u = x ∨ u = y ∨ u = z
  let P : Fin 3 × V → Prop := fun w => if w.1 = 1 ∧ M w.2 then p 2 w.2 else p w.1 w.2
  have P0 : ∀ u, P (0, u) = p 0 u := fun u => by simp [P]
  have P2 : ∀ u, P (2, u) = p 2 u := fun u => by simp [P]
  have P1 : ∀ u, M u → P (1, u) = p 2 u := fun u hu => by simp [P, hu]
  have Pn : ∀ w : Fin 3 × V, ¬ (w.1 = 1 ∧ M w.2) → P w = p w.1 w.2 := fun w hw => by
    simp only [P, hw, ↓reduceIte]
  -- vertical steps
  have vert : ∀ (i : Fin 3) u, s.col i u = 0 → ¬ (i = 0 ∧ M u) → (P (i, u) ↔ P (i + 1, u)) := by
    intro i u hi hn
    by_cases hu : M u
    · fin_cases i
      · exact (hn ⟨rfl, hu⟩).elim
      · change P (1, u) ↔ P (2, u)
        rw [P1 u hu, P2]
      · change P (2, u) ↔ P (0, u)
        rw [P0, P2]
        exact hp.2 2 u (t3 u hi)
    · rw [Pn _ (fun h => hu h.2), Pn _ (fun h => hu h.2)]
      exact hp.2 i u (t2 i u hu hi)
  have step : ∀ a b, G.Adj a b → (P a ↔ P b) ∨
      ∃ u, M u ∧ ((a = (0, u) ∧ b = (1, u)) ∨ (a = (1, u) ∧ b = (0, u))) := by
    rintro ⟨i, u⟩ ⟨j, v⟩ hab
    have hab' := hab
    rcases hab with ⟨h1, h3, h4⟩ | ⟨h1, h3⟩
    · dsimp only at h1 h3 h4
      subst h1
      left
      have q1 : ¬ (i = 1 ∧ M u) := by
        rintro ⟨rfl, hu⟩
        rcases (mid u hu _).1 hab' with h | h <;>
          exact absurd (congrArg Prod.fst h) (by simp)
      have q2 : ¬ (i = 1 ∧ M v) := by
        rintro ⟨rfl, hu⟩
        rcases (mid v hu _).1 hab'.symm with h | h <;>
          exact absurd (congrArg Prod.fst h) (by simp)
      rw [Pn _ q1, Pn _ q2]
      rw [lay3] at h4
      exact hp.1 i u v h3 (t1 i u v h3 h4)
    · dsimp only at h1 h3
      subst h1
      rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · obtain rfl := (up3 _ _).1 h3
        rw [gp3] at h4
        by_cases hn : i = 0 ∧ M u
        · obtain ⟨rfl, hu⟩ := hn
          exact Or.inr ⟨u, hu, Or.inl ⟨rfl, rfl⟩⟩
        · exact Or.inl (vert i u h4 hn)
      · obtain rfl := (up3 _ _).1 h3
        rw [gp3] at h4
        by_cases hn : j = 0 ∧ M u
        · obtain ⟨rfl, hu⟩ := hn
          exact Or.inr ⟨u, hu, Or.inr ⟨rfl, rfl⟩⟩
        · exact Or.inl (vert j u h4 hn).symm
  have mk : ∀ (d : Bool) u, σ (cond d 0 1, u) = (cond d 1 0, u) → ∀ w,
      w ≠ ((cond d 0 1 : Fin 3), u) →
      ¬ ((w = (0, u) ∧ σ w = (1, u)) ∨ (w = (1, u) ∧ σ w = (0, u))) := by
    intro d u hd w hw h
    cases d
    · rcases h with ⟨h1, h3⟩ | ⟨h1, _⟩
      · change σ (1, u) = (0, u) at hd
        exact nn (1, u) (by rw [hd, ← h1, h3])
      · exact hw h1
    · rcases h with ⟨h1, _⟩ | ⟨h1, h3⟩
      · exact hw h1
      · change σ (0, u) = (1, u) at hd
        exact nn (0, u) (by rw [hd, ← h1, h3])
  have cl := ho P (by
    intro w wx wy wz
    rcases step w (σ w) ((he _ _).2 (Or.inl rfl)) with h | ⟨u, hu, h⟩
    · exact h
    · rcases hu with rfl | rfl | rfl
      · exact (mk dx _ hdx w wx h).elim
      · exact (mk dy _ hdy w wy h).elim
      · exact (mk dz _ hdz w wz h).elim)
  have sr : ∀ (d : Bool) u, M u → (P ((cond d 0 1 : Fin 3), u) ↔ cond d (p 0 u) (p 2 u)) := by
    intro d u hu; cases d
    · exact iff_of_eq (P1 u hu)
    · exact iff_of_eq (P0 u)
  have tr : ∀ (d : Bool) u, M u → (P ((cond d 1 0 : Fin 3), u) ↔ cond d (p 2 u) (p 0 u)) := by
    intro d u hu; cases d
    · exact iff_of_eq (P0 u)
    · exact iff_of_eq (P1 u hu)
  have mx : M x := Or.inl rfl
  have my : M y := Or.inr (Or.inl rfl)
  have mz : M z := Or.inr (Or.inr rfl)
  obtain ⟨k1, k2, k3, k4⟩ := cl
  constructor
  · unfold arcRel
    cases o
    · simp only [Bool.cond_false] at k1 k2 k3 ⊢
      rw [hdx, tr dx x mx, sr dz z mz] at k1
      rw [hdz, tr dz z mz, sr dy y my] at k2
      rw [hdy, tr dy y my, sr dx x mx] at k3
      cases dx <;> cases dy <;> cases dz <;>
        simp only [Bool.cond_true, Bool.cond_false] at k1 k2 k3 ⊢ <;> simp [k1, k2, k3]
    · simp only [Bool.cond_true] at k1 k2 k3 ⊢
      rw [hdx, tr dx x mx, sr dy y my] at k1
      rw [hdy, tr dy y my, sr dz z mz] at k2
      rw [hdz, tr dz z mz, sr dx x mx] at k3
      cases dx <;> cases dy <;> cases dz <;>
        simp only [Bool.cond_true, Bool.cond_false] at k1 k2 k3 ⊢ <;> simp [k1, k2, k3]
  · intro τ v hv
    have h1 : P (τ, v) = p τ v := Pn (τ, v) hv
    have fin : ∀ (d : Bool) u, M u → (P (τ, v) ↔ P ((cond d 0 1 : Fin 3), u)) →
        ∃ u, (u = x ∨ u = y ∨ u = z) ∧ ((p τ v ↔ p 0 u) ∨ (p τ v ↔ p 2 u)) := by
      intro d u hu h
      rw [h1, sr d u hu] at h
      refine ⟨u, hu, ?_⟩
      cases d
      · exact Or.inr h
      · exact Or.inl h
    rcases k4 (τ, v) with h | h | h
    · exact fin dx x mx h
    · exact fin dy y my h
    · exact fin dz z mz h

/-- one of the two orders of exchange keeps colour `0` in one piece -/
theorem triple (hs : Symm H s) (h2 : TwoAll H s) (c0 : Conn H s 0) (l0 : Link H s 0)
    (hxyA : H.Adj x y) (hyzA : H.Adj y z) (hxz : x ≠ z) (c : Fin (k + 1))
    (hf : ∀ u, (u = x ∨ u = y ∨ u = z) → s.col 0 u = 0 ∧ s.col 1 u = 0) :
    Conn H (psw c x y z s) 0 ∨ Conn H (psw c z y x s) 0 := by
  classical
  have hxy := hxyA.ne
  have hyz := hyzA.ne
  obtain ⟨o, dx, dy, dz, hh⟩ := arcs_apply hs h2 c0 l0 hxy hyz hxz hf
  have side : ∀ a b, (a = x ∧ b = z) ∨ (a = z ∧ b = x) → H.Adj a y → H.Adj y b → a ≠ y → b ≠ y →
      a ≠ b →
      (∀ x0 y0 z0 x2 y2 z2 : Bool, arcRel o dx dy dz x0 y0 z0 x2 y2 z2 = true →
        (cond (decide (a = x)) x0 z0) = y0 → y2 = (cond (decide (a = x)) z2 x2) →
        (cond (decide (a = x)) z0 x0) = (cond (decide (a = x)) x2 z2) →
        y0 = x0 ∧ z0 = x0 ∧ x2 = x0 ∧ y2 = x0 ∧ z2 = x0) →
      Conn H (psw c a y b s) 0 := by
    intro a b hor ha hb nay nby nab hfin p hp
    have hset : ∀ u, (u = a ∨ u = y ∨ u = b) ↔ (u = x ∨ u = y ∨ u = z) := by
      intro u
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Iff.rfl
      · constructor <;> rintro (h | h | h) <;> simp [h]
    obtain ⟨k1, k2⟩ := hh (psw c a y b s)
      (fun τ u v _ h => by rw [psw_κ_zero]; split_ifs; exacts [rfl, h])
      (fun γ u hu h => by
        rw [psw_col, ite_eq_right_of_eq_false _ _ (eq_false ?_)]
        · exact h
        · intro h3
          refine hu ((hset u).1 ?_)
          rcases h3 with ⟨_, h3 | h3⟩ | ⟨_, h3 | h3⟩ <;> simp [h3])
      (fun u h => by
        rw [psw_col, ite_eq_right_of_eq_false _ _ (eq_false ?_)]
        · exact h
        · rintro (⟨h3, _⟩ | ⟨h3, _⟩) <;> exact absurd h3 (by decide)) p hp
    have ca := hf a ((hset a).1 (Or.inl rfl))
    have cb := hf b ((hset b).1 (Or.inr (Or.inr rfl)))
    have g1 : p 0 a ↔ p 0 y := hp.1 0 a y ha (by rw [psw_κ_zero]; simp [pair])
    have g2 : p 2 y ↔ p 2 b := hp.1 2 y b hb (by rw [psw_κ_zero]; simp [pair])
    have g3 : p 1 a ↔ p 1 y := hp.1 1 a y ha (by rw [psw_κ_zero]; simp [pair])
    have g4 : p 1 y ↔ p 1 b := hp.1 1 y b hb (by rw [psw_κ_zero]; simp [pair])
    have g5 : p 0 b ↔ p 1 b := hp.2 0 b (by rw [psw_col]; simp [nby, nab.symm, cb.1])
    have g6 : p 1 a ↔ p 2 a := hp.2 1 a (by rw [psw_col]; simp [nay, nab, ca.2])
    have g7 : p 0 b ↔ p 2 a := g5.trans (g4.symm.trans (g3.symm.trans g6))
    have all := hfin _ _ _ _ _ _ k1
      (by rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simpa using g1
          · simpa [hxz.symm] using g1)
      (by rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simpa using g2
          · simpa [hxz.symm] using g2)
      (by rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simpa using g7
          · simpa [hxz.symm] using g7)
    simp only [decide_eq_decide] at all
    obtain ⟨a1, a2, a3, a4, a5⟩ := all
    have six : ∀ u, (u = x ∨ u = y ∨ u = z) → (p 0 u ↔ p 0 x) ∧ (p 2 u ↔ p 0 x) := by
      rintro u (rfl | rfl | rfl)
      · exact ⟨Iff.rfl, a3⟩
      · exact ⟨a1, a4⟩
      · exact ⟨a2, a5⟩
    have key : ∀ τ v, p τ v ↔ p 0 x := by
      intro τ v
      by_cases hv : τ = 1 ∧ (v = x ∨ v = y ∨ v = z)
      · obtain ⟨rfl, hv⟩ := hv
        have h1b : p 1 b ↔ p 0 x := g5.symm.trans (six b ((hset b).1 (Or.inr (Or.inr rfl)))).1
        rcases (hset v).2 hv with rfl | rfl | rfl
        · exact g3.trans (g4.trans h1b)
        · exact g4.trans h1b
        · exact h1b
      · obtain ⟨u, hu, h | h⟩ := k2 τ v hv
        · exact h.trans (six u hu).1
        · exact h.trans (six u hu).2
    intro τ v τ' v' h
    exact (key τ' v').2 ((key τ v).1 h)
  rcases finite_check o dx dy dz with h | h
  · left
    refine side x z (Or.inl ⟨rfl, rfl⟩) hxyA hyzA hxy hyz.symm hxz ?_
    simpa using h
  · right
    refine side z x (Or.inr ⟨rfl, rfl⟩) hyzA.symm hxyA.symm hyz.symm hxy hxz.symm ?_
    simpa [hxz.symm] using h

omit [Fintype V] [Nonempty V] in
/-- the middle layer stays linked -/
lemma triple_link (l0 : Link H s 0) (hxyA : H.Adj x y) (hyzA : H.Adj y z) (hxz : x ≠ z)
    (c : Fin (k + 1)) (hf : ∀ u, (u = x ∨ u = y ∨ u = z) → s.col 0 u = 0 ∧ s.col 1 u = 0) :
    Link H (psw c x y z s) 0 := by
  classical
  intro γ hγ q h1 h2
  have g1 : q x ↔ q y := h1 x y hxyA (by rw [psw_κ_zero]; simp [pair])
  have g2 : q y ↔ q z := h1 y z hyzA (by rw [psw_κ_zero]; simp [pair])
  refine l0 γ hγ q (fun u v huv h => h1 u v huv ?_) (fun u hu => ?_)
  · rw [psw_κ_zero]; split_ifs; exacts [rfl, h]
  · have hxy := hxyA.ne
    have hyz := hyzA.ne
    have key : q x ∧ q y ∧ q z := by
      fin_cases γ
      · have : q z := h2 z (by
          rw [psw_col]; simp [hyz.symm, hxz.symm, (hf z (Or.inr (Or.inr rfl))).1])
        exact ⟨g1.2 (g2.2 this), g2.2 this, this⟩
      · have : q x := h2 x (by rw [psw_col]; simp [hxy, hxz, (hf x (Or.inl rfl)).2])
        exact ⟨this, g1.1 this, g2.1 (g1.1 this)⟩
      · exact (hγ rfl).elim
    by_cases hu' : u = x ∨ u = y ∨ u = z
    · rcases hu' with rfl | rfl | rfl
      exacts [key.1, key.2.1, key.2.2]
    · refine h2 u ?_
      rw [psw_col, ite_eq_right_of_eq_false _ _ (eq_false ?_)]
      · exact hu
      · intro h3
        refine hu' ?_
        rcases h3 with ⟨_, h3 | h3⟩ | ⟨_, h3 | h3⟩ <;> simp [h3]

end triple

/-! ### rotations -/

def sh (n r c : ℕ) : ℕ := if r ≤ c then c - r else c + n - r

def rot (n r : ℕ) (hr : r < n) : Fin n ≃ Fin n where
  toFun c := ⟨sh n r c, by have := c.isLt; unfold sh; split_ifs <;> omega⟩
  invFun c := ⟨if c.val + r < n then c + r else c + r - n, by have := c.isLt; split_ifs <;> omega⟩
  left_inv c := by
    have := c.isLt
    apply Fin.ext; dsimp only [sh]; split_ifs <;> omega
  right_inv c := by
    have := c.isLt
    apply Fin.ext; dsimp only [sh]; split_ifs <;> omega

lemma rot_val {n r : ℕ} (hr : r < n) (c : Fin n) : (rot n r hr c).val = sh n r c := rfl

lemma nxt_sh {n r a b : ℕ} (hr : r < n) (ha : a < n) (hb : b < n) :
    nxt n (sh n r a) = sh n r b ↔ nxt n a = b := by
  unfold nxt sh; split_ifs <;> omega

lemma prv_nxt {n c : ℕ} (hc : c < n) : prv n (nxt n c) = c := by
  by_cases h : c + 1 = n
  · rw [nxt_last h]; unfold prv; simp only [↓reduceIte]; omega
  · rw [nxt_lt (by omega)]; unfold prv; simp

lemma exists_rot {n : ℕ} (hn : 4 ≤ n) (R : Finset ℕ) (hR : 2 * R.card < n) (hlt : ∀ c ∈ R, c < n) :
    ∃ r j, r < n ∧ Par n j ∧ ∀ c ∈ R, sh n r c ≠ 0 ∧ sh n r c ≠ 1 ∧ sh n r c ≠ j ∧
      sh n r c ≠ j + 1 := by
  rcases Nat.mod_two_eq_zero_or_one n with h2 | h2
  · obtain ⟨h, rfl⟩ : ∃ h, n = 2 * h := ⟨n / 2, by omega⟩
    have he : ∃ i, i < h ∧ 2 * i ∉ R ∧ 2 * i + 1 ∉ R := by
      by_contra hc
      push Not at hc
      have : Finset.range h ⊆ R.image fun c => c / 2 := by
        intro i hi
        rw [Finset.mem_image]
        by_cases h1 : 2 * i ∈ R
        · exact ⟨_, h1, by omega⟩
        · exact ⟨_, hc i (Finset.mem_range.1 hi) h1, by omega⟩
      have := (Finset.card_le_card this).trans Finset.card_image_le
      rw [Finset.card_range] at this
      omega
    have hf : ∃ i, i < h ∧ 2 * i + 1 ∉ R ∧ nxt (2 * h) (2 * i + 1) ∉ R := by
      by_contra hc
      push Not at hc
      have : Finset.range h ⊆ R.image fun c => prv (2 * h) c / 2 := by
        intro i hi
        rw [Finset.mem_image]
        have hi := Finset.mem_range.1 hi
        by_cases h1 : 2 * i + 1 ∈ R
        · exact ⟨_, h1, by rw [show prv (2 * h) (2 * i + 1) = 2 * i from rfl]; omega⟩
        · exact ⟨_, hc i hi h1, by rw [prv_nxt (by omega)]; omega⟩
      have := (Finset.card_le_card this).trans Finset.card_image_le
      rw [Finset.card_range] at this
      omega
    obtain ⟨i, hi, i1, i2⟩ := he
    obtain ⟨k, hk, k1, k2⟩ := hf
    have ne : ∀ c ∈ R, c ≠ 2 * i ∧ c ≠ 2 * i + 1 ∧ c ≠ 2 * k + 1 ∧ c ≠ nxt (2 * h) (2 * k + 1) :=
      fun c hc => ⟨fun e => i1 (e ▸ hc), fun e => i2 (e ▸ hc), fun e => k1 (e ▸ hc),
        fun e => k2 (e ▸ hc)⟩
    by_cases hs : sh (2 * h) (2 * i) (2 * k + 1) + 2 < 2 * h
    · refine ⟨2 * i, sh (2 * h) (2 * i) (2 * k + 1), by omega, Or.inr ⟨h2, ?_, hs⟩, ?_⟩
      · unfold sh; split_ifs <;> omega
      · intro c hc
        have h3 := ne c hc
        have h4 := hlt c hc
        unfold nxt at h3
        unfold sh at hs ⊢
        split_ifs at * <;> omega
    · refine ⟨2 * k + 1, 1, by omega, Or.inr ⟨h2, rfl, by omega⟩, ?_⟩
      intro c hc
      have h3 := ne c hc
      have h4 := hlt c hc
      unfold nxt at h3
      unfold sh at hs ⊢
      split_ifs at * <;> omega
  · have he : ∃ c, c < n ∧ c ∉ R ∧ nxt n c ∉ R := by
      by_contra hc
      push Not at hc
      have : Finset.range n ⊆ R ∪ R.image (prv n) := by
        intro i hi
        have hi := Finset.mem_range.1 hi
        rw [Finset.mem_union, Finset.mem_image]
        by_cases h1 : i ∈ R
        · exact Or.inl h1
        · exact Or.inr ⟨_, hc i hi h1, prv_nxt hi⟩
      have h1 := (Finset.card_le_card this).trans (Finset.card_union_le _ _)
      have h3 : (R.image (prv n)).card ≤ R.card := Finset.card_image_le
      rw [Finset.card_range] at h1
      omega
    obtain ⟨r, hr, r1, r2⟩ := he
    refine ⟨r, n, hr, Or.inl ⟨h2, rfl⟩, ?_⟩
    intro c hc
    have h3 : c ≠ r ∧ c ≠ nxt n r := ⟨fun e => r1 (e ▸ hc), fun e => r2 (e ▸ hc)⟩
    have h4 := hlt c hc
    unfold nxt at h3
    unfold sh
    split_ifs at * <;> omega

lemma self_inv {W : Type} (p : Equiv.Perm W) (x : W) : p (p⁻¹ x) = x := by
  rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]

lemma inv_self {W : Type} (p : Equiv.Perm W) (x : W) : p⁻¹ (p x) = x := by
  rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply]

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

/-! ### the induction over the 2-paths -/

section paths
variable {k : ℕ} {V : Type} [Fintype V] [Nonempty V] {n j : ℕ} {H : SimpleGraph V}
  {K : Fin k → SimpleGraph V} {last : Fin k} {L : V ≃ Fin n} {x y z : Fin k → V}

/-- `u` lies on the 2-path of the cycle `i` -/
def On (x y z : Fin k → V) (i : Fin k) (u : V) : Prop := u = x i ∨ u = y i ∨ u = z i

/-- the state after the 2-paths of the cycles in `S` are used -/
structure Inv (H : SimpleGraph V) (K : Fin k → SimpleGraph V) (last : Fin k) (x y z : Fin k → V)
    (S : Finset (Fin k)) (s : Pat k V) : Prop where
  symm : Symm H s
  two : TwoAll H s
  zero : Conn H s 0 ∧ Link H s 0
  one : Conn H s last.succ ∧ Link H s last.succ
  done : ∀ i ∈ S, Conn H s i.succ ∧ Link H s i.succ
  hor : ∀ i, i ≠ last → i ∉ S → ∀ τ u v, (K i).Adj u v → s.κ τ u v = i.succ
  free : ∀ i, i ≠ last → i ∉ S → ∀ u, On x y z i u → s.col 0 u = 0 ∧ s.col 1 u = 0

omit [Nonempty V] in
lemma Inv.step (ht : Fam n H K last L) (kc : ∀ i, (K i).Connected) (kt : ∀ i, Two (K i))
    (hd : ∀ i i', i ≠ last → i' ≠ last → i ≠ i' → ∀ u, On x y z i u → ¬ On x y z i' u)
    {S : Finset (Fin k)} {s : Pat k V} (h : Inv H K last x y z S s) {i : Fin k} (hi : i ≠ last)
    (hS : i ∉ S) {a b c : V} (hab : (K i).Adj a b) (hbc : (K i).Adj b c) (hac : a ≠ c)
    (hon : ∀ u, (u = a ∨ u = b ∨ u = c) → On x y z i u)
    (h0 : Conn H (psw i.succ a b c s) 0) :
    Inv H K last x y z (insert i S) (psw i.succ a b c s) := by
  classical
  have hK : ∀ i u v, (K i).Adj u v → H.Adj u v := fun i u v e => (ht.hH u v).2 ⟨i, e⟩
  have hf : ∀ u, (u = a ∨ u = b ∨ u = c) → s.col 0 u = 0 ∧ s.col 1 u = 0 :=
    fun u hu => h.free i hi hS u (hon u hu)
  have hr : Ready s (K i) i.succ a b c :=
    ⟨hab, hbc, hac, h.hor i hi hS, (hf a (Or.inl rfl)).1, (hf b (Or.inr (Or.inl rfl))).1,
      (hf b (Or.inr (Or.inl rfl))).2, (hf c (Or.inr (Or.inr rfl))).2⟩
  have same : ∀ i', i' ≠ i → Conn H s i'.succ ∧ Link H s i'.succ →
      Conn H (psw i.succ a b c s) i'.succ ∧ Link H (psw i.succ a b c s) i'.succ := by
    intro i' hi' h1
    have h2 := hr.same (H := H) (Fin.succ_ne_zero i') (fun e => hi' (Fin.succ_injective _ e))
    exact ⟨h2.conn h1.1, h2.link h1.2⟩
  refine ⟨psw_symm h.symm _ _ _ _, hr.two (hK i) h.two,
    ⟨h0, triple_link h.zero.2 (hK i _ _ hab) (hK i _ _ hbc) hac _ hf⟩,
    same last hi.symm h.one, ?_, ?_, ?_⟩
  · intro i' hi'
    by_cases e : i' = i
    · rw [e]; exact new_colour hr (hK i) (kc i) (kt i)
    · exact same i' e (h.done i' ((Finset.mem_insert.1 hi').resolve_left e))
  · intro i' hl hi' τ u v e
    have h1 : i' ≠ i := fun e => hi' (Finset.mem_insert.2 (Or.inl e))
    have h2 : ¬ (K i).Adj u v := fun e' => h1 (ht.dis _ _ u v e e')
    rw [psw_κ_zero, ite_eq_right_of_eq_false _ _ (eq_false ?_)]
    · exact h.hor i' hl (fun e => hi' (Finset.mem_insert.2 (Or.inr e))) τ u v e
    · rintro (⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
      · exact h2 hbc
      · exact h2 hbc.symm
      · exact h2 hab
      · exact h2 hab.symm
  · intro i' hl hi' u hu
    have h1 : i' ≠ i := fun e => hi' (Finset.mem_insert.2 (Or.inl e))
    have h2 := h.free i' hl (fun e => hi' (Finset.mem_insert.2 (Or.inr e))) u hu
    have h3 : ¬ (u = a ∨ u = b ∨ u = c) := fun e => hd i' i hl hi h1 u hu (hon u e)
    have ha : u ≠ a := fun e => h3 (Or.inl e)
    have hb : u ≠ b := fun e => h3 (Or.inr (Or.inl e))
    have hc : u ≠ c := fun e => h3 (Or.inr (Or.inr e))
    constructor
    · rw [psw_col]; simp [ha, hb, h2.1]
    · rw [psw_col]; simp [hb, hc, h2.2]

lemma Inv.exists (ht : Fam n H K last L) (kc : ∀ i, (K i).Connected) (kt : ∀ i, Two (K i))
    (hd : ∀ i i', i ≠ last → i' ≠ last → i ≠ i' → ∀ u, On x y z i u → ¬ On x y z i' u)
    (hxy : ∀ i, (K i).Adj (x i) (y i)) (hyz : ∀ i, (K i).Adj (y i) (z i)) (hxz : ∀ i, x i ≠ z i)
    {s : Pat k V} (h : Inv H K last x y z ∅ s) (S : Finset (Fin k)) :
    last ∉ S → ∃ s', Inv H K last x y z S s' := by
  classical
  induction S using Finset.induction_on with
  | empty => exact fun _ => ⟨s, h⟩
  | insert i S hS ih =>
    intro hl
    have hi : i ≠ last := fun e => hl (Finset.mem_insert.2 (Or.inl e.symm))
    obtain ⟨s', h'⟩ := ih fun e => hl (Finset.mem_insert.2 (Or.inr e))
    have hK : ∀ u v, (K i).Adj u v → H.Adj u v := fun u v e => (ht.hH u v).2 ⟨i, e⟩
    rcases triple h'.symm h'.two h'.zero.1 h'.zero.2 (hK _ _ (hxy i)) (hK _ _ (hyz i)) (hxz i)
      i.succ (h'.free i hi hS) with h0 | h0
    · exact ⟨_, h'.step ht kc kt hd hi hS (hxy i) (hyz i) (hxz i) (fun _ e => e) h0⟩
    · refine ⟨_, h'.step ht kc kt hd hi hS (hyz i).symm (hxy i).symm (hxz i).symm ?_ h0⟩
      rintro u (e | e | e)
      · exact Or.inr (Or.inr e)
      · exact Or.inr (Or.inl e)
      · exact Or.inl e

/-- free columns `0, 1, j, j + 1` of the last cycle give the decomposition -/
lemma of_cut {m : ℕ} (hm : 3 ≤ m) (ho : m % 2 = 1) (hn : 4 ≤ n) (hp : Par n j)
    (ht : Fam n H K last L) (kc : ∀ i, (K i).Connected) (kt : ∀ i, Two (K i))
    (hd : ∀ i i', i ≠ last → i' ≠ last → i ≠ i' → ∀ u, On x y z i u → ¬ On x y z i' u)
    (hxy : ∀ i, (K i).Adj (x i) (y i)) (hyz : ∀ i, (K i).Adj (y i) (z i)) (hxz : ∀ i, x i ≠ z i)
    (hc : ∀ i, i ≠ last → ∀ u, On x y z i u →
      (L u).val ≠ 0 ∧ (L u).val ≠ 1 ∧ (L u).val ≠ j ∧ (L u).val ≠ j + 1) :
    PermDecomp (boxProd (cycleGraph m) H) (k + 1) := by
  classical
  have h0 : Inv H K last x y z ∅ (base n j K last L) := by
    refine ⟨base_symm ht, base_two hn hp ht kt, ⟨base_conn0 hn hp ht, base_link0 hn hp ht⟩,
      ⟨base_conn1 hn hp ht, base_link1 hn hp ht⟩, fun i hi => absurd hi (Finset.notMem_empty i),
      fun i hi _ τ u v e => (base_old ht hi).2 e, fun i hi _ u hu => ?_⟩
    have := hc i hi u hu
    exact ⟨base_col0.2 (vA0.2 ⟨this.2.1, this.2.2.2⟩), base_col0.2 (vA1.2 ⟨this.1, this.2.2.1⟩)⟩
  obtain ⟨s, h⟩ := Inv.exists ht kc kt hd hxy hyz hxz h0 (Finset.univ.erase last) (by simp)
  have all : ∀ d, Conn H s d ∧ Link H s d := by
    intro d
    refine Fin.cases h.zero (fun i => ?_) d
    by_cases hi : i = last
    · rw [hi]; exact h.one
    · exact h.done i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)
  exact lift hm ho h.symm h.two (fun d => (all d).1) (fun d => (all d).2)

omit [Fintype V] [Nonempty V] in
lemma Fam.rot (ht : Fam n H K last L) {r : ℕ} (hr : r < n) :
    Fam n H K last (L.trans (rot n r hr)) := by
  refine ⟨ht.hH, fun u v => ?_, ht.dis⟩
  rw [ht.h1]
  simp only [Equiv.trans_apply, rot_val]
  rw [nxt_sh hr (L u).isLt (L v).isLt, nxt_sh hr (L v).isLt (L u).isLt]

end paths

lemma sh_ne {n r c : ℕ} (hr : r < n) (hc : c < n) (h1 : c ≠ r) (h2 : nxt n r ≠ c) :
    sh n r c ≠ 0 ∧ sh n r c ≠ 1 ∧ sh n r c ≠ n ∧ sh n r c ≠ n + 1 := by
  unfold nxt at h2; unfold sh; split_ifs at h2 ⊢ <;> omega

open HamDecomp.Start (ringGraph ringTwo ringConnected) in
/-- Stong (1991), Proposition 2 (p. 175), with one more hypothesis: `|V|` is odd or
`6 t ≤ |V| + 3`. For even `|V|` the construction needs two free edges of the last cycle at an
odd distance. Definition 3 does not give this distance, but the bound does. -/
theorem prop2_of_card :
    ∀ (m t : ℕ) (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V)
      (π : Fin t → Equiv.Perm V),
      3 ≤ m → Odd m → 4 ≤ t →
      (∀ i, (π i).IsCycleOn (Set.univ : Set V)) →
      (∀ i x, H.Adj x (π i x)) →
      (∀ i j, i ≠ j → ∀ x, π j x ≠ π i x ∧ π j x ≠ (π i)⁻¹ x) →
      (∀ e ∈ H.edgeSet, ∃ i x, e = s(x, π i x)) →
      HasOrthogonalCollection π →
      (Odd (Fintype.card V) ∨ 6 * t ≤ Fintype.card V + 3) →
      HamDecomp.HasHamiltonDecomp (boxProd (cycleGraph m) H) (t + 1) := by
  intro m t V _ _ H π hm ho ht4 hc ha hdis hcov ⟨last, ctr, e1, e2, _, hPE, hPP⟩ hcase
  have hne : Nonempty V := ⟨e1⟩
  have h5 : 5 ≤ Fintype.card V := by
    let f : Option (Fin t) → V := fun o => o.elim e1 (fun i => π i e1)
    have hf : Function.Injective f := by
      rintro (_ | i) (_ | j) h
      · rfl
      · exact absurd h (ha j e1).ne
      · exact absurd h.symm (ha i e1).ne
      · by_cases hij : i = j
        · rw [hij]
        · exact absurd h.symm (hdis i j hij e1).1
    have := Fintype.card_le_of_injective f hf
    rw [Fintype.card_option, Fintype.card_fin] at this
    omega
  have h3 : 3 ≤ Fintype.card V := by omega
  have ne2 : ∀ i c, (π i)⁻¹ c ≠ π i c := by
    intro i c h
    have h1 : π i (π i c) = c := by rw [← h, self_inv]
    have h2 := HamDecomp.Extend.through_cycle (π i) (hc i) (fun v => v ∈ ({c, π i c} : Finset V))
      ⟨c, by simp⟩ (by
        intro v hv
        rcases Finset.mem_insert.1 hv with rfl | hv
        · simp
        · rw [Finset.mem_singleton.1 hv, h1]; simp)
    have h4 : Fintype.card V ≤ ({c, π i c} : Finset V).card :=
      Finset.card_le_card (fun v _ => h2 v)
    have := Finset.card_le_two (a := c) (b := π i c)
    omega
  let x : Fin t → V := fun i => (π i)⁻¹ (ctr i)
  let y : Fin t → V := ctr
  let z : Fin t → V := fun i => π i (ctr i)
  have mem : ∀ i u, On x y z i u → u ∈ ({(π i)⁻¹ (ctr i), ctr i, π i (ctr i)} : Finset V) := by
    intro i u hu
    exact Finset.mem_insert.2 (hu.imp id fun h =>
      Finset.mem_insert.2 (h.imp id fun h => Finset.mem_singleton.2 h))
  have hd : ∀ i i', i ≠ last → i' ≠ last → i ≠ i' → ∀ u, On x y z i u → ¬ On x y z i' u :=
    fun i i' h1 h2 h u hu hu' => Finset.disjoint_left.1 (hPP i i' h1 h2 h) (mem i u hu) (mem i' u hu')
  let K : Fin t → SimpleGraph V := fun i => ringGraph (π i) (ha i)
  have kc : ∀ i, (K i).Connected := fun i => ringConnected (π i) (ha i) (hc i) h3
  have kt : ∀ i, Two (K i) := fun i => ringTwo (π i) (ha i) (hc i) h3
  have hxy : ∀ i, (K i).Adj (x i) (y i) := fun i => Or.inl (self_inv (π i) (ctr i)).symm
  have hyz : ∀ i, (K i).Adj (y i) (z i) := fun i => Or.inl rfl
  have hxz : ∀ i, x i ≠ z i := fun i => ne2 i (ctr i)
  obtain ⟨p, hp⟩ : ∃ p, Fintype.card V = p + 2 := ⟨Fintype.card V - 2, by omega⟩
  obtain ⟨e, he⟩ := rotate (π last) (hc last) hp
  have hn : ∀ x y : V, y = π last x ↔ nxt (p + 2) (e.symm x).val = (e.symm y).val := by
    intro x y
    have h1 : ((e.symm x) + 1).val = nxt (p + 2) (e.symm x).val := by
      have := (e.symm x).isLt
      rw [Fin.val_add]
      unfold nxt
      rw [Fin.val_one]
      split_ifs with h
      · rw [h, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    rw [← h1, ← Fin.ext_iff, Equiv.eq_symm_apply, he, Equiv.apply_symm_apply]
    exact eq_comm
  have hF : Fam (p + 2) H K last e.symm := by
    refine ⟨fun u v => ⟨fun h => ?_, ?_⟩, fun u v => or_congr (hn u v) (hn v u), ?_⟩
    · obtain ⟨i, w, hx⟩ := hcov s(u, v) h
      refine ⟨i, ?_⟩
      rcases Sym2.eq_iff.1 hx with ⟨rfl, h⟩ | ⟨h, rfl⟩
      · exact Or.inl h
      · exact Or.inr h
    · rintro ⟨i, h | h⟩
      · rw [h]; exact ha i u
      · rw [h]; exact (ha i v).symm
    · intro i j u v h1 h2
      by_contra hij
      have h1 : v = π i u ∨ u = π i v := h1
      have h2 : v = π j u ∨ u = π j v := h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact (hdis i j hij u).1 (h2.symm.trans h1)
      · exact (hdis i j hij v).2 (by rw [← h2, h1, inv_self])
      · exact (hdis i j hij u).2 (by rw [← h2, h1, inv_self])
      · exact (hdis i j hij v).1 (h2.symm.trans h1)
  have hcard : 3 ≤ Fintype.card (Fin m × V) := by
    rw [Fintype.card_prod, Fintype.card_fin]; nlinarith
  refine (perm_iff _ _ hcard).2 ?_
  have hcut : ∃ r j, ∃ _ : r < p + 2, Par (p + 2) j ∧ ∀ i, i ≠ last → ∀ u, On x y z i u →
      sh (p + 2) r (e.symm u).val ≠ 0 ∧ sh (p + 2) r (e.symm u).val ≠ 1 ∧
      sh (p + 2) r (e.symm u).val ≠ j ∧ sh (p + 2) r (e.symm u).val ≠ j + 1 := by
    by_cases hodd : Odd (Fintype.card V)
    · refine ⟨(e.symm e1).val, p + 2, (e.symm e1).isLt,
        Or.inl ⟨by rw [← hp]; exact Nat.odd_iff.1 hodd, rfl⟩, fun i hi u hu => ?_⟩
      have h1 := Finset.disjoint_left.1 (hPE i hi) (mem i u hu)
      simp only [hodd, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton, not_or] at h1
      refine sh_ne (e.symm e1).isLt (e.symm u).isLt (fun h => h1.1 ?_) (fun h => h1.2 ?_)
      · exact e.symm.injective (Fin.ext h)
      · exact (hn e1 u).2 h
    · have h6 := hcase.resolve_left hodd
      let R : Finset ℕ := (Finset.univ.erase last).biUnion fun i =>
        ({x i, y i, z i} : Finset V).image fun v => (e.symm v).val
      have hR : R.card ≤ (Finset.univ.erase last).card * 3 :=
        Finset.card_biUnion_le_card_mul _ _ _ fun i _ =>
          Finset.card_image_le.trans Finset.card_le_three
      rw [Finset.card_erase_of_mem (Finset.mem_univ last), Finset.card_univ, Fintype.card_fin] at hR
      obtain ⟨r, j, hr, hj, hc⟩ := exists_rot (n := p + 2) (by omega) R (by omega) (by
        intro c hc
        obtain ⟨i, _, hc⟩ := Finset.mem_biUnion.1 hc
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 hc
        exact (e.symm v).isLt)
      refine ⟨r, j, hr, hj, fun i hi u hu => hc _ ?_⟩
      exact Finset.mem_biUnion.2 ⟨i, Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩,
        Finset.mem_image.2 ⟨u, mem i u hu, rfl⟩⟩
  obtain ⟨r, j, hr, hj, hcut⟩ := hcut
  exact of_cut hm (Nat.odd_iff.1 ho) (by omega) hj (hF.rot hr) kc kt hd hxy hyz hxz hcut

end HamDecomp.StongProp2
