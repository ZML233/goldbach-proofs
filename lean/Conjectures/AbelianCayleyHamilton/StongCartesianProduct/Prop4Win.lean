import Conjectures.AbelianCayleyHamilton.StongCartesianProduct.Prop4Q

namespace HamDecomp.StongProp4
open SimpleGraph


section Win
variable {V : Type} [DecidableEq V] {ι : Type} (π : ι → Equiv.Perm V)

/-- The 2-path of cycle `p.1` with centre `p.2`. -/
def W (p : ι × V) : Finset V := {(π p.1)⁻¹ p.2, p.2, π p.1 p.2}

/-- Different cycles and disjoint 2-paths. -/
def Dj (p q : ι × V) : Prop := p.1 ≠ q.1 ∧ Disjoint (W π p) (W π q)

/-- All vertices of the 2-paths in a list. -/
def al : List (ι × V) → Finset V
  | [] => ∅
  | p :: L => W π p ∪ al L

structure Dec : Prop where
  ord : ∀ i, ∀ d : ℤ, d ≠ 0 → |d| ≤ 12 → ∀ x, (π i ^ d) x ≠ x
  dis : ∀ i j, i ≠ j → ∀ x, π i x ≠ π j x ∧ π i x ≠ (π j)⁻¹ x

variable {π}

theorem mem_W {p : ι × V} {x : V} :
    x ∈ W π p ↔ x = (π p.1)⁻¹ p.2 ∨ x = p.2 ∨ x = π p.1 p.2 := by
  simp [W]

theorem mem_W_comm {f : ι} {x y : V} : x ∈ W π (f, y) ↔ y ∈ W π (f, x) := by
  rw [mem_W, mem_W]
  dsimp only
  constructor
  · rintro (h | h | h)
    · right; right; rw [h, pai]
    · right; left; exact h.symm
    · left; rw [h, pia]
  · rintro (h | h | h)
    · right; right; rw [h, pai]
    · right; left; exact h.symm
    · left; rw [h, pia]

theorem Dj.symm {p q : ι × V} (h : Dj π p q) : Dj π q p := ⟨h.1.symm, h.2.symm⟩

theorem W_sub_al {L : List (ι × V)} {p : ι × V} (h : p ∈ L) : W π p ⊆ al π L := by
  induction L with
  | nil => simp at h
  | cons q L ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact Finset.subset_union_left
    · exact (ih h).trans Finset.subset_union_right

theorem mem_al {L : List (ι × V)} {x : V} : x ∈ al π L ↔ ∃ p ∈ L, x ∈ W π p := by
  induction L with
  | nil => simp [al]
  | cons q L ih => simp [al, ih]

theorem dis_al {L : List (ι × V)} {s : Finset V} :
    Disjoint s (al π L) ↔ ∀ p ∈ L, Disjoint s (W π p) := by
  constructor
  · exact fun h p hp => h.mono_right (W_sub_al hp)
  · intro h
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨p, hp, h'⟩ := mem_al.1 hx'
    exact Finset.disjoint_left.1 (h p hp) hx h'

theorem sum_al {L : List (ι × V)} (h : L.Pairwise (Dj π)) (g : V → ℕ) :
    ∑ u ∈ al π L, g u = (L.map fun p => ∑ u ∈ W π p, g u).sum := by
  induction L with
  | nil => simp [al]
  | cons q L ih =>
    rw [List.pairwise_cons] at h
    rw [al, Finset.sum_union (dis_al.2 fun p hp => (h.1 p hp).2), List.map_cons, List.sum_cons,
      ih h.2]

theorem inter_mem {A D : Finset V} {u : V} (h : A ∩ D = {u}) : u ∈ A ∧ u ∈ D := by
  have : u ∈ A ∩ D := by rw [h]; exact Finset.mem_singleton_self u
  exact Finset.mem_inter.1 this

/-- A 2-path that meets `D` only in `u` is disjoint from each subset of `D` without `u`. -/
theorem sdis {A D B : Finset V} {u : V} (h : A ∩ D = {u}) (hB : B ⊆ D) (hu : u ∉ B) :
    Disjoint A B := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  have : x ∈ A ∩ D := Finset.mem_inter.2 ⟨hx, hB hx'⟩
  rw [h, Finset.mem_singleton] at this
  exact hu (this ▸ hx')

variable (hπ : Dec π)
include hπ

omit [DecidableEq V] in
theorem ne1 (f : ι) (x : V) : (π f)⁻¹ x ≠ x ∧ π f x ≠ x ∧ (π f)⁻¹ x ≠ π f x := by
  have h1 := hπ.ord f (-1) (by norm_num) (by norm_num) x
  have h2 := hπ.ord f 1 (by norm_num) (by norm_num) x
  have h3 := hπ.ord f 2 (by norm_num) (by norm_num) x
  rw [zpow_neg_one] at h1
  rw [zpow_one] at h2
  refine ⟨h1, h2, fun e => h3 ?_⟩
  rw [zpow_two, Equiv.Perm.mul_apply, ← e, pai]

theorem card_W (p : ι × V) : (W π p).card = 3 := by
  obtain ⟨h1, h2, h3⟩ := ne1 hπ p.1 p.2
  exact Finset.card_eq_three.2 ⟨_, _, _, h1, h3, h2.symm, rfl⟩

theorem card_al {L : List (ι × V)} (h : L.Pairwise (Dj π)) : (al π L).card = 3 * L.length := by
  rw [Finset.card_eq_sum_ones, sum_al h]
  induction L with
  | nil => rfl
  | cons q L ih =>
    rw [List.map_cons, List.sum_cons, ih (List.pairwise_cons.1 h).2, List.length_cons,
      ← Finset.card_eq_sum_ones, card_W hπ]
    ring

omit hπ in
variable (π) in
/-- Single 2-paths of `f` and `g` at different vertices of `S` meet. -/
def Cr (D S : Finset V) (f g : ι) : Prop :=
  ∀ x y u v, u ∈ S → v ∈ S → u ≠ v → W π (f, x) ∩ D = {u} → W π (g, y) ∩ D = {v} →
    ¬ Disjoint (W π (f, x)) (W π (g, y))

omit hπ in
theorem Cr.symm {D S : Finset V} {f g : ι} (h : Cr π D S f g) : Cr π D S g f :=
  fun x y u v hu hv huv hx hy hd => h y x v u hv hu huv.symm hy hx hd.symm

theorem vd_iff {S : ℕ → V} {col : ℕ → ι} {D : Finset V} {s w k : ℕ} (hs : S s ∈ D) (hw : w < 4)
    (hk : k < 3) : vd S (fun w => π (col w)) D s w k ↔
      W π (col w, (π (col w) ^ ((k : ℤ) - 1)) (S s)) ∩ D = {S s} := by
  have hh : ∀ a b : V, a ≠ S s → b ≠ S s → ∀ A : Finset V, (∀ x, x ∈ A ↔ x = a ∨ x = b ∨ x = S s) →
      ((a ∉ D ∧ b ∉ D) ↔ A ∩ D = {S s}) := by
    intro a b ha hb A hA
    constructor
    · rintro ⟨h1, h2⟩
      ext x
      rw [Finset.mem_inter, hA, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, h⟩
        · exact absurd h h1
        · exact absurd h h2
        · rfl
      · rintro rfl
        exact ⟨Or.inr (Or.inr rfl), hs⟩
    · intro h
      constructor
      · intro h1
        have : a ∈ A ∩ D := Finset.mem_inter.2 ⟨(hA a).2 (Or.inl rfl), h1⟩
        rw [h, Finset.mem_singleton] at this
        exact ha this
      · intro h1
        have : b ∈ A ∩ D := Finset.mem_inter.2 ⟨(hA b).2 (Or.inr (Or.inl rfl)), h1⟩
        rw [h, Finset.mem_singleton] at this
        exact hb this
  unfold vd
  rw [slv_sl hw (by omega), slv_sl hw (by omega)]
  have a2 (w : ℕ) (z : V) : (π (col w) ^ (2 : ℤ)) z = π (col w) (π (col w) z) := by
    rw [zpow_two, Equiv.Perm.mul_apply]
  have am2 (w : ℕ) (z : V) : (π (col w) ^ (-2 : ℤ)) z = (π (col w))⁻¹ ((π (col w))⁻¹ z) := by
    rw [zpow_neg, zpow_two, mul_inv_rev, Equiv.Perm.mul_apply]
  have am1 (w : ℕ) (z : V) : (π (col w) ^ (-1 : ℤ)) z = (π (col w))⁻¹ z := by rw [zpow_neg_one]
  have a1 (w : ℕ) (z : V) : (π (col w) ^ (1 : ℤ)) z = π (col w) z := by rw [zpow_one]
  refine hh _ _ (hπ.ord _ _ ?_ ?_ _) (hπ.ord _ _ ?_ ?_ _) _ fun x => ?_
  · interval_cases k <;> decide
  · interval_cases k <;> decide
  · interval_cases k <;> decide
  · interval_cases k <;> decide
  · rw [mem_W]
    interval_cases k
    · have b0 : ((off 0 : ℕ) : ℤ) - 2 = -2 := rfl
      have b1 : ((off (0 + 1) : ℕ) : ℤ) - 2 = -1 := rfl
      have b2 : ((0 : ℕ) : ℤ) - 1 = -1 := rfl
      simp only [b0, b1, b2, am2, am1, pai]
    · have b0 : ((off 1 : ℕ) : ℤ) - 2 = -1 := rfl
      have b1 : ((off (1 + 1) : ℕ) : ℤ) - 2 = 1 := rfl
      have b2 : ((1 : ℕ) : ℤ) - 1 = 0 := rfl
      simp only [b0, b1, b2, a1, am1, zpow_zero, Equiv.Perm.one_apply]
      tauto
    · have b0 : ((off 2 : ℕ) : ℤ) - 2 = 1 := rfl
      have b1 : ((off (2 + 1) : ℕ) : ℤ) - 2 = 2 := rfl
      have b2 : ((2 : ℕ) : ℤ) - 1 = 1 := rfl
      simp only [b0, b1, b2, a1, a2, pia]
      tauto

variable [Fintype V]

omit hπ in
variable (π) in
/-- The number of 2-paths of cycle `f` that meet `D` only in `u`. -/
def sg (f : ι) (D : Finset V) (u : V) : ℕ :=
  (Finset.univ.filter fun x => W π (f, x) ∩ D = {u}).card

omit hπ in
theorem sg_pos {f : ι} {D : Finset V} {u : V} (h : sg π f D u ≠ 0) :
    ∃ x, W π (f, x) ∩ D = {u} := by
  obtain ⟨x, hx⟩ := Finset.card_ne_zero.1 h
  exact ⟨x, (Finset.mem_filter.1 hx).2⟩

theorem sg_eq (f : ι) (D : Finset V) (u : V) :
    sg π f D u = (if W π (f, (π f)⁻¹ u) ∩ D = {u} then 1 else 0) +
      (if W π (f, u) ∩ D = {u} then 1 else 0) +
      (if W π (f, π f u) ∩ D = {u} then 1 else 0) := by
  have h : (Finset.univ.filter fun x => W π (f, x) ∩ D = {u}) =
      (W π (f, u)).filter fun x => W π (f, x) ∩ D = {u} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨mem_W_comm.1 (inter_mem h).1, h⟩, fun h => h.2⟩
  obtain ⟨h1, h2, h3⟩ := ne1 hπ f u
  unfold sg
  have hW : W π (f, u) = {(π f)⁻¹ u, u, π f u} := rfl
  have m1 : (π f)⁻¹ u ∉ ({u, π f u} : Finset V) := by
    rw [Finset.mem_insert, Finset.mem_singleton]; tauto
  have m2 : u ∉ ({π f u} : Finset V) := by
    rw [Finset.mem_singleton]; exact h2.symm
  have hF : ∀ F : V → ℕ, ∑ x ∈ W π (f, u), F x = F ((π f)⁻¹ u) + F u + F (π f u) := by
    intro F
    rw [hW, Finset.sum_insert m1, Finset.sum_insert m2, Finset.sum_singleton, add_assoc]
  rw [h, Finset.card_filter, hF]

theorem sg_le (f : ι) (D : Finset V) (u : V) : sg π f D u ≤ 3 := by
  rw [sg_eq hπ]; split_ifs <;> omega

/-- The centre of a 2-path in `D` has no single 2-path. -/
theorem sg_cen {f : ι} {D : Finset V} {u : V} (h : W π (f, u) ⊆ D) : sg π f D u = 0 := by
  by_contra hc
  obtain ⟨x, hx⟩ := sg_pos hc
  have h1 := mem_W_comm.1 (inter_mem hx).1
  obtain ⟨n1, n2, n3⟩ := ne1 hπ f u
  have key : ∀ y, y ∈ W π (f, x) → y ∈ W π (f, u) → y = u := by
    intro y hy hy'
    have : y ∈ W π (f, x) ∩ D := Finset.mem_inter.2 ⟨hy, h hy'⟩
    rwa [hx, Finset.mem_singleton] at this
  have hx' : x = u := key x (mem_W.2 (Or.inr (Or.inl rfl))) h1
  subst hx'
  exact n2 (key _ (mem_W.2 (Or.inr (Or.inr rfl))) (mem_W.2 (Or.inr (Or.inr rfl))))

/-- A vertex of a 2-path in `D` has at most one single 2-path. -/
theorem sg_in {f : ι} {D : Finset V} {u x : V} (h : W π (f, x) ⊆ D) (hu : u ∈ W π (f, x)) :
    sg π f D u ≤ 1 := by
  obtain ⟨n1, n2, n3⟩ := ne1 hπ f u
  have key : ∀ z y, y ≠ u → y ∈ W π (f, z) → y ∈ D → ¬ W π (f, z) ∩ D = {u} := by
    intro z y hy hy1 hy2 e
    have : y ∈ W π (f, z) ∩ D := Finset.mem_inter.2 ⟨hy1, hy2⟩
    rw [e, Finset.mem_singleton] at this
    exact hy this
  rcases mem_W.1 hu with e | e | e
  · -- `x = π f u`
    have e' : x = π f u := by dsimp only at e; rw [e, pai]
    subst e'
    have hD : π f u ∈ D := h (mem_W.2 (Or.inr (Or.inl rfl)))
    rw [sg_eq hπ]
    have a1 := key u (π f u) n2 (mem_W.2 (Or.inr (Or.inr rfl))) hD
    have a2 := key (π f u) (π f u) n2 (mem_W.2 (Or.inr (Or.inl rfl))) hD
    simp only [a1, a2, ite_false]
    split_ifs <;> omega
  · dsimp only at e; subst e
    rw [sg_cen hπ h]; omega
  · have e' : x = (π f)⁻¹ u := by dsimp only at e; rw [e, pia]
    subst e'
    have hD : (π f)⁻¹ u ∈ D := h (mem_W.2 (Or.inr (Or.inl rfl)))
    rw [sg_eq hπ]
    have a1 := key u ((π f)⁻¹ u) n1 (mem_W.2 (Or.inl rfl)) hD
    have a2 := key ((π f)⁻¹ u) ((π f)⁻¹ u) n1 (mem_W.2 (Or.inr (Or.inl rfl))) hD
    simp only [a1, a2, ite_false]
    split_ifs <;> omega

/-- **Lemma 5.** -/
theorem count_single (f : ι) (D : Finset V) (h : ∀ x, (W π (f, x) ∩ D).Nonempty) :
    ∑ u ∈ D, sg π f D u + 3 * D.card =
      2 * Fintype.card V + (Finset.univ.filter fun x => W π (f, x) ⊆ D).card := by
  have h1 : ∑ u ∈ D, sg π f D u =
      ∑ x : V, if (W π (f, x) ∩ D).card = 1 then 1 else 0 := by
    unfold sg
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with hc
    · obtain ⟨u, hu⟩ := Finset.card_eq_one.1 hc
      rw [hu, Finset.sum_eq_single_of_mem u (inter_mem hu).2]
      · simp
      · intro v _ hv
        have : ¬ ({u} : Finset V) = {v} := fun e => hv (Finset.singleton_injective e).symm
        simp only [this, ite_false]
    · refine Finset.sum_eq_zero fun u _ => ?_
      have : ¬ W π (f, x) ∩ D = {u} := fun e => hc (by rw [e, Finset.card_singleton])
      simp only [this, ite_false]
  have h2 : 3 * D.card = ∑ x : V, (W π (f, x) ∩ D).card := by
    have e1 : ∀ x : V, (W π (f, x) ∩ D).card = ∑ u ∈ D, if u ∈ W π (f, x) then 1 else 0 := by
      intro x
      rw [← Finset.card_filter, Finset.inter_comm, Finset.filter_mem_eq_inter]
    simp only [e1]
    rw [Finset.sum_comm]
    have e2 : ∀ u ∈ D, (∑ x : V, if u ∈ W π (f, x) then 1 else 0) = 3 := by
      intro u _
      rw [← Finset.card_filter, ← card_W hπ (f, u)]
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact mem_W_comm
    rw [Finset.sum_congr rfl e2, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [h1, h2, ← Finset.sum_add_distrib, Finset.card_filter]
  have h3 : 2 * Fintype.card V = ∑ _x : V, 2 := by
    rw [Finset.sum_const, smul_eq_mul, mul_comm, Finset.card_univ]
  rw [h3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have c1 := Finset.card_pos.2 (h x)
  have c2 : (W π (f, x) ∩ D).card ≤ 3 := by
    rw [← card_W hπ (f, x)]; exact Finset.card_le_card Finset.inter_subset_left
  by_cases h4 : W π (f, x) ⊆ D
  · have : (W π (f, x) ∩ D).card = 3 := by rw [Finset.inter_eq_left.2 h4, card_W hπ]
    simp only [h4, this, ite_true]; norm_num
  · have : (W π (f, x) ∩ D).card ≠ 3 := by
      intro e
      refine h4 (Finset.inter_eq_left.1 (Finset.eq_of_subset_of_card_le Finset.inter_subset_left ?_))
      rw [e, card_W hπ]
    simp only [h4, ite_false]
    split_ifs <;> omega

theorem sg_ct {S : ℕ → V} {col : ℕ → ι} {D : Finset V} {s w : ℕ} (hs : S s ∈ D) (hw : w < 4) :
    sg π (col w) D (S s) = ct S (fun w => π (col w)) D s w := by
  classical
  rw [ct_eq, sg_eq hπ]
  simp only [vd_iff hπ hs hw (show 0 < 3 by norm_num), vd_iff hπ hs hw (show 1 < 3 by norm_num),
    vd_iff hπ hs hw (show 2 < 3 by norm_num)]
  have b0 : ((0 : ℕ) : ℤ) - 1 = -1 := rfl
  have b1 : ((1 : ℕ) : ℤ) - 1 = 0 := rfl
  have b2 : ((2 : ℕ) : ℤ) - 1 = 1 := rfl
  simp only [b0, b1, b2, zpow_neg_one, zpow_zero, zpow_one, Equiv.Perm.one_apply]

/-- **Lemma 6**, in terms of single 2-paths of four cycles at a set of three vertices. -/
theorem b4 {D T : Finset V} (hT : T.card = 3) (hTD : T ⊆ D) {a b c d : ι} (hab : a ≠ b)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (kab : Cr π D T a b) (kac : Cr π D T a c) (kad : Cr π D T a d) (kbc : Cr π D T b c)
    (kbd : Cr π D T b d) (kcd : Cr π D T c d) :
    ∑ u ∈ T, (sg π a D u + sg π b D u + sg π c D u + sg π d D u) ≤ 12 := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 hT
  let S : ℕ → V := fun s => if s = 0 then x else if s = 1 then y else z
  let col : ℕ → ι := fun w => if w = 0 then a else if w = 1 then b else if w = 2 then c else d
  have hS : ∀ s, S s ∈ ({x, y, z} : Finset V) := by
    intro s; simp only [S]; split_ifs <;> simp
  have hinj : ∀ s s', s < 3 → s' < 3 → s ≠ s' → S s ≠ S s' := by
    intro s s' hs hs' h
    interval_cases s <;> interval_cases s' <;> simp [S] at h ⊢ <;> tauto
  have hcol : ∀ w w', w < 4 → w' < 4 → w ≠ w' → col w ≠ col w' := by
    intro s s' hs hs' h
    interval_cases s <;> interval_cases s' <;> simp [col] at h ⊢ <;> tauto
  have hcr : ∀ w w', w < 4 → w' < 4 → w ≠ w' → Cr π D {x, y, z} (col w) (col w') := by
    intro s s' hs hs' h
    interval_cases s <;> interval_cases s' <;> first
      | exact absurd rfl h
      | exact kab
      | exact kac
      | exact kad
      | exact kbc
      | exact kbd
      | exact kcd
      | exact kab.symm
      | exact kac.symm
      | exact kad.symm
      | exact kbc.symm
      | exact kbd.symm
      | exact kcd.symm
  have M : Mdl S (fun w => π (col w)) D :=
    { mem := fun s _ => hTD (hS s)
      inj := hinj
      ord := fun w _ d hd hd' x => hπ.ord _ d hd hd' x
      dis := fun w w' hw hw' h x => hπ.dis _ _ (hcol w w' hw hw' h) x
      crs := by
        intro s s' w w' k k' hs hs' hw hw' hk hk' h h' h1 h2
        have g1 := (vd_iff hπ (hTD (hS s)) hw hk).1 h1
        have g2 := (vd_iff hπ (hTD (hS s')) hw' hk').1 h2
        have := hcr w w' hw hw' h' _ _ _ _ (hS s) (hS s') (hinj s s' hs hs' h) g1 g2
        rw [Finset.not_disjoint_iff] at this
        obtain ⟨v, v1, v2⟩ := this
        have hv : v ∉ D := by
          intro hv
          have e1 : v ∈ ({S s} : Finset V) := by rw [← g1]; exact Finset.mem_inter.2 ⟨v1, hv⟩
          have e2 : v ∈ ({S s'} : Finset V) := by rw [← g2]; exact Finset.mem_inter.2 ⟨v2, hv⟩
          rw [Finset.mem_singleton] at e1 e2
          exact hinj s s' hs hs' h (e1.symm.trans e2)
        have key : ∀ s w k : ℕ, k < 3 → w < 4 →
            v ∈ W π (col w, (π (col w) ^ ((k : ℤ) - 1)) (S s)) →
            v = slv S (fun w => π (col w)) (sl s w k) ∨
              v = slv S (fun w => π (col w)) (sl s w (k + 1)) := by
          intro s w k hk hw hv1
          have a1 (z : V) : π (col w) z = (π (col w) ^ (1 : ℤ)) z := by rw [zpow_one]
          have am1 (z : V) : (π (col w))⁻¹ z = (π (col w) ^ (-1 : ℤ)) z := by rw [zpow_neg_one]
          have n0 : v ≠ S s := fun e => hv (e ▸ hTD (hS s))
          rw [slv_sl hw (by omega), slv_sl hw (by omega)]
          rw [mem_W] at hv1
          dsimp only at hv1
          rw [am1, a1 ((π (col w) ^ ((k : ℤ) - 1)) (S s)), ← Equiv.Perm.mul_apply,
            ← Equiv.Perm.mul_apply, ← zpow_add, ← zpow_add] at hv1
          have z0 : (π (col w) ^ (0 : ℤ)) (S s) = S s := by rw [zpow_zero, Equiv.Perm.one_apply]
          interval_cases k
          · rcases hv1 with e | e | e
            · exact Or.inl e
            · exact Or.inr e
            · exact absurd (e.trans z0) n0
          · rcases hv1 with e | e | e
            · exact Or.inl e
            · exact absurd (e.trans z0) n0
            · exact Or.inr e
          · rcases hv1 with e | e | e
            · exact absurd (e.trans z0) n0
            · exact Or.inl e
            · exact Or.inr e
        rcases key s w k hk hw v1 with e1 | e1 <;> rcases key s' w' k' hk' hw' v2 with e2 | e2
        · exact Or.inl (e1.symm.trans e2)
        · exact Or.inr (Or.inl (e1.symm.trans e2))
        · exact Or.inr (Or.inr (Or.inl (e1.symm.trans e2)))
        · exact Or.inr (Or.inr (Or.inr (e1.symm.trans e2))) }
  have h := count_le M
  have e : ∀ s w, w < 4 → ct S (fun w => π (col w)) D s w = sg π (col w) D (S s) :=
    fun s w hw => (sg_ct hπ (hTD (hS s)) hw).symm
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add,
    e _ 0 (by norm_num), e _ 1 (by norm_num), e _ 2 (by norm_num), e _ 3 (by norm_num)] at h
  rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_insert (by simp [hyz]),
    Finset.sum_singleton]
  simp only [S, col] at h
  norm_num at h
  omega

end Win

/-! ### Maximum families: the first exchange lemma -/

section Lists
variable {β : Type}

open Classical in
/-- The number of members of a list with property `A`. -/
noncomputable def cn (A : β → Prop) : List β → ℕ
  | [] => 0
  | p :: L => (if A p then 1 else 0) + cn A L

theorem ls_le {L : List β} {g : β → ℕ} {m : ℕ} {A : β → Prop} (h1 : ∀ p ∈ L, g p ≤ m)
    (h2 : ∀ p ∈ L, g p ≠ 0 → A p) : (L.map g).sum ≤ m * cn A L := by
  induction L with
  | nil => simp
  | cons q L ih =>
    have i1 := ih (fun p hp => h1 p (List.mem_cons_of_mem _ hp))
      (fun p hp => h2 p (List.mem_cons_of_mem _ hp))
    have i2 := h1 q List.mem_cons_self
    have i3 := h2 q List.mem_cons_self
    rw [List.map_cons, List.sum_cons, cn, Nat.mul_add]
    split_ifs with h
    · omega
    · have : g q = 0 := by by_contra hc; exact h (i3 hc)
      omega

theorem cn_le (L : List β) : cn (fun _ => True) L = L.length := by
  induction L with
  | nil => rfl
  | cons q L ih => rw [cn, ih, List.length_cons]; simp [add_comm]

theorem ls_all {L : List β} {g : β → ℕ} {m : ℕ} (h1 : ∀ p ∈ L, g p ≤ m) :
    (L.map g).sum ≤ m * L.length := by
  rw [← cn_le L]
  exact ls_le h1 fun _ _ _ => trivial

theorem cn3 {L : List β} {A B C : β → Prop} (h1 : ∀ p ∈ L, A p → B p → False)
    (h2 : ∀ p ∈ L, B p → C p → False) (h3 : ∀ p ∈ L, C p → A p → False) :
    cn A L + cn B L + cn C L ≤ L.length := by
  induction L with
  | nil => simp [cn]
  | cons q L ih =>
    have i1 := ih (fun p hp => h1 p (List.mem_cons_of_mem _ hp))
      (fun p hp => h2 p (List.mem_cons_of_mem _ hp)) (fun p hp => h3 p (List.mem_cons_of_mem _ hp))
    have j1 := h1 q List.mem_cons_self
    have j2 := h2 q List.mem_cons_self
    have j3 := h3 q List.mem_cons_self
    simp only [cn, List.length_cons]
    split_ifs <;> first | omega | (exfalso; tauto)

theorem cn2 {L : List β} {A B : β → Prop} (h1 : ∀ p ∈ L, A p → B p → False) :
    cn A L + cn B L ≤ L.length := by
  have := cn3 (L := L) (A := A) (B := B) (C := fun _ => False) h1 (fun _ _ _ h => h)
    (fun _ _ h _ => h)
  omega

theorem map_add {L : List β} (g h : β → ℕ) :
    (L.map fun p => g p + h p).sum = (L.map g).sum + (L.map h).sum := by
  induction L with
  | nil => rfl
  | cons q L ih => simp only [List.map_cons, List.sum_cons, ih]; ring

end Lists

theorem pigB : ∀ g : Fin 3 → Fin 3 → Bool,
    (∀ i i' j j', i ≠ i' → j ≠ j' → g i j = true → g i' j' = true → False) →
    ∑ i, ∑ j, (if g i j = true then 1 else 0) ≤ 3 := by decide +kernel

theorem pig (f : Fin 3 → Fin 3 → ℕ) (h3 : ∀ i j, f i j ≤ 3) (hs : 10 ≤ ∑ i, ∑ j, f i j) :
    ∃ i i' j j', i ≠ i' ∧ j ≠ j' ∧ f i j ≠ 0 ∧ f i' j' ≠ 0 := by
  by_contra hc
  have h := pigB (fun i j => decide (f i j ≠ 0)) (by
    intro i i' j j' hi hj h1 h2
    exact hc ⟨i, i', j, j', hi, hj, of_decide_eq_true h1, of_decide_eq_true h2⟩)
  have : ∑ i, ∑ j, f i j ≤ 3 * ∑ i, ∑ j, (if decide (f i j ≠ 0) = true then 1 else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have := h3 i j
    by_cases h0 : f i j = 0
    · simp [h0]
    · simp only [ne_eq, h0, not_false_eq_true, decide_true, ite_true]; omega
  omega

section Sets
variable {V : Type} [DecidableEq V]

theorem ie3 (A B C : Finset V) : (A ∪ B ∪ C).card + (A ∩ B).card + (A ∩ C).card + (B ∩ C).card =
    A.card + B.card + C.card + (A ∩ B ∩ C).card := by
  have h1 := Finset.card_union_add_card_inter A B
  have h2 := Finset.card_union_add_card_inter (A ∪ B) C
  have h3 := Finset.card_union_add_card_inter (A ∩ C) (B ∩ C)
  rw [← Finset.union_inter_distrib_right] at h3
  have h4 : A ∩ C ∩ (B ∩ C) = A ∩ B ∩ C := by
    ext x; simp only [Finset.mem_inter]; tauto
  rw [h4] at h3
  omega

/-- Bound for a sum with support in `X` and small values on `Y`. -/
theorem bd1 {Z X Y : Finset V} {g : V → ℕ} (h3 : ∀ u, g u ≤ 3) (hX : ∀ u ∈ Z, g u ≠ 0 → u ∈ X)
    (hY : ∀ u ∈ Y, g u ≤ 1) : ∑ u ∈ Z, g u + 2 * (X ∩ Y).card ≤ 3 * X.card := by
  have h1 : ∑ u ∈ Z, g u ≤ ∑ u ∈ X, g u :=
    Finset.sum_le_sum_of_ne_zero hX
  have h2 : ∑ u ∈ X, (g u + if u ∈ Y then 2 else 0) ≤ ∑ _u ∈ X, 3 := by
    refine Finset.sum_le_sum fun u _ => ?_
    have := h3 u
    have := hY u
    split_ifs with h
    · have := this h; omega
    · omega
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
    Finset.filter_mem_eq_inter] at h2
  simp only [smul_eq_mul] at h2
  omega

theorem bd0 {Z X : Finset V} {g : V → ℕ} (h3 : ∀ u, g u ≤ 3) (hX : ∀ u ∈ Z, g u ≠ 0 → u ∈ X) :
    ∑ u ∈ Z, g u ≤ 3 * X.card := by
  have := bd1 (Y := ∅) h3 hX (fun u hu => by simp at hu)
  omega

end Sets

section Main
variable {V : Type} [DecidableEq V] {ι : Type} {π : ι → Equiv.Perm V}

/-- Take a member out of a family. -/
theorem split_fam {L : List (ι × V)} (hL : L.Pairwise (Dj π)) {p : ι × V} (hp : p ∈ L) :
    ∃ L', L.length = L'.length + 1 ∧ L'.Pairwise (Dj π) ∧ (∀ m ∈ L', Dj π p m) ∧
      (∀ m, m ∈ L ↔ m = p ∨ m ∈ L') ∧ al π L = W π p ∪ al π L' := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hp
  have hperm : (s ++ p :: t).Perm (p :: (s ++ t)) := List.perm_middle
  have h := (hperm.pairwise_iff (R := Dj π) (fun h => h.symm)).1 hL
  rw [List.pairwise_cons] at h
  refine ⟨s ++ t, by rw [hperm.length_eq, List.length_cons], h.2, h.1, fun m => ?_, ?_⟩
  · rw [hperm.mem_iff, List.mem_cons]
  · ext x
    have : x ∈ W π p ∪ al π (s ++ t) ↔ x ∈ al π (p :: (s ++ t)) := Iff.rfl
    rw [this, mem_al, mem_al]
    simp only [hperm.mem_iff]

variable {K : ℕ}

variable (π K) in
/-- No family has more than `K` members. -/
def Mx : Prop := ∀ L : List (ι × V), L.Pairwise (Dj π) → L.length ≤ K

variable (π K) in
/-- A maximum family inside `D`. -/
structure Fam (D : Finset V) (L : List (ι × V)) : Prop where
  pw : L.Pairwise (Dj π)
  len : L.length = K
  sub : al π L ⊆ D

theorem ex1 (hK : Mx π K) {L : List (ι × V)} (hL : L.Pairwise (Dj π)) (hl : L.length = K)
    {s : ι × V} (hs : ∀ m ∈ L, Dj π s m) : False := by
  have := hK (s :: L) (List.pairwise_cons.2 ⟨hs, hL⟩)
  rw [List.length_cons] at this
  omega

theorem ex2 (hK : Mx π K) {L : List (ι × V)} (hL : L.Pairwise (Dj π)) (hl : L.length + 1 = K)
    {s x : ι × V} (hsx : Dj π s x) (hs : ∀ m ∈ L, Dj π s m) (hx : ∀ m ∈ L, Dj π x m) : False := by
  refine ex1 hK (L := x :: L) (List.pairwise_cons.2 ⟨hx, hL⟩) hl (s := s) fun m hm => ?_
  rcases List.mem_cons.1 hm with rfl | hm
  · exact hsx
  · exact hs m hm

theorem ex3 (hK : Mx π K) {L : List (ι × V)} (hL : L.Pairwise (Dj π)) (hl : L.length + 2 = K)
    {s x y : ι × V} (hsx : Dj π s x) (hsy : Dj π s y) (hxy : Dj π x y) (hs : ∀ m ∈ L, Dj π s m)
    (hx : ∀ m ∈ L, Dj π x m) (hy : ∀ m ∈ L, Dj π y m) : False := by
  refine ex2 hK (L := y :: L) (List.pairwise_cons.2 ⟨hy, hL⟩) hl hsx (fun m hm => ?_)
    fun m hm => ?_
  · rcases List.mem_cons.1 hm with rfl | hm
    · exact hsy
    · exact hs m hm
  · rcases List.mem_cons.1 hm with rfl | hm
    · exact hxy
    · exact hx m hm

/-- A 2-path of an unused cycle meets each maximum family. -/
theorem Fam.nx (hK : Mx π K) {D : Finset V} {L : List (ι × V)} (h : Fam π K D L) {f : ι}
    (hf : ∀ m ∈ L, f ≠ m.1) (x : V) : (W π (f, x) ∩ D).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro he
  refine ex1 hK h.pw h.len (s := (f, x)) fun m hm => ⟨hf m hm, ?_⟩
  rw [← Finset.disjoint_iff_inter_eq_empty] at he
  exact he.mono_right ((W_sub_al hm).trans h.sub)

theorem Fam.sx (hK : Mx π K) {D : Finset V} {L : List (ι × V)} (h : Fam π K D L) {f : ι}
    (hf : ∀ m ∈ L, f ≠ m.1) {x u : V} (hx : W π (f, x) ∩ D = {u}) : u ∈ al π L := by
  by_contra hu
  refine ex1 hK h.pw h.len (s := (f, x)) fun m hm => ⟨hf m hm, ?_⟩
  exact sdis hx ((W_sub_al hm).trans h.sub) fun h' => hu (W_sub_al hm h')

/-- Single 2-paths of two unused cycles at different vertices of a member meet. -/
theorem Fam.cr (hK : Mx π K) {D : Finset V} {L : List (ι × V)} (h : Fam π K D L) {f g : ι}
    (hf : ∀ m ∈ L, f ≠ m.1) (hg : ∀ m ∈ L, g ≠ m.1) (hfg : f ≠ g) {l : ι × V} (hl : l ∈ L) :
    Cr π D (W π l) f g := by
  intro x y u v hu hv _ hx hy hd
  obtain ⟨L', h1, h2, h3, h4, _⟩ := split_fam h.pw hl
  have key : ∀ f x u, u ∈ W π l → (∀ m ∈ L, f ≠ m.1) → W π (f, x) ∩ D = {u} →
      ∀ m ∈ L', Dj π (f, x) m := by
    intro f x u hu hf hx m hm
    have hm' : m ∈ L := (h4 m).2 (Or.inr hm)
    exact ⟨hf m hm', sdis hx ((W_sub_al hm').trans h.sub)
      fun h' => Finset.disjoint_left.1 (h3 m hm).2 hu h'⟩
  exact ex2 hK h2 (by rw [← h1]; exact h.len) (s := (f, x)) (x := (g, y)) ⟨hfg, hd⟩
    (key f x u hu hf hx) (key g y v hv hg hy)

theorem fam_cons {L : List (ι × V)} (hL : L.Pairwise (Dj π)) {p : ι × V}
    (h : ∀ m ∈ L, Dj π p m) : (p :: L).Pairwise (Dj π) := List.pairwise_cons.2 ⟨h, hL⟩

theorem fam2 {D : Finset V} {L : List (ι × V)} (hL : L.Pairwise (Dj π)) (hl : L.length + 2 = K)
    (hD : al π L ⊆ D) {p q : ι × V} (hpq : Dj π p q) (hp : ∀ m ∈ L, Dj π p m)
    (hq : ∀ m ∈ L, Dj π q m) (hpD : W π p ⊆ D) (hqD : W π q ⊆ D) : Fam π K D (p :: q :: L) where
  pw := by
    refine fam_cons (fam_cons hL hq) fun m hm => ?_
    rcases List.mem_cons.1 hm with rfl | hm
    · exact hpq
    · exact hp m hm
  len := hl
  sub := Finset.union_subset hpD (Finset.union_subset hqD hD)

omit [DecidableEq V] in
theorem col2 {L : List (ι × V)} {p q : ι × V} {f : ι} (h1 : f ≠ p.1) (h2 : f ≠ q.1)
    (h : ∀ m ∈ L, f ≠ m.1) : ∀ m ∈ p :: q :: L, f ≠ m.1 := by
  intro m hm
  rcases List.mem_cons.1 hm with rfl | hm
  · exact h1
  · rcases List.mem_cons.1 hm with rfl | hm
    · exact h2
    · exact h m hm

theorem mem_al2 {L : List (ι × V)} {p q : ι × V} {u : V} :
    u ∈ al π (p :: q :: L) ↔ u ∈ W π p ∨ u ∈ W π q ∨ u ∈ al π L := by
  simp only [al, Finset.mem_union]

variable [Fintype V]

theorem n3_pos {f : ι} {x : V} {D : Finset V} (h : W π (f, x) ⊆ D) :
    1 ≤ (Finset.univ.filter fun x => W π (f, x) ⊆ D).card :=
  Finset.card_pos.2 ⟨x, by simpa using h⟩

theorem Fam.s2 (hK : Mx π K) {D : Finset V} {L : List (ι × V)} {p q : ι × V}
    (h : Fam π K D (p :: q :: L)) {f : ι} (hf : ∀ m ∈ p :: q :: L, f ≠ m.1) {u : V}
    (hu : sg π f D u ≠ 0) (hL : u ∉ al π L) : u ∈ W π p ∨ u ∈ W π q := by
  obtain ⟨z, hz⟩ := sg_pos hu
  rcases mem_al2.1 (h.sx hK hf hz) with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd h hL

theorem pa {P Q R P' X Y E : Prop} (g1 : P' ∨ R) (g2 : P' ∨ Q) (g3 : Y ∨ R)
    (h : ¬ (P' ∨ X ∨ Y) ∨ ¬ (P ∨ Q ∨ R)) (hE : Y → P' → E) : Q ∧ R ∨ E := by tauto

theorem pd {P Q R P' X Y : Prop} (g1 : P' ∨ Q) (g2 : P' ∨ P) (g3 : X ∨ Q) (g4 : Y ∨ P)
    (h : ¬ (P' ∨ X ∨ Y) ∨ ¬ (P ∨ Q ∨ R)) (hE : X → Y → P' → False) : P ∧ Q := by tauto

theorem pb {P Q R P' X Y : Prop} (g1 : X ∨ R) (g2 : X ∨ Q) (g3 : Y ∨ P)
    (h : ¬ (P' ∨ X ∨ Y) ∨ ¬ (P ∨ Q ∨ R)) : (P ∧ Q) ∧ R ∨ X ∧ Y := by tauto

variable (π K) in
/-- The configuration in the second half of the first exchange lemma. -/
structure Cf (L : List (ι × V)) (p q r p' x y : ι × V) (v1 v2 : V) : Prop where
  hL : L.Pairwise (Dj π)
  hl : L.length + 2 = K
  hp : ∀ m ∈ L, Dj π p m
  hq : ∀ m ∈ L, Dj π q m
  hr : ∀ m ∈ L, Dj π r m
  hp' : ∀ m ∈ L, Dj π p' m
  hx : ∀ m ∈ L, Dj π x m
  hy : ∀ m ∈ L, Dj π y m
  cpq : p.1 ≠ q.1
  cpr : p.1 ≠ r.1
  cqr : q.1 ≠ r.1
  pp : Dj π p' p
  pq : Dj π p' q
  pr : Dj π p' r
  cx : x.1 = p.1
  cy : y.1 = q.1
  xp : Disjoint (W π x) (W π p)
  xq : Disjoint (W π x) (W π q)
  xr : Disjoint (W π x) (W π r)
  yp : Disjoint (W π y) (W π p)
  yq : Disjoint (W π y) (W π q)
  yr : Disjoint (W π y) (W π r)
  hv1 : W π x ∩ W π p' = {v1}
  hv2 : W π y ∩ W π p' = {v2}
  hv : v1 ≠ v2

variable (π) in
def U3 (p q r : ι × V) : Finset V := W π p ∪ W π q ∪ W π r

variable (π) in
def cD (L : List (ι × V)) (p q r p' x y : ι × V) : Finset V :=
  al π L ∪ (U3 π p q r ∪ U3 π p' x y)

omit [Fintype V] in
theorem mem_U3 {p q r : ι × V} {u : V} :
    u ∈ U3 π p q r ↔ u ∈ W π p ∨ u ∈ W π q ∨ u ∈ W π r := by
  simp only [U3, Finset.mem_union, or_assoc]

omit [Fintype V] in
theorem dis_U3 {p q r : ι × V} {A : Finset V} :
    Disjoint A (U3 π p q r) ↔ Disjoint A (W π p) ∧ Disjoint A (W π q) ∧ Disjoint A (W π r) := by
  simp only [U3, Finset.disjoint_union_right, and_assoc]

omit [Fintype V] in
theorem al_dis {L : List (ι × V)} {s : ι × V} (hs : ∀ m ∈ L, Dj π s m) :
    Disjoint (al π L) (W π s) := (dis_al.2 fun m hm => (hs m hm).2).symm

section Cfg
variable {L : List (ι × V)} {p q r p' x y : ι × V} {v1 v2 : V}

omit [Fintype V]
theorem cD_sub : al π L ⊆ cD π L p q r p' x y ∧ W π p ⊆ cD π L p q r p' x y ∧
    W π q ⊆ cD π L p q r p' x y ∧ W π r ⊆ cD π L p q r p' x y ∧ W π p' ⊆ cD π L p q r p' x y ∧
    W π x ⊆ cD π L p q r p' x y ∧ W π y ⊆ cD π L p q r p' x y := by
  refine ⟨fun u h => ?_, fun u h => ?_, fun u h => ?_, fun u h => ?_, fun u h => ?_,
    fun u h => ?_, fun u h => ?_⟩ <;>
    · rw [cD, Finset.mem_union, Finset.mem_union, mem_U3, mem_U3]
      simp only [h, true_or, or_true]

variable (h : Cf π K L p q r p' x y v1 v2)
include h

theorem Cf.dU : Disjoint (U3 π p q r) (U3 π p' x y) := by
  rw [dis_U3]
  refine ⟨Disjoint.symm ?_, Disjoint.symm ?_, Disjoint.symm ?_⟩ <;> rw [dis_U3]
  · exact ⟨h.pp.2, h.pq.2, h.pr.2⟩
  · exact ⟨h.xp, h.xq, h.xr⟩
  · exact ⟨h.yp, h.yq, h.yr⟩

theorem Cf.dL : Disjoint (al π L) (U3 π p q r ∪ U3 π p' x y) := by
  rw [Finset.disjoint_union_right, dis_U3, dis_U3]
  exact ⟨⟨al_dis h.hp, al_dis h.hq, al_dis h.hr⟩, al_dis h.hp', al_dis h.hx, al_dis h.hy⟩

theorem Cf.F1 : Fam π K (cD π L p q r p' x y) (p' :: r :: L) :=
  fam2 h.hL h.hl cD_sub.1 h.pr h.hp' h.hr cD_sub.2.2.2.2.1 cD_sub.2.2.2.1

theorem Cf.F2 : Fam π K (cD π L p q r p' x y) (p' :: q :: L) :=
  fam2 h.hL h.hl cD_sub.1 h.pq h.hp' h.hq cD_sub.2.2.2.2.1 cD_sub.2.2.1

theorem Cf.F3 : Fam π K (cD π L p q r p' x y) (p' :: p :: L) :=
  fam2 h.hL h.hl cD_sub.1 h.pp h.hp' h.hp cD_sub.2.2.2.2.1 cD_sub.2.1

theorem Cf.F4 : Fam π K (cD π L p q r p' x y) (y :: r :: L) :=
  fam2 h.hL h.hl cD_sub.1 ⟨by rw [h.cy]; exact h.cqr, h.yr⟩ h.hy h.hr
    cD_sub.2.2.2.2.2.2 cD_sub.2.2.2.1

theorem Cf.F5 : Fam π K (cD π L p q r p' x y) (x :: r :: L) :=
  fam2 h.hL h.hl cD_sub.1 ⟨by rw [h.cx]; exact h.cpr, h.xr⟩ h.hx h.hr
    cD_sub.2.2.2.2.2.1 cD_sub.2.2.2.1

theorem Cf.F6 : Fam π K (cD π L p q r p' x y) (x :: q :: L) :=
  fam2 h.hL h.hl cD_sub.1 ⟨by rw [h.cx]; exact h.cpq, h.xq⟩ h.hx h.hq
    cD_sub.2.2.2.2.2.1 cD_sub.2.2.1

theorem Cf.F7 : Fam π K (cD π L p q r p' x y) (y :: p :: L) :=
  fam2 h.hL h.hl cD_sub.1 ⟨by rw [h.cy]; exact h.cpq.symm, h.yp⟩ h.hy h.hp
    cD_sub.2.2.2.2.2.2 cD_sub.2.1

theorem Cf.a1 : ∀ m ∈ p' :: r :: L, p.1 ≠ m.1 := col2 h.pp.1.symm h.cpr fun m hm => (h.hp m hm).1
theorem Cf.a2 : ∀ m ∈ p' :: q :: L, p.1 ≠ m.1 := col2 h.pp.1.symm h.cpq fun m hm => (h.hp m hm).1
theorem Cf.a4 : ∀ m ∈ y :: r :: L, p.1 ≠ m.1 :=
  col2 (by rw [h.cy]; exact h.cpq) h.cpr fun m hm => (h.hp m hm).1
theorem Cf.c1 : ∀ m ∈ p' :: r :: L, q.1 ≠ m.1 := col2 h.pq.1.symm h.cqr fun m hm => (h.hq m hm).1
theorem Cf.c3 : ∀ m ∈ p' :: p :: L, q.1 ≠ m.1 :=
  col2 h.pq.1.symm h.cpq.symm fun m hm => (h.hq m hm).1
theorem Cf.c5 : ∀ m ∈ x :: r :: L, q.1 ≠ m.1 :=
  col2 (by rw [h.cx]; exact h.cpq.symm) h.cqr fun m hm => (h.hq m hm).1
theorem Cf.d2 : ∀ m ∈ p' :: q :: L, r.1 ≠ m.1 :=
  col2 h.pr.1.symm h.cqr.symm fun m hm => (h.hr m hm).1
theorem Cf.d3 : ∀ m ∈ p' :: p :: L, r.1 ≠ m.1 :=
  col2 h.pr.1.symm h.cpr.symm fun m hm => (h.hr m hm).1
theorem Cf.d6 : ∀ m ∈ x :: q :: L, r.1 ≠ m.1 :=
  col2 (by rw [h.cx]; exact h.cpr.symm) h.cqr.symm fun m hm => (h.hr m hm).1
theorem Cf.d7 : ∀ m ∈ y :: p :: L, r.1 ≠ m.1 :=
  col2 (by rw [h.cy]; exact h.cqr.symm) h.cpr.symm fun m hm => (h.hr m hm).1
theorem Cf.e4 : ∀ m ∈ y :: r :: L, p'.1 ≠ m.1 :=
  col2 (by rw [h.cy]; exact h.pq.1) h.pr.1 fun m hm => (h.hp' m hm).1
theorem Cf.b5 : ∀ m ∈ x :: r :: L, p'.1 ≠ m.1 :=
  col2 (by rw [h.cx]; exact h.pp.1) h.pr.1 fun m hm => (h.hp' m hm).1
theorem Cf.b6 : ∀ m ∈ x :: q :: L, p'.1 ≠ m.1 :=
  col2 (by rw [h.cx]; exact h.pp.1) h.pq.1 fun m hm => (h.hp' m hm).1
theorem Cf.b7 : ∀ m ∈ y :: p :: L, p'.1 ≠ m.1 :=
  col2 (by rw [h.cy]; exact h.pq.1) h.pp.1 fun m hm => (h.hp' m hm).1

theorem Cf.pt {u : V} (hu : u ∈ U3 π p q r ∪ U3 π p' x y) : u ∉ al π L ∧
    (¬ (u ∈ W π p' ∨ u ∈ W π x ∨ u ∈ W π y) ∨ ¬ (u ∈ W π p ∨ u ∈ W π q ∨ u ∈ W π r)) := by
  refine ⟨fun h' => Finset.disjoint_left.1 h.dL h' hu, ?_⟩
  rcases Finset.mem_union.1 hu with hu | hu
  · exact Or.inl fun h' => Finset.disjoint_left.1 h.dU hu (mem_U3.2 h')
  · exact Or.inr fun h' => Finset.disjoint_left.1 h.dU (mem_U3.2 h') hu

theorem Cf.i1 (u : V) (h1 : u ∈ W π x) (h2 : u ∈ W π p') : u = v1 := by
  have : u ∈ W π x ∩ W π p' := Finset.mem_inter.2 ⟨h1, h2⟩
  rwa [h.hv1, Finset.mem_singleton] at this

theorem Cf.i2 (u : V) (h1 : u ∈ W π y) (h2 : u ∈ W π p') : u = v2 := by
  have : u ∈ W π y ∩ W π p' := Finset.mem_inter.2 ⟨h1, h2⟩
  rwa [h.hv2, Finset.mem_singleton] at this

variable [Fintype V]

theorem Cf.trip (hπ : Dec π) (hK : Mx π K) :
    ∑ u ∈ al π L, sg π p.1 (cD π L p q r p' x y) u + ∑ u ∈ al π L, sg π q.1 (cD π L p q r p' x y) u +
    ∑ u ∈ al π L, sg π r.1 (cD π L p q r p' x y) u +
    ∑ u ∈ al π L, sg π p'.1 (cD π L p q r p' x y) u ≤ 12 * L.length := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, sum_al h.hL]
  refine ls_all fun m hm => ?_
  have hm' : ∀ s t : ι × V, m ∈ s :: t :: L := fun s t =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)
  exact b4 hπ (card_W hπ m) ((W_sub_al hm).trans cD_sub.1) h.cpq h.cpr h.pp.1.symm h.cqr
    h.pq.1.symm h.pr.1.symm
    (h.F1.cr hK h.a1 h.c1 h.cpq (hm' _ _)) (h.F2.cr hK h.a2 h.d2 h.cpr (hm' _ _))
    (h.F4.cr hK h.a4 h.e4 h.pp.1.symm (hm' _ _)) (h.F3.cr hK h.c3 h.d3 h.cqr (hm' _ _))
    (h.F5.cr hK h.c5 h.b5 h.pq.1.symm (hm' _ _)) (h.F6.cr hK h.d6 h.b6 h.pr.1.symm (hm' _ _))

theorem Cf.Xa (hπ : Dec π) (hK : Mx π K) :
    ∑ u ∈ U3 π p q r ∪ U3 π p' x y, sg π p.1 (cD π L p q r p' x y) u +
      2 * (W π p ∩ W π q ∩ W π r).card ≤ 3 * (W π q ∩ W π r).card + 3 := by
  have := bd1 (Z := U3 π p q r ∪ U3 π p' x y) (X := W π q ∩ W π r ∪ {v2}) (Y := W π p)
    (g := sg π p.1 (cD π L p q r p' x y)) (sg_le hπ _ _) (fun u hu hs => by
      obtain ⟨n0, n1⟩ := h.pt hu
      rw [Finset.mem_union, Finset.mem_inter, Finset.mem_singleton]
      exact pa (h.F1.s2 hK h.a1 hs n0) (h.F2.s2 hK h.a2 hs n0) (h.F4.s2 hK h.a4 hs n0) n1
        (h.i2 u)) (fun u hu => sg_in hπ (x := p.2) cD_sub.2.1 hu)
  have l1 := Finset.card_union_le (W π q ∩ W π r) {v2}
  rw [Finset.card_singleton] at l1
  have o1 : (W π p ∩ W π q ∩ W π r).card ≤ ((W π q ∩ W π r ∪ {v2}) ∩ W π p).card := by
    refine Finset.card_le_card fun u hu => ?_
    simp only [Finset.mem_inter, Finset.mem_union] at hu ⊢
    exact ⟨Or.inl ⟨hu.1.2, hu.2⟩, hu.1.1⟩
  omega

theorem Cf.Xc (hπ : Dec π) (hK : Mx π K) :
    ∑ u ∈ U3 π p q r ∪ U3 π p' x y, sg π q.1 (cD π L p q r p' x y) u +
      2 * (W π p ∩ W π q ∩ W π r).card ≤ 3 * (W π p ∩ W π r).card + 3 := by
  have := bd1 (Z := U3 π p q r ∪ U3 π p' x y) (X := W π p ∩ W π r ∪ {v1}) (Y := W π q)
    (g := sg π q.1 (cD π L p q r p' x y)) (sg_le hπ _ _) (fun u hu hs => by
      obtain ⟨n0, n1⟩ := h.pt hu
      rw [Finset.mem_union, Finset.mem_inter, Finset.mem_singleton]
      exact pa (P := u ∈ W π q) (X := u ∈ W π y)
        (h.F1.s2 hK h.c1 hs n0) (h.F3.s2 hK h.c3 hs n0) (h.F5.s2 hK h.c5 hs n0)
        (n1.imp (fun h1 h2 => h1 (by tauto)) (fun h1 h2 => h1 (by tauto)))
        (h.i1 u)) (fun u hu => sg_in hπ (x := q.2) cD_sub.2.2.1 hu)
  have l1 := Finset.card_union_le (W π p ∩ W π r) {v1}
  rw [Finset.card_singleton] at l1
  have o1 : (W π p ∩ W π q ∩ W π r).card ≤ ((W π p ∩ W π r ∪ {v1}) ∩ W π q).card := by
    refine Finset.card_le_card fun u hu => ?_
    simp only [Finset.mem_inter, Finset.mem_union] at hu ⊢
    exact ⟨Or.inl ⟨hu.1.1, hu.2⟩, hu.1.2⟩
  omega

theorem Cf.Xd (hπ : Dec π) (hK : Mx π K) :
    ∑ u ∈ U3 π p q r ∪ U3 π p' x y, sg π r.1 (cD π L p q r p' x y) u +
      2 * (W π p ∩ W π q ∩ W π r).card ≤ 3 * (W π p ∩ W π q).card :=
  bd1 (Z := U3 π p q r ∪ U3 π p' x y) (X := W π p ∩ W π q) (Y := W π r)
    (g := sg π r.1 (cD π L p q r p' x y)) (sg_le hπ _ _) (fun u hu hs => by
      obtain ⟨n0, n1⟩ := h.pt hu
      rw [Finset.mem_inter]
      exact pd (h.F2.s2 hK h.d2 hs n0) (h.F3.s2 hK h.d3 hs n0) (h.F6.s2 hK h.d6 hs n0)
        (h.F7.s2 hK h.d7 hs n0) n1
        (fun h1 h2 h3 => h.hv ((h.i1 u h1 h3).symm.trans (h.i2 u h2 h3))))
    (fun u hu => sg_in hπ (x := r.2) cD_sub.2.2.2.1 hu)

theorem Cf.Xb (hπ : Dec π) (hK : Mx π K) :
    ∑ u ∈ U3 π p q r ∪ U3 π p' x y, sg π p'.1 (cD π L p q r p' x y) u ≤
      3 * (W π p ∩ W π q ∩ W π r).card + 3 * (W π x ∩ W π y).card := by
  have := bd0 (Z := U3 π p q r ∪ U3 π p' x y) (X := W π p ∩ W π q ∩ W π r ∪ W π x ∩ W π y)
    (g := sg π p'.1 (cD π L p q r p' x y)) (sg_le hπ _ _) (fun u hu hs => by
      obtain ⟨n0, n1⟩ := h.pt hu
      rw [Finset.mem_union, Finset.mem_inter, Finset.mem_inter, Finset.mem_inter]
      exact pb (h.F5.s2 hK h.b5 hs n0) (h.F6.s2 hK h.b6 hs n0) (h.F7.s2 hK h.b7 hs n0) n1)
  have l3 := Finset.card_union_le (W π p ∩ W π q ∩ W π r) (W π x ∩ W π y)
  omega

end Cfg

omit [Fintype V] in
theorem card_U3 (hπ : Dec π) {p q r : ι × V} (h1 : ¬ Disjoint (W π p) (W π q))
    (h2 : ¬ Disjoint (W π p) (W π r)) : (U3 π p q r).card ≤ 7 := by
  have j1 := Finset.card_pos.2 (Finset.not_disjoint_iff_nonempty_inter.1 h1)
  have j2 := Finset.card_pos.2 (Finset.not_disjoint_iff_nonempty_inter.1 h2)
  have a1 := Finset.card_union_add_card_inter (W π p) (W π q)
  have a2 := Finset.card_union_add_card_inter (W π p ∪ W π q) (W π r)
  rw [card_W hπ] at a2
  rw [card_W hπ, card_W hπ] at a1
  have h3 : (W π p ∩ W π r).card ≤ ((W π p ∪ W π q) ∩ W π r).card := by
    refine Finset.card_le_card fun u hu => ?_
    rw [Finset.mem_inter] at hu ⊢
    exact ⟨Finset.mem_union_left _ hu.1, hu.2⟩
  unfold U3
  omega

/-- Second half of the first exchange lemma. -/
theorem nc1b (hπ : Dec π) (hK : Mx π K) (hn : 6 * K + 9 ≤ Fintype.card V) {L : List (ι × V)}
    {p q r p' x y : ι × V} {v1 v2 : V} (h : Cf π K L p q r p' x y v1 v2) : False := by
  have ipq : ¬ Disjoint (W π p) (W π q) := fun e =>
    ex3 hK h.hL h.hl h.pp h.pq ⟨h.cpq, e⟩ h.hp' h.hp h.hq
  have ipr : ¬ Disjoint (W π p) (W π r) := fun e =>
    ex3 hK h.hL h.hl h.pp h.pr ⟨h.cpr, e⟩ h.hp' h.hp h.hr
  have ixy : ¬ Disjoint (W π x) (W π y) := fun e =>
    ex3 hK h.hL h.hl ⟨by rw [h.cx, h.cy]; exact h.cpq, e⟩ ⟨by rw [h.cx]; exact h.cpr, h.xr⟩
      ⟨by rw [h.cy]; exact h.cqr, h.yr⟩ h.hx h.hy h.hr
  have hT := h.trip hπ hK
  have Xa := h.Xa hπ hK
  have Xb := h.Xb hπ hK
  have Xc := h.Xc hπ hK
  have Xd := h.Xd hπ hK
  have na := count_single hπ p.1 _ (h.F1.nx hK h.a1)
  have nc := count_single hπ q.1 _ (h.F1.nx hK h.c1)
  have nd := count_single hπ r.1 _ (h.F2.nx hK h.d2)
  have nb := count_single hπ p'.1 _ (h.F4.nx hK h.e4)
  have hS : ∀ f, ∑ u ∈ cD π L p q r p' x y, sg π f (cD π L p q r p' x y) u =
      ∑ u ∈ al π L, sg π f (cD π L p q r p' x y) u +
      ∑ u ∈ U3 π p q r ∪ U3 π p' x y, sg π f (cD π L p q r p' x y) u := by
    intro f
    rw [← Finset.sum_union h.dL]; rfl
  have hDc : (cD π L p q r p' x y).card =
      3 * L.length + (U3 π p q r).card + (U3 π p' x y).card := by
    rw [cD, Finset.card_union_of_disjoint h.dL, Finset.card_union_of_disjoint h.dU,
      card_al hπ h.hL, add_assoc]
  rw [hS, hDc] at na nc nd nb
  have ta := n3_pos (f := p.1) (x := p.2) (D := cD π L p q r p' x y) cD_sub.2.1
  have tc := n3_pos (f := q.1) (x := q.2) (D := cD π L p q r p' x y) cD_sub.2.2.1
  have td := n3_pos (f := r.1) (x := r.2) (D := cD π L p q r p' x y) cD_sub.2.2.2.1
  have tb := n3_pos (f := p'.1) (x := p'.2) (D := cD π L p q r p' x y) cD_sub.2.2.2.2.1
  have hl := h.hl
  -- cardinalities
  have k1 : (U3 π p q r).card + _ + _ + _ = _ := ie3 (W π p) (W π q) (W π r)
  have k2 : (U3 π p' x y).card + _ + _ + _ = _ := ie3 (W π p') (W π x) (W π y)
  have k3 : ({v1} ∩ W π y : Finset V).card = 0 := by
    rw [Finset.card_eq_zero, Finset.singleton_inter_of_notMem]
    intro e
    exact h.hv (h.i2 v1 e (inter_mem h.hv1).2)
  rw [card_W hπ, card_W hπ, card_W hπ] at k1
  rw [card_W hπ, card_W hπ, card_W hπ, Finset.inter_comm (W π p') (W π x), h.hv1,
    Finset.inter_comm (W π p') (W π y), h.hv2, Finset.card_singleton, Finset.card_singleton,
    k3] at k2
  have j4 := Finset.card_pos.2 (Finset.not_disjoint_iff_nonempty_inter.1 ixy)
  have o6 := card_U3 hπ ipq ipr
  omega

/-- First half of the first exchange lemma: a member with ten single 2-paths. -/
theorem nc1a (hπ : Dec π) (hK : Mx π K) (hn : 6 * K + 9 ≤ Fintype.card V) {L : List (ι × V)}
    {p q r : ι × V} (hL : L.Pairwise (Dj π)) (hl : L.length + 1 = K)
    (hp : ∀ m ∈ L, Dj π p m) (hq : ∀ m ∈ L, Dj π q m) (hr : ∀ m ∈ L, Dj π r m)
    (cpq : p.1 ≠ q.1) (cpr : p.1 ≠ r.1) (cqr : q.1 ≠ r.1) :
    ∃ p' ∈ L, 10 ≤ ∑ u ∈ W π p', (sg π p.1 (al π L ∪ U3 π p q r) u +
      sg π q.1 (al π L ∪ U3 π p q r) u + sg π r.1 (al π L ∪ U3 π p q r) u) := by
  have ipq : ¬ Disjoint (W π p) (W π q) := fun h => ex2 hK hL hl ⟨cpq, h⟩ hp hq
  have ipr : ¬ Disjoint (W π p) (W π r) := fun h => ex2 hK hL hl ⟨cpr, h⟩ hp hr
  have dL : Disjoint (al π L) (U3 π p q r) := dis_U3.2 ⟨al_dis hp, al_dis hq, al_dis hr⟩
  have o6 := card_U3 hπ ipq ipr
  have k1 : (U3 π p q r).card + _ + _ + _ = _ := ie3 (W π p) (W π q) (W π r)
  rw [card_W hπ, card_W hπ, card_W hπ] at k1
  have o3 : (W π p ∩ W π q ∩ W π r).card ≤ 3 := by
    rw [← card_W hπ r]; exact Finset.card_le_card Finset.inter_subset_right
  have hDc : (al π L ∪ U3 π p q r).card = 3 * L.length + (U3 π p q r).card := by
    rw [Finset.card_union_of_disjoint dL, card_al hπ hL]
  have sL : al π L ⊆ al π L ∪ U3 π p q r := Finset.subset_union_left
  have sp : W π p ⊆ al π L ∪ U3 π p q r := fun u hu =>
    Finset.mem_union_right _ (mem_U3.2 (Or.inl hu))
  have sq : W π q ⊆ al π L ∪ U3 π p q r := fun u hu =>
    Finset.mem_union_right _ (mem_U3.2 (Or.inr (Or.inl hu)))
  have sr : W π r ⊆ al π L ∪ U3 π p q r := fun u hu =>
    Finset.mem_union_right _ (mem_U3.2 (Or.inr (Or.inr hu)))
  have hS : ∀ f, ∑ u ∈ al π L ∪ U3 π p q r, sg π f (al π L ∪ U3 π p q r) u =
      ∑ u ∈ al π L, sg π f (al π L ∪ U3 π p q r) u +
      ∑ u ∈ U3 π p q r, sg π f (al π L ∪ U3 π p q r) u := fun f => Finset.sum_union dL
  generalize al π L ∪ U3 π p q r = D at *
  have fam1 : ∀ s : ι × V, (∀ m ∈ L, Dj π s m) → W π s ⊆ D → Fam π K D (s :: L) := fun s h1 h2 =>
    ⟨fam_cons hL h1, hl, Finset.union_subset h2 sL⟩
  have col1 : ∀ (s t : ι × V), t.1 ≠ s.1 → (∀ m ∈ L, Dj π t m) → ∀ m ∈ s :: L, t.1 ≠ m.1 := by
    intro s f h1 h2 m hm
    rcases List.mem_cons.1 hm with rfl | hm
    · exact h1
    · exact (h2 m hm).1
  have Fp := fam1 p hp sp
  have Fq := fam1 q hq sq
  have Fr := fam1 r hr sr
  have na := count_single hπ p.1 D (Fq.nx hK (col1 q p cpq hp))
  have nc := count_single hπ q.1 D (Fp.nx hK (col1 p q cpq.symm hq))
  have nd := count_single hπ r.1 D (Fp.nx hK (col1 p r cpr.symm hr))
  rw [hS, hDc] at na nc nd
  have mal : ∀ (s : ι × V) u, u ∈ U3 π p q r → u ∈ al π (s :: L) → u ∈ W π s := by
    intro s u h1 h2
    rw [al, Finset.mem_union] at h2
    exact h2.resolve_right fun h => Finset.disjoint_left.1 dL h h1
  have Xa := bd0 (Z := U3 π p q r) (X := W π q ∩ W π r) (g := sg π p.1 D) (sg_le hπ _ _)
    (fun u hu h => by
      obtain ⟨z, hz⟩ := sg_pos h
      exact Finset.mem_inter.2 ⟨mal _ _ hu (Fq.sx hK (col1 q p cpq hp) hz),
        mal _ _ hu (Fr.sx hK (col1 r p cpr hp) hz)⟩)
  have Xc := bd0 (Z := U3 π p q r) (X := W π p ∩ W π r) (g := sg π q.1 D) (sg_le hπ _ _)
    (fun u hu h => by
      obtain ⟨z, hz⟩ := sg_pos h
      exact Finset.mem_inter.2 ⟨mal _ _ hu (Fp.sx hK (col1 p q cpq.symm hq) hz),
        mal _ _ hu (Fr.sx hK (col1 r q cqr hq) hz)⟩)
  have Xd := bd0 (Z := U3 π p q r) (X := W π p ∩ W π q) (g := sg π r.1 D) (sg_le hπ _ _)
    (fun u hu h => by
      obtain ⟨z, hz⟩ := sg_pos h
      exact Finset.mem_inter.2 ⟨mal _ _ hu (Fp.sx hK (col1 p r cpr.symm hr) hz),
        mal _ _ hu (Fq.sx hK (col1 q r cqr.symm hr) hz)⟩)
  by_contra hc
  have : ∀ m ∈ L, ∑ u ∈ W π m, (sg π p.1 D u + sg π q.1 D u + sg π r.1 D u) ≤ 9 := by
    intro m hm
    by_contra h
    exact hc ⟨m, hm, by omega⟩
  have := ls_all this
  rw [← sum_al hL, Finset.sum_add_distrib, Finset.sum_add_distrib] at this
  omega

theorem ten (hπ : Dec π) {D T : Finset V} (hT : T.card = 3) {C : Fin 3 → ι}
    (h : 10 ≤ ∑ u ∈ T, (sg π (C 0) D u + sg π (C 1) D u + sg π (C 2) D u)) :
    ∃ i i' u v x y, i ≠ i' ∧ u ≠ v ∧ u ∈ T ∧ v ∈ T ∧ W π (C i, x) ∩ D = {u} ∧
      W π (C i', y) ∩ D = {v} := by
  obtain ⟨t0, t1, t2, t01, t02, t12, ht⟩ := Finset.card_eq_three.1 hT
  let T' : Fin 3 → V := ![t0, t1, t2]
  have hTm : ∀ j, T' j ∈ T := by
    intro j; rw [ht]; fin_cases j <;> simp [T']
  have hTi : ∀ i j, i ≠ j → T' i ≠ T' j := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [T'] at h ⊢ <;> tauto
  obtain ⟨i, i', j, j', hi, hj, n1, n2⟩ := pig (fun i j => sg π (C i) D (T' j))
    (fun i j => sg_le hπ _ _ _) (by
      rw [ht, Finset.sum_insert (by simp [t01, t02]), Finset.sum_insert (by simp [t12]),
        Finset.sum_singleton] at h
      simp only [Fin.sum_univ_three, T', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      omega)
  obtain ⟨x, hx⟩ := sg_pos n1
  obtain ⟨y, hy⟩ := sg_pos n2
  exact ⟨i, i', _, _, x, y, hi, hTi j j' hj, hTm j, hTm j', hx, hy⟩

/-- **First exchange lemma**: two unused cycles have no private 2-paths at the same member of a
maximum family. -/
theorem nc1 (hπ : Dec π) (hK : Mx π K) (hn : 6 * K + 9 ≤ Fintype.card V) {L : List (ι × V)}
    {p q r : ι × V} (hL : L.Pairwise (Dj π)) (hl : L.length + 1 = K)
    (hp : ∀ m ∈ L, Dj π p m) (hq : ∀ m ∈ L, Dj π q m) (hr : ∀ m ∈ L, Dj π r m)
    (cpq : p.1 ≠ q.1) (cpr : p.1 ≠ r.1) (cqr : q.1 ≠ r.1) : False := by
  obtain ⟨p', hp'L, hp'⟩ := nc1a hπ hK hn hL hl hp hq hr cpq cpr cqr
  have sL : al π L ⊆ al π L ∪ U3 π p q r := Finset.subset_union_left
  have sU : ∀ s : ι × V, W π s ⊆ U3 π p q r → W π s ⊆ al π L ∪ U3 π p q r := fun s h =>
    h.trans Finset.subset_union_right
  let G : Fin 3 → ι × V := ![p, q, r]
  have hG : ∀ i, W π (G i) ⊆ al π L ∪ U3 π p q r := by
    intro i u hu
    refine Finset.mem_union_right _ (mem_U3.2 ?_)
    fin_cases i
    · exact Or.inl hu
    · exact Or.inr (Or.inl hu)
    · exact Or.inr (Or.inr hu)
  have hGL : ∀ i, ∀ m ∈ L, Dj π (G i) m := by
    intro i
    fin_cases i
    · exact hp
    · exact hq
    · exact hr
  have hGc : ∀ i j, i ≠ j → (G i).1 ≠ (G j).1 := by
    intro i j h
    fin_cases i <;> fin_cases j
    · exact absurd rfl h
    · exact cpq
    · exact cpr
    · exact cpq.symm
    · exact absurd rfl h
    · exact cqr
    · exact cpr.symm
    · exact cqr.symm
    · exact absurd rfl h
  obtain ⟨i, i', u, v, x, y, hi, huv, hu, hv, hx, hy⟩ :=
    ten hπ (card_W hπ p') (C := fun i => (G i).1) hp'
  generalize al π L ∪ U3 π p q r = D at *
  obtain ⟨k, hk1, hk2⟩ : ∃ k, i ≠ k ∧ i' ≠ k := by
    have : ∀ i i' : Fin 3, ∃ k, i ≠ k ∧ i' ≠ k := by decide
    exact this i i'
  obtain ⟨L', l1, l2, l3, l4, l5⟩ := split_fam hL hp'L
  have sL' : ∀ m ∈ L', m ∈ L := fun m hm => (l4 m).2 (Or.inr hm)
  have hTn : ∀ u ∈ W π p', ∀ i, u ∉ W π (G i) := fun u hu i h =>
    Finset.disjoint_left.1 (hGL i p' hp'L).2 h hu
  have key : ∀ i x u, u ∈ W π p' → W π ((G i).1, x) ∩ D = {u} →
      (∀ m ∈ L', Dj π ((G i).1, x) m) ∧ (∀ j, Disjoint (W π ((G i).1, x)) (W π (G j))) ∧
      W π ((G i).1, x) ∩ W π p' = {u} := by
    intro i x u hu hx
    refine ⟨fun m hm => ⟨(hGL i m (sL' m hm)).1, ?_⟩, fun j => sdis hx (hG j) (hTn u hu j), ?_⟩
    · exact sdis hx ((W_sub_al (sL' m hm)).trans sL) fun h =>
        Finset.disjoint_left.1 (l3 m hm).2 hu h
    · refine Finset.Subset.antisymm ?_ ?_
      · rw [← hx]
        exact Finset.inter_subset_inter_left ((W_sub_al hp'L).trans sL)
      · rw [Finset.singleton_subset_iff]
        exact Finset.mem_inter.2 ⟨(inter_mem hx).1, hu⟩
  obtain ⟨x1, x2, x3⟩ := key i x u hu hx
  obtain ⟨y1, y2, y3⟩ := key i' y v hv hy
  exact nc1b hπ hK hn (L := L') (p := G i) (q := G i') (r := G k) (p' := p')
    { hL := l2
      hl := by omega
      hp := fun m hm => hGL i m (sL' m hm)
      hq := fun m hm => hGL i' m (sL' m hm)
      hr := fun m hm => hGL k m (sL' m hm)
      hp' := l3
      hx := x1
      hy := y1
      cpq := hGc _ _ hi
      cpr := hGc _ _ hk1
      cqr := hGc _ _ hk2
      pp := (hGL i p' hp'L).symm
      pq := (hGL i' p' hp'L).symm
      pr := (hGL k p' hp'L).symm
      cx := rfl
      cy := rfl
      xp := x2 i
      xq := x2 i'
      xr := x2 k
      yp := y2 i
      yq := y2 i'
      yr := y2 k
      hv1 := x3
      hv2 := y3
      hv := huv }

end Main

/-! ### The full configurations -/

end HamDecomp.StongProp4
