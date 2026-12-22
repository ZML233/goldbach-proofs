import Mathlib
import Conjectures.AbelianCayleyHamilton.FourRegularComplete
import Conjectures.AbelianCayleyHamilton.SixRegularOddOrder
import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder
import Conjectures.AbelianCayleyHamilton.LexicographicAndEquipartite.Equipartite

namespace LexEquipartiteProof

open SimpleGraph Equiv

/-! ### Section 4: Lemma B and Part 1 (Lexicographic Product Theorem) -/

lemma perm_pow_ne_self_of_lt {V : Type} [Fintype V] [DecidableEq V]
    (π : Perm V) (hcyc : π.IsCycleOn Set.univ) (v0 : V)
    {d : ℕ} (hd0 : 0 < d) (hd : d < Fintype.card V) :
    (π ^ d) v0 ≠ v0 := by
  intro heq
  have hf : π.IsCycleOn ((Finset.univ : Finset V) : Set V) := by simpa using hcyc
  have hmul : ∀ q : ℕ, ((π ^ d) ^ q) v0 = v0 := by
    intro q
    induction q with
    | zero => rfl
    | succ q ih => rw [pow_succ', Perm.mul_apply, ih, heq]
  have hmod : ∀ k : ℕ, (π ^ k) v0 = (π ^ (k % d)) v0 := by
    intro k
    conv_lhs => rw [← Nat.mod_add_div k d]
    rw [pow_add, Perm.mul_apply, pow_mul, hmul]
  let S : Finset V := (Finset.range d).image (fun i => (π ^ i) v0)
  have hsub : (Finset.univ : Finset V) ⊆ S := by
    intro y _
    obtain ⟨k, _, rfl⟩ := hf.exists_pow_eq (Finset.mem_univ v0) (Finset.mem_univ y)
    rw [hmod k]
    exact Finset.mem_image.mpr ⟨k % d, Finset.mem_range.mpr (Nat.mod_lt k hd0), rfl⟩
  have hcard1 : Fintype.card V ≤ S.card := by
    simpa using Finset.card_le_card hsub
  have hcard2 : S.card ≤ d := by
    calc S.card ≤ (Finset.range d).card := Finset.card_image_le
      _ = d := Finset.card_range d
  omega

lemma two_mul_add_one_le_card {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {s : ℕ} (hs : 1 ≤ s)
    (h : HamDecomp.HasHamiltonDecomp G s) :
    2 * s + 1 ≤ Fintype.card V := by
  have hn3 : 3 ≤ Fintype.card V := card_ge_three_of_hd hs h
  obtain ⟨π, hcyc, _, hdis, _⟩ := (HamDecomp.perm_iff G s hn3).mp h
  obtain ⟨v0⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  let f : Option (Fin s ⊕ Fin s) → V := fun x =>
    match x with
    | none => v0
    | some (Sum.inl i) => π i v0
    | some (Sum.inr i) => (π i)⁻¹ v0
  have hne1 : ∀ i : Fin s, π i v0 ≠ v0 := by
    intro i
    have h1 := perm_pow_ne_self_of_lt (π i) (hcyc i) v0 (by omega) (by omega : 1 < Fintype.card V)
    simpa using h1
  have hne2 : ∀ i : Fin s, π i (π i v0) ≠ v0 := by
    intro i
    have h2 := perm_pow_ne_self_of_lt (π i) (hcyc i) v0 (by omega) (by omega : 2 < Fintype.card V)
    simpa [pow_two] using h2
  have hf_inj : Function.Injective f := by
    intro a b hab
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some sb =>
        cases sb with
        | inl j => exact False.elim (hne1 j hab.symm)
        | inr j =>
          dsimp [f] at hab
          have : π j v0 = v0 := by simpa using congrArg (π j) hab
          exact False.elim (hne1 j this)
    | some sa =>
      cases b with
      | none =>
        cases sa with
        | inl i => exact False.elim (hne1 i hab)
        | inr i =>
          dsimp [f] at hab
          have : v0 = π i v0 := by simpa using congrArg (π i) hab
          exact False.elim (hne1 i this.symm)
      | some sb =>
        cases sa with
        | inl i =>
          cases sb with
          | inl j =>
            by_cases hij : i = j
            · subst hij; rfl
            · exact False.elim ((hdis i j hij v0).1 hab.symm)
          | inr j =>
            by_cases hij : i = j
            · subst hij
              dsimp [f] at hab
              have : π i (π i v0) = v0 := by simpa using congrArg (π i) hab
              exact False.elim (hne2 i this)
            · exact False.elim ((hdis j i (Ne.symm hij) v0).2 hab)
        | inr i =>
          cases sb with
          | inl j =>
            by_cases hij : i = j
            · subst hij
              dsimp [f] at hab
              have : v0 = π i (π i v0) := by simpa using congrArg (π i) hab
              exact False.elim (hne2 i this.symm)
            · exact False.elim ((hdis i j hij v0).2 hab.symm)
          | inr j =>
            by_cases hij : i = j
            · subst hij; rfl
            · exfalso
              have h' : (π i)⁻¹ v0 = (π j)⁻¹ v0 := hab
              have hw : π j ((π i)⁻¹ v0) = π i ((π i)⁻¹ v0) := by
                calc π j ((π i)⁻¹ v0) = π j ((π j)⁻¹ v0) := by rw [h']
                  _ = v0 := by simp
                  _ = π i ((π i)⁻¹ v0) := by simp
              exact (hdis i j hij ((π i)⁻¹ v0)).1 hw
  have hle := Fintype.card_le_of_injective f hf_inj
  rw [Fintype.card_option, Fintype.card_sum, Fintype.card_fin] at hle
  omega

lemma addOrderOf_ge_three {A : Type*} [AddCommGroup A] [Fintype A] {x : A}
    (hx0 : x ≠ 0) (hx2 : x + x ≠ 0) : 3 ≤ addOrderOf x := by
  have hpos : 0 < addOrderOf x := addOrderOf_pos x
  have h1 : addOrderOf x ≠ 1 := by
    intro h
    have hz : addOrderOf x • x = 0 := by simp [addOrderOf_nsmul_eq_zero]
    rw [h, one_nsmul] at hz
    exact hx0 hz
  have h2 : addOrderOf x ≠ 2 := by
    intro h
    have hz : addOrderOf x • x = 0 := by simp [addOrderOf_nsmul_eq_zero]
    rw [h, two_nsmul] at hz
    exact hx2 hz
  omega

lemma zmod_zsmul_one {k : ℕ} [NeZero k] (x : ZMod k) :
    ((x.val : ℤ) • (1 : ZMod k)) = x := by
  rw [natCast_zsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

lemma zmod_one_ne_zero {m : ℕ} (hm : 2 ≤ m) : (1 : ZMod m) ≠ 0 := by
  have : Fact (1 < m) := ⟨by omega⟩
  intro h
  have hv := ZMod.val_one m
  rw [h, ZMod.val_zero] at hv
  omega

lemma addCayley_four_adj {A : Type*} [AddCommGroup A] {a b : A}
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (p q : A) :
    (SimpleGraph.addCayley ({a, -a, b, -b} : Set A)).Adj p q ↔
      q - p = a ∨ q - p = -a ∨ q - p = b ∨ q - p = -b := by
  rw [SimpleGraph.addCayley_adj]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, (h | h | h | h) | (h | h | h | h)⟩
    · exact Or.inl (by rw [← h]; abel)
    · exact Or.inr (Or.inl (by rw [← h]; abel))
    · exact Or.inr (Or.inr (Or.inl (by rw [← h]; abel)))
    · exact Or.inr (Or.inr (Or.inr (by rw [← h]; abel)))
    · exact Or.inr (Or.inl (by rw [← h]; abel))
    · exact Or.inl (neg_injective (by rw [← h]; abel))
    · exact Or.inr (Or.inr (Or.inr (by rw [← h]; abel)))
    · exact Or.inr (Or.inr (Or.inl (neg_injective (by rw [← h]; abel))))
  · rintro (h | h | h | h)
    · refine ⟨fun heq => ha0 (by rw [heq, sub_self] at h; exact h.symm), Or.inl (Or.inl ?_)⟩
      rw [← h]; abel
    · refine ⟨fun heq => ha0 (by rw [heq, sub_self] at h; exact neg_eq_zero.mp h.symm),
        Or.inl (Or.inr (Or.inl ?_))⟩
      rw [← h]; abel
    · refine ⟨fun heq => hb0 (by rw [heq, sub_self] at h; exact h.symm),
        Or.inl (Or.inr (Or.inr (Or.inl ?_)))⟩
      rw [← h]; abel
    · refine ⟨fun heq => hb0 (by rw [heq, sub_self] at h; exact neg_eq_zero.mp h.symm),
        Or.inl (Or.inr (Or.inr (Or.inr ?_)))⟩
      rw [← h]; abel

lemma lemma_B_card3 {m : ℕ} (hm : 3 ≤ m) :
    HamDecomp.HasHamiltonDecomp (lexProd (cycZMod m) (cycZMod 3)) 4 := by
  have : NeZero m := ⟨by omega⟩
  let A := ZMod m × ZMod 3
  have h10m : (1 : ZMod m) ≠ 0 := zmod_one_ne_zero (by omega)
  have h20m : (2 : ZMod m) ≠ 0 := zmod_two_ne_zero hm
  have hcardA : 3 ≤ Fintype.card A := by
    dsimp [A]; rw [Fintype.card_prod, ZMod.card, ZMod.card]; omega
  let a1 : A := (1, 0)
  let b1 : A := (0, 1)
  let a2 : A := (1, 1)
  let b2 : A := (1, -1)
  let G1 : SimpleGraph A := SimpleGraph.addCayley ({a1, -a1, b1, -b1} : Set A)
  let G2 : SimpleGraph A := SimpleGraph.addCayley ({a2, -a2, b2, -b2} : Set A)
  have ha1_0 : a1 ≠ 0 := fun h => h10m (congrArg Prod.fst h)
  have hb1_0 : b1 ≠ 0 := fun h => by
    have h2 : (1 : ZMod 3) = 0 := congrArg Prod.snd h; revert h2; decide
  have ha2_0 : a2 ≠ 0 := fun h => h10m (congrArg Prod.fst h)
  have hb2_0 : b2 ≠ 0 := fun h => h10m (congrArg Prod.fst h)
  have hG1 : HamDecomp.HasHamiltonDecomp G1 2 := by
    apply (HamDecomp.perm_iff G1 2 hcardA).mpr
    refine HamTorus.solveFour ?_ ?_ ?_ ?_ ?_
    · rintro ⟨x, z⟩
      refine ⟨(x.val : ℤ), (z.val : ℤ), ?_⟩
      ext
      · change x = (x.val : ℤ) • (1 : ZMod m) + (z.val : ℤ) • (0 : ZMod m)
        rw [smul_zero, add_zero, zmod_zsmul_one]
      · change z = (x.val : ℤ) • (0 : ZMod 3) + (z.val : ℤ) • (1 : ZMod 3)
        rw [smul_zero, zero_add, zmod_zsmul_one]
    · refine addOrderOf_ge_three ha1_0 (fun h => h20m ?_)
      have hf : (1 : ZMod m) + 1 = 0 := congrArg Prod.fst h
      simpa [one_add_one_eq_two] using hf
    · refine addOrderOf_ge_three hb1_0 (fun h => ?_)
      have hs : (1 : ZMod 3) + 1 = 0 := congrArg Prod.snd h
      revert hs; decide
    · intro h
      have hs : (0 : ZMod 3) = 1 := congrArg Prod.snd h
      revert hs; decide
    · intro h
      have hs : (0 : ZMod 3) = -1 := congrArg Prod.snd h
      revert hs; decide
  have hG2 : HamDecomp.HasHamiltonDecomp G2 2 := by
    apply (HamDecomp.perm_iff G2 2 hcardA).mpr
    refine HamTorus.solveFour ?_ ?_ ?_ ?_ ?_
    · rintro ⟨x, z⟩
      let u : ℤ := (x.val : ℤ)
      let v : ℤ := ((z - (x.val : ZMod 3)).val : ℤ)
      refine ⟨u - v, v, ?_⟩
      have hba : b2 - a2 = ((0 : ZMod m), (1 : ZMod 3)) := by
        ext
        · change (1 : ZMod m) - 1 = 0; ring
        · change (-1 : ZMod 3) - 1 = 1; decide
      have hlin : (u - v) • a2 + v • b2 = u • a2 + v • (b2 - a2) := by
        rw [sub_zsmul, zsmul_sub]; abel
      rw [hlin, hba]
      ext
      · change x = u • (1 : ZMod m) + v • (0 : ZMod m)
        rw [smul_zero, add_zero]; exact (zmod_zsmul_one x).symm
      · change z = u • (1 : ZMod 3) + v • (1 : ZMod 3)
        have hu : u • (1 : ZMod 3) = (x.val : ZMod 3) := by
          dsimp [u]; rw [natCast_zsmul, nsmul_eq_mul, mul_one]
        have hv : v • (1 : ZMod 3) = z - (x.val : ZMod 3) := zmod_zsmul_one _
        rw [hu, hv]; ring
    · refine addOrderOf_ge_three ha2_0 (fun h => h20m ?_)
      have hf : (1 : ZMod m) + 1 = 0 := congrArg Prod.fst h
      simpa [one_add_one_eq_two] using hf
    · refine addOrderOf_ge_three hb2_0 (fun h => h20m ?_)
      have hf : (1 : ZMod m) + 1 = 0 := congrArg Prod.fst h
      simpa [one_add_one_eq_two] using hf
    · intro h
      have hs : (1 : ZMod 3) = -1 := congrArg Prod.snd h
      revert hs; decide
    · intro h
      have hf : (1 : ZMod m) = -1 := congrArg Prod.fst h
      exact h20m (by linear_combination hf)
  have hz3 : ∀ w : ZMod 3, w = 0 ∨ w = 1 ∨ w = -1 := by decide
  have hneg_pair : ∀ (u : ZMod m) (v : ZMod 3), (-((u, v) : A)) = (-u, -v) :=
    fun _ _ => rfl
  have hdis : ∀ p q : A, G1.Adj p q → ¬ G2.Adj p q := by
    intro p q h1 h2
    rw [addCayley_four_adj ha1_0 hb1_0] at h1
    rw [addCayley_four_adj ha2_0 hb2_0] at h2
    rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2
    all_goals
      have heq := h1.symm.trans h2
      dsimp [a1, b1, a2, b2] at heq
      try simp only [hneg_pair] at heq
      have hf : _ = (_ : ZMod m) := congrArg Prod.fst heq
      have hs : _ = (_ : ZMod 3) := congrArg Prod.snd heq
      dsimp at hf hs
      try simp only [neg_zero] at hf hs
      first
      | exact (by revert hs; decide)
      | exact h10m hf.symm
      | exact h10m (neg_eq_zero.mp hf.symm)
  have heqG : lexProd (cycZMod m) (cycZMod 3) = G1 ⊔ G2 := by
    ext p q
    rcases p with ⟨x1, z1⟩
    rcases q with ⟨x2, z2⟩
    rw [sup_adj, lexProd_adj, cycZMod_adj hm, cycZMod_adj (by decide : 3 ≤ 3),
      addCayley_four_adj ha1_0 hb1_0, addCayley_four_adj ha2_0 hb2_0]
    have hdiff : ∀ (u : ZMod m) (v : ZMod 3),
        (((x2, z2) : A) - (x1, z1) = (u, v)) ↔ (x2 - x1 = u ∧ z2 - z1 = v) := by
      intro u v
      exact ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩,
        fun ⟨h1, h2⟩ => Prod.ext h1 h2⟩
    dsimp [a1, b1, a2, b2]
    simp only [hneg_pair, hdiff]
    constructor
    · rintro ((hx | hx) | ⟨hx, hz | hz⟩)
      · rcases hz3 (z2 - z1) with hz | hz | hz
        · left; left; exact ⟨by linear_combination hx, hz⟩
        · right; left; exact ⟨by linear_combination hx, hz⟩
        · right; right; right; left; exact ⟨by linear_combination hx, hz⟩
      · rcases hz3 (z2 - z1) with hz | hz | hz
        · left; right; left; exact ⟨by linear_combination -hx, hz⟩
        · right; right; right; right; exact ⟨by linear_combination -hx, hz⟩
        · right; right; left; exact ⟨by linear_combination -hx, hz⟩
      · left; right; right; left; exact ⟨by linear_combination -hx, by linear_combination hz⟩
      · left; right; right; right; exact ⟨by linear_combination -hx, by linear_combination -hz⟩
    · rintro ((⟨hf, _⟩ | ⟨hf, _⟩ | ⟨hf, hs⟩ | ⟨hf, hs⟩) |
        (⟨hf, _⟩ | ⟨hf, _⟩ | ⟨hf, _⟩ | ⟨hf, _⟩))
      · left; left; linear_combination hf
      · left; right; linear_combination -hf
      · right; exact ⟨by linear_combination -hf, Or.inl (by linear_combination hs)⟩
      · right; exact ⟨by linear_combination -hf, Or.inr (by linear_combination -hs)⟩
      · left; left; linear_combination hf
      · left; right; linear_combination -hf
      · left; left; linear_combination hf
      · left; right; linear_combination -hf
  rw [heqG]
  exact hd_combine hdis hG1 hG2

/-! #### Step 1 of Case B2: Greedy Linear Forest Ordering -/

def leftEnd (B : Finset ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => if i ∈ B then leftEnd B i else i + 1

lemma leftEnd_le (B : Finset ℕ) : ∀ i : ℕ, leftEnd B i ≤ i
  | 0 => le_rfl
  | i + 1 => by
    dsimp [leftEnd]
    split_ifs
    · exact le_trans (leftEnd_le B i) (Nat.le_succ i)
    · exact le_rfl

lemma leftEnd_prev_not_mem (B : Finset ℕ) :
    ∀ i : ℕ, ¬ (0 < leftEnd B i ∧ leftEnd B i - 1 ∈ B)
  | 0 => by simp [leftEnd]
  | i + 1 => by
    dsimp [leftEnd]
    split_ifs with h
    · exact leftEnd_prev_not_mem B i
    · rintro ⟨_, hm⟩; exact h hm

lemma leftEnd_mem_range (B : Finset ℕ) :
    ∀ (i t : ℕ), leftEnd B i ≤ t → t < i → t ∈ B
  | 0, _, _, ht => by omega
  | i + 1, t, hle, hlt => by
    dsimp [leftEnd] at hle
    split_ifs at hle with h
    · by_cases hti : t = i
      · subst hti; exact h
      · exact leftEnd_mem_range B i t hle (by omega)
    · omega

lemma leftEnd_eq_self_of_prev (B : Finset ℕ) (i : ℕ)
    (h : ¬ (0 < i ∧ i - 1 ∈ B)) : leftEnd B i = i := by
  cases i with
  | zero => rfl
  | succ j =>
    dsimp [leftEnd]
    have hj : j ∉ B := fun hmem => h ⟨by omega, hmem⟩
    simp only [hj, ↓reduceIte]

def stepsRight (B : Finset ℕ) : ℕ → ℕ → ℕ
  | 0, i => i
  | fuel + 1, i => if i ∈ B then stepsRight B fuel (i + 1) else i

lemma stepsRight_irrel {n : ℕ} {B : Finset ℕ} (hB : ∀ x ∈ B, x + 1 < n) :
    ∀ (f1 f2 i : ℕ), i < n → n - i ≤ f1 → n - i ≤ f2 →
      stepsRight B f1 i = stepsRight B f2 i
  | 0, _, i, hi, hf1, _ => by omega
  | _, 0, i, hi, _, hf2 => by omega
  | f1 + 1, f2 + 1, i, hi, hf1, hf2 => by
    dsimp [stepsRight]
    split_ifs with h
    · have hi1 : i + 1 < n := hB i h
      exact stepsRight_irrel hB f1 f2 (i + 1) hi1 (by omega) (by omega)
    · rfl

def rightEnd (n : ℕ) (B : Finset ℕ) (i : ℕ) : ℕ :=
  stepsRight B (n - i) i

lemma rightEnd_of_not_mem {n : ℕ} {B : Finset ℕ} {i : ℕ} (hi : i < n) (h : i ∉ B) :
    rightEnd n B i = i := by
  unfold rightEnd
  obtain ⟨f, hf⟩ : ∃ f, n - i = f + 1 := ⟨n - i - 1, by omega⟩
  rw [hf]
  dsimp [stepsRight]
  simp only [h, ↓reduceIte]

lemma rightEnd_of_mem {n : ℕ} {B : Finset ℕ} (hB : ∀ x ∈ B, x + 1 < n)
    {i : ℕ} (h : i ∈ B) :
    rightEnd n B i = rightEnd n B (i + 1) := by
  have hi1 : i + 1 < n := hB i h
  unfold rightEnd
  obtain ⟨f, hf⟩ : ∃ f, n - i = f + 1 := ⟨n - i - 1, by omega⟩
  rw [hf]
  dsimp [stepsRight]
  simp only [h, ↓reduceIte]
  exact stepsRight_irrel hB f (n - (i + 1)) (i + 1) hi1 (by omega) le_rfl

lemma rightEnd_props {n : ℕ} {B : Finset ℕ} (hB : ∀ x ∈ B, x + 1 < n) :
    ∀ i : ℕ, i < n →
      i ≤ rightEnd n B i ∧
      rightEnd n B i < n ∧
      rightEnd n B i ∉ B ∧
      (∀ t, i ≤ t → t < rightEnd n B i → t ∈ B) ∧
      leftEnd B (rightEnd n B i) = leftEnd B i := by
  intro i hi
  suffices ∀ d i, i < n → n - i ≤ d →
      i ≤ rightEnd n B i ∧ rightEnd n B i < n ∧ rightEnd n B i ∉ B ∧
      (∀ t, i ≤ t → t < rightEnd n B i → t ∈ B) ∧
      leftEnd B (rightEnd n B i) = leftEnd B i from this (n - i) i hi le_rfl
  intro d
  induction d with
  | zero => intros i hi hd; omega
  | succ d ih =>
    intro i hi hd
    by_cases hmem : i ∈ B
    · have hi1 : i + 1 < n := hB i hmem
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih (i + 1) hi1 (by omega)
      rw [rightEnd_of_mem hB hmem]
      refine ⟨by omega, h2, h3, ?_, ?_⟩
      · intro t hti htr
        by_cases hteq : t = i
        · subst hteq; exact hmem
        · exact h4 t (by omega) htr
      · rw [h5]; dsimp [leftEnd]; simp only [hmem, ↓reduceIte]
    · rw [rightEnd_of_not_mem hi hmem]
      exact ⟨le_rfl, hi, hmem, fun _ h1 h2 => by omega, rfl⟩

lemma rightEnd_lt_leftEnd_of_lt {n : ℕ} {B : Finset ℕ} (hB : ∀ x ∈ B, x + 1 < n)
    {i j : ℕ} (hi : i < n) (_hj : j < n) (hlt : leftEnd B i < leftEnd B j) :
    rightEnd n B i < leftEnd B j := by
  by_contra hge
  have hge' : leftEnd B j ≤ rightEnd n B i := Nat.le_of_not_lt hge
  have hp := rightEnd_props hB i hi
  have hle_i : leftEnd B i ≤ i := leftEnd_le B i
  have hmem : leftEnd B j - 1 ∈ B := by
    by_cases hlt_i : leftEnd B j - 1 < i
    · exact leftEnd_mem_range B i (leftEnd B j - 1) (by omega) hlt_i
    · exact hp.2.2.2.1 (leftEnd B j - 1) (by omega) (by omega)
  exact leftEnd_prev_not_mem B j ⟨by omega, hmem⟩

lemma rightEnd_eq_of_leftEnd_eq {n : ℕ} {B : Finset ℕ} (hB : ∀ x ∈ B, x + 1 < n)
    {i j : ℕ} (hi : i < n) (hj : j < n) (heq : leftEnd B i = leftEnd B j) :
    rightEnd n B i = rightEnd n B j := by
  obtain ⟨hi1, _, hi3, hi4, _⟩ := rightEnd_props hB i hi
  obtain ⟨hj1, _, hj3, hj4, _⟩ := rightEnd_props hB j hj
  have hle_i : leftEnd B i ≤ i := leftEnd_le B i
  have hle_j : leftEnd B j ≤ j := leftEnd_le B j
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmem : rightEnd n B i ∈ B := by
      by_cases h1 : rightEnd n B i < j
      · exact leftEnd_mem_range B j (rightEnd n B i) (by omega) h1
      · exact hj4 (rightEnd n B i) (by omega) hlt
    exact hi3 hmem
  · have hmem : rightEnd n B j ∈ B := by
      by_cases h1 : rightEnd n B j < i
      · exact leftEnd_mem_range B i (rightEnd n B j) (by omega) h1
      · exact hi4 (rightEnd n B j) (by omega) hgt
    exact hj3 hmem

def revInterval (n a b : ℕ) (hb : b < n) : Fin n ≃ Fin n where
  toFun x := if h : a ≤ x.val ∧ x.val ≤ b then ⟨a + b - x.val, by omega⟩ else x
  invFun x := if h : a ≤ x.val ∧ x.val ≤ b then ⟨a + b - x.val, by omega⟩ else x
  left_inv x := by
    dsimp
    split_ifs with h1 h2
    · ext; dsimp; omega
    · exfalso; dsimp at h2; omega
    · rfl
  right_inv x := by
    dsimp
    split_ifs with h1 h2
    · ext; dsimp; omega
    · exfalso; dsimp at h2; omega
    · rfl

@[simp]
lemma revInterval_val (n a b : ℕ) (hb : b < n) (x : Fin n) :
    (revInterval n a b hb x).val = if a ≤ x.val ∧ x.val ≤ b then a + b - x.val else x.val := by
  dsimp [revInterval]; split_ifs <;> rfl

def revEdgePos (a b p : ℕ) : ℕ :=
  if a ≤ p ∧ p < b then a + b - 1 - p else p

lemma revEdgePos_invol (a b p : ℕ) : revEdgePos a b (revEdgePos a b p) = p := by
  dsimp [revEdgePos]
  split_ifs <;> omega

def swapBlocksFun (p q r i : ℕ) : ℕ :=
  if i < p then i
  else if i < q then i + (r + 1 - q)
  else if i ≤ r then i - (q - p)
  else i

lemma swapBlocksFun_lt {n p q r : ℕ} (_hpq : p ≤ q) (hqr : q ≤ r + 1) (hr : r < n)
    {i : ℕ} (hi : i < n) : swapBlocksFun p q r i < n := by
  dsimp [swapBlocksFun]
  split_ifs <;> omega

lemma swapBlocksFun_inv {p q r : ℕ} (hpq : p ≤ q) (hqr : q ≤ r + 1) (i : ℕ) :
    swapBlocksFun p (p + (r + 1 - q)) r (swapBlocksFun p q r i) = i := by
  dsimp [swapBlocksFun]
  split_ifs <;> omega

def swapBlocks (n p q r : ℕ) (hpq : p ≤ q) (hqr : q ≤ r) (hr : r < n) : Fin n ≃ Fin n where
  toFun x := ⟨swapBlocksFun p q r x.val, swapBlocksFun_lt hpq (by omega) hr x.isLt⟩
  invFun x := ⟨swapBlocksFun p (p + (r + 1 - q)) r x.val,
    swapBlocksFun_lt (by omega) (by omega) hr x.isLt⟩
  left_inv x := by ext; exact swapBlocksFun_inv hpq (by omega) x.val
  right_inv x := by
    ext
    dsimp
    have hq : p + (r + 1 - (p + (r + 1 - q))) = q := by omega
    have h := swapBlocksFun_inv (p := p) (q := p + (r + 1 - q)) (r := r) (by omega) (by omega) x.val
    rwa [hq] at h

def edgeOf {V : Type*} (σ : Perm V) (x y : V) : Prop :=
  y = σ x ∨ y = σ⁻¹ x

lemma edgeOf_symm {V : Type*} (σ : Perm V) {x y : V} (h : edgeOf σ x y) :
    edgeOf σ y x := by
  rcases h with rfl | rfl
  · exact Or.inr (by simp)
  · exact Or.inl (by simp)

structure ForestState {V₂ : Type} (n s : ℕ) (π : Fin s → Perm V₂) (k : ℕ) (hk : k ≤ s) where
  φ : Fin n ≃ V₂
  pos : Fin k → Fin n
  pos_lt : ∀ j : Fin k, (pos j).val + 1 < n
  pos_inj : Function.Injective pos
  pos_edge : ∀ j : Fin k,
    edgeOf (π ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩)
      (φ (pos j)) (φ ⟨(pos j).val + 1, pos_lt j⟩)

def stateSet {V₂ : Type} {n s : ℕ} {π : Fin s → Perm V₂} {k : ℕ} {hk : k ≤ s}
    (st : ForestState n s π k hk) : Finset ℕ :=
  Finset.image (fun j : Fin k => (st.pos j).val) Finset.univ

lemma stateSet_lt {V₂ : Type} {n s : ℕ} {π : Fin s → Perm V₂} {k : ℕ} {hk : k ≤ s}
    (st : ForestState n s π k hk) : ∀ x ∈ stateSet st, x + 1 < n := by
  intro x hx
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
  exact st.pos_lt j

lemma stateSet_card {V₂ : Type} {n s : ℕ} {π : Fin s → Perm V₂} {k : ℕ} {hk : k ≤ s}
    (st : ForestState n s π k hk) : (stateSet st).card = k := by
  unfold stateSet
  rw [Finset.card_image_of_injective]
  · simp
  · intro j1 j2 h
    exact st.pos_inj (Fin.ext h)

def stepRevInterval {V₂ : Type} {n s : ℕ} {π : Fin s → Perm V₂} {k : ℕ} {hk : k ≤ s}
    (st : ForestState n s π k hk) (a b : ℕ) (hab : a ≤ b) (hb : b < n)
    (ha_prev : ¬ (0 < a ∧ a - 1 ∈ stateSet st))
    (hb_not : b ∉ stateSet st) :
    ForestState n s π k hk := by
  let ρ := revInterval n a b hb
  have hpos_lt : ∀ j : Fin k, revEdgePos a b (st.pos j).val + 1 < n := by
    intro j
    have hlt := st.pos_lt j
    dsimp [revEdgePos]
    split_ifs <;> omega
  refine
    { φ := ρ.trans st.φ
      pos := fun j => ⟨revEdgePos a b (st.pos j).val, by have := hpos_lt j; omega⟩
      pos_lt := hpos_lt
      pos_inj := ?_
      pos_edge := ?_ }
  · intro j1 j2 h
    have hv : revEdgePos a b (st.pos j1).val = revEdgePos a b (st.pos j2).val :=
      congrArg Fin.val h
    have hv' := congrArg (revEdgePos a b) hv
    rw [revEdgePos_invol, revEdgePos_invol] at hv'
    exact st.pos_inj (Fin.ext hv')
  · intro j
    have hj_mem : (st.pos j).val ∈ stateSet st :=
      Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
    have hj_ne_b : (st.pos j).val ≠ b := fun heq => hb_not (heq ▸ hj_mem)
    have hj_ne_a1 : ¬ (0 < a ∧ (st.pos j).val = a - 1) := by
      rintro ⟨ha0, heq⟩
      exact ha_prev ⟨ha0, heq ▸ hj_mem⟩
    have hedge := st.pos_edge j
    by_cases hin : a ≤ (st.pos j).val ∧ (st.pos j).val < b
    · have h1 : ρ ⟨revEdgePos a b (st.pos j).val, by have := hpos_lt j; omega⟩ =
          ⟨(st.pos j).val + 1, st.pos_lt j⟩ := by
        apply Fin.ext
        simp only [ρ, revInterval_val]
        dsimp [revEdgePos]
        split_ifs <;> omega
      have h2 : ρ ⟨revEdgePos a b (st.pos j).val + 1, hpos_lt j⟩ = st.pos j := by
        apply Fin.ext
        simp only [ρ, revInterval_val]
        dsimp [revEdgePos]
        split_ifs <;> omega
      change edgeOf _ (st.φ (ρ _)) (st.φ (ρ _))
      rw [h1, h2]
      exact edgeOf_symm _ hedge
    · have h1 : ρ ⟨revEdgePos a b (st.pos j).val, by have := hpos_lt j; omega⟩ = st.pos j := by
        apply Fin.ext
        simp only [ρ, revInterval_val]
        dsimp [revEdgePos]
        split_ifs <;> omega
      have h2 : ρ ⟨revEdgePos a b (st.pos j).val + 1, hpos_lt j⟩ =
          ⟨(st.pos j).val + 1, st.pos_lt j⟩ := by
        apply Fin.ext
        simp only [ρ, revInterval_val]
        dsimp [revEdgePos]
        split_ifs <;> omega
      change edgeOf _ (st.φ (ρ _)) (st.φ (ρ _))
      rw [h1, h2]
      exact hedge

lemma stepRevInterval_stateSet {V₂ : Type} {n s : ℕ} {π : Fin s → Perm V₂} {k : ℕ} {hk : k ≤ s}
    (st : ForestState n s π k hk) (a b : ℕ) (hab : a ≤ b) (hb : b < n)
    (ha_prev : ¬ (0 < a ∧ a - 1 ∈ stateSet st))
    (hb_not : b ∉ stateSet st)
    (h_all : ∀ t, a ≤ t → t < b → t ∈ stateSet st) :
    stateSet (stepRevInterval st a b hab hb ha_prev hb_not) = stateSet st := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    dsimp [stepRevInterval, revEdgePos]
    split_ifs with hin
    · exact h_all _ (by omega) (by omega)
    · exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
  · rw [stateSet_card, stateSet_card]

set_option maxHeartbeats 800000 in
lemma forestState_step {V₂ : Type} [Fintype V₂] [DecidableEq V₂]
    {n s : ℕ} (hn_eq : Fintype.card V₂ = n) (hn4 : 4 ≤ n) (h2s : 2 * s + 1 ≤ n)
    {π : Fin s → Perm V₂} (hcyc : ∀ r, (π r).IsCycleOn Set.univ)
    {k : ℕ} (hk : k < s) (st : ForestState n s π k (Nat.le_of_lt hk)) :
    Nonempty (ForestState n s π (k + 1) hk) := by
  let B := stateSet st
  have hB : ∀ x ∈ B, x + 1 < n := stateSet_lt st
  have hBcard : B.card = k := stateSet_card st
  let r_cur : Fin s := ⟨k, hk⟩
  let σ : Perm (Fin n) := st.φ.symm.permCongr (π r_cur)
  have hσ_apply : ∀ u : Fin n, st.φ (σ u) = π r_cur (st.φ u) := by
    intro u; dsimp [σ]; simp
  have hσ_cyc : σ.IsCycleOn Set.univ := by
    have : Nonempty V₂ := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v0⟩ := ‹Nonempty V₂›
    apply HamDecomp.all_cycle σ (st.φ.symm v0)
    intro u
    obtain ⟨z, hz⟩ := (hcyc r_cur).2 (Set.mem_univ v0) (Set.mem_univ (st.φ u))
    refine ⟨z, ?_⟩
    have hσ_symm : ∀ y : V₂, σ (st.φ.symm y) = st.φ.symm (π r_cur y) := fun y => by
      dsimp [σ]; simp
    have hσ_inv_symm : ∀ y : V₂, σ⁻¹ (st.φ.symm y) = st.φ.symm ((π r_cur)⁻¹ y) := fun y => by
      apply σ.injective; simp [hσ_symm]
    have hpow : ∀ (m : ℤ) (y : V₂), (σ ^ m) (st.φ.symm y) = st.φ.symm (((π r_cur) ^ m) y) := by
      intro m
      induction m using Int.induction_on with
      | zero => intro y; simp
      | succ t ih =>
        intro y
        rw [zpow_add_one, zpow_add_one, Perm.mul_apply, Perm.mul_apply, hσ_symm, ih]
      | pred t ih =>
        intro y
        rw [zpow_sub_one, zpow_sub_one, Perm.mul_apply, Perm.mul_apply, hσ_inv_symm, ih]
    rw [hpow z v0, hz, st.φ.symm_apply_apply]
  have hσ_ne1 : ∀ u : Fin n, σ u ≠ u := by
    intro u
    have h := perm_pow_ne_self_of_lt σ hσ_cyc u (d := 1) (by omega)
      (by rw [Fintype.card_fin]; omega)
    simpa using h
  have hσ_ne2 : ∀ u : Fin n, σ (σ u) ≠ u := by
    intro u
    have h := perm_pow_ne_self_of_lt σ hσ_cyc u (d := 2) (by omega)
      (by rw [Fintype.card_fin]; omega)
    simpa [pow_two] using h
  let B_left : Finset (Fin n) := Finset.univ.filter (fun u : Fin n => u.val ∈ B)
  let B_right : Finset (Fin n) := Finset.univ.filter (fun u : Fin n => 0 < u.val ∧ u.val - 1 ∈ B)
  have hB_left_card : B_left.card ≤ k := by
    have hsub : B_left.image Fin.val ⊆ B := by
      intro x hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hu).2
    have hc1 : (B_left.image Fin.val).card = B_left.card :=
      Finset.card_image_of_injective _ Fin.val_injective
    rw [← hc1, ← hBcard]
    exact Finset.card_le_card hsub
  let IntSet : Finset (Fin n) := B_left ∩ B_right
  let NontrivLeft : Finset (Fin n) := B_left \ B_right
  have hsum_card : IntSet.card + NontrivLeft.card = B_left.card :=
    Finset.card_inter_add_card_sdiff B_left B_right
  let partnerEnd : Fin n → Fin n := fun w =>
    ⟨rightEnd n B w.val, (rightEnd_props hB w.val w.isLt).2.1⟩
  let Bad3 : Finset (Fin n) := NontrivLeft.image (fun w =>
    if σ w = partnerEnd w then w else partnerEnd w)
  let AllBad : Finset (Fin n) := (IntSet ∪ IntSet.image (⇑σ⁻¹)) ∪ Bad3
  have hBad_card : AllBad.card < n := by
    have c1 : (IntSet ∪ IntSet.image (⇑σ⁻¹)).card ≤ IntSet.card + (IntSet.image (⇑σ⁻¹)).card :=
      Finset.card_union_le _ _
    have c2 : (IntSet.image (⇑σ⁻¹)).card ≤ IntSet.card := Finset.card_image_le
    have c3 : Bad3.card ≤ NontrivLeft.card := Finset.card_image_le
    have c4 : AllBad.card ≤ (IntSet ∪ IntSet.image (⇑σ⁻¹)).card + Bad3.card :=
      Finset.card_union_le _ _
    omega
  have h_exists_good : ∃ u0 : Fin n, u0 ∉ AllBad := by
    have hlt_univ : AllBad.card < (Finset.univ : Finset (Fin n)).card := by
      simpa [Fintype.card_fin] using hBad_card
    obtain ⟨u0, _, hu0⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
    exact ⟨u0, hu0⟩
  obtain ⟨u0, hu0⟩ := h_exists_good
  have hu0_not_int : u0 ∉ IntSet := fun h => hu0 (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hσu0_not_int : σ u0 ∉ IntSet := by
    intro h
    apply hu0
    apply Finset.mem_union_left
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨σ u0, h, by simp⟩
  have hu0_not_bad3 : u0 ∉ Bad3 := fun h => hu0 (Finset.mem_union_right _ h)
  have hend_of_not_int : ∀ x : Fin n, x ∉ IntSet →
      x.val = leftEnd B x.val ∨ x.val = rightEnd n B x.val := by
    intro x hx
    simp only [IntSet, B_left, B_right, Finset.mem_inter, Finset.mem_filter,
      Finset.mem_univ, true_and, not_and] at hx
    by_cases hmem : x.val ∈ B
    · left; exact (leftEnd_eq_self_of_prev B x.val (fun ⟨h1, h2⟩ => hx hmem h1 h2)).symm
    · right; exact (rightEnd_of_not_mem x.isLt hmem).symm
  have hdiff_comp : leftEnd B u0.val ≠ leftEnd B (σ u0).val := by
    intro heq
    have hreq : rightEnd n B u0.val = rightEnd n B (σ u0).val :=
      rightEnd_eq_of_leftEnd_eq hB u0.isLt (σ u0).isLt heq
    let a := leftEnd B u0.val
    let b := rightEnd n B u0.val
    have ha_le : a ≤ u0.val := leftEnd_le B u0.val
    have hb_props := rightEnd_props hB u0.val u0.isLt
    have hu0_ab : u0.val = a ∨ u0.val = b := hend_of_not_int u0 hu0_not_int
    have hσu0_ab : (σ u0).val = a ∨ (σ u0).val = b := by
      rcases hend_of_not_int (σ u0) hσu0_not_int with h1 | h2
      · left; exact h1.trans heq.symm
      · right; exact h2.trans hreq.symm
    have hab_ne : a ≠ b := by
      intro hab
      have h1 : u0.val = a := by rcases hu0_ab with h | h <;> omega
      have h2 : (σ u0).val = a := by rcases hσu0_ab with h | h <;> omega
      exact hσ_ne1 u0 (Fin.ext (h2.trans h1.symm))
    have ha_lt_b : a < b := by omega
    let w : Fin n := ⟨a, by omega⟩
    have hw_mem_B : a ∈ B := by
      by_cases hau : a < u0.val
      · exact leftEnd_mem_range B u0.val a le_rfl hau
      · have hau_eq : u0.val = a := by omega
        exact hb_props.2.2.2.1 a (by omega) ha_lt_b
    have hw_prev : ¬ (0 < a ∧ a - 1 ∈ B) := leftEnd_prev_not_mem B u0.val
    have hw_nontriv : w ∈ NontrivLeft := by
      simp only [NontrivLeft, B_left, B_right, Finset.mem_sdiff, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨hw_mem_B, hw_prev⟩
    have hpartner_w : partnerEnd w = ⟨b, hb_props.2.1⟩ := by
      ext; dsimp [partnerEnd]
      have hlw : leftEnd B a = a := leftEnd_eq_self_of_prev B a hw_prev
      exact rightEnd_eq_of_leftEnd_eq hB (by omega) u0.isLt hlw
    apply hu0_not_bad3
    rw [Finset.mem_image]
    refine ⟨w, hw_nontriv, ?_⟩
    rcases hu0_ab with hu_a | hu_b
    · have hu_eq_w : u0 = w := Fin.ext hu_a
      have hσ_b : (σ u0).val = b := by
        rcases hσu0_ab with h | h
        · exfalso; exact hσ_ne1 u0 (Fin.ext (h.trans hu_a.symm))
        · exact h
      have hσw : σ w = partnerEnd w := by
        rw [hpartner_w, ← hu_eq_w]; exact Fin.ext hσ_b
      simp only [hσw, ↓reduceIte, hu_eq_w]
    · have hu_eq_pw : u0 = partnerEnd w := by rw [hpartner_w]; exact Fin.ext hu_b
      have hσ_a : (σ u0).val = a := by
        rcases hσu0_ab with h | h
        · exact h
        · exfalso; exact hσ_ne1 u0 (Fin.ext (h.trans hu_b.symm))
      have hσu_w : σ u0 = w := Fin.ext hσ_a
      have hσw_ne : σ w ≠ partnerEnd w := by
        intro hbad
        rw [← hu_eq_pw, ← hσu_w] at hbad
        exact hσ_ne2 u0 hbad
      simp only [hσw_ne, ↓reduceIte, hu_eq_pw]
  -- Order the two endpoints (u, v) so leftEnd B u < leftEnd B v
  have hex_uv : ∃ u v : Fin n,
      edgeOf (π r_cur) (st.φ u) (st.φ v) ∧
      u ∉ IntSet ∧ v ∉ IntSet ∧
      leftEnd B u.val < leftEnd B v.val := by
    rcases lt_or_gt_of_ne hdiff_comp with hlt | hgt
    · exact ⟨u0, σ u0, Or.inl (hσ_apply u0), hu0_not_int, hσu0_not_int, hlt⟩
    · exact ⟨σ u0, u0, edgeOf_symm _ (Or.inl (hσ_apply u0)), hσu0_not_int, hu0_not_int, hgt⟩
  obtain ⟨u, v, hedge_uv, hu_ni, hv_ni, hlt_uv⟩ := hex_uv
  let a1 := leftEnd B u.val
  let b1 := rightEnd n B u.val
  let a2 := leftEnd B v.val
  let b2 := rightEnd n B v.val
  obtain ⟨hu_le_b1, hb1_lt_n, hb1_not_B, hb1_range, _⟩ := rightEnd_props hB u.val u.isLt
  obtain ⟨hv_le_b2, hb2_lt_n, hb2_not_B, hb2_range, _⟩ := rightEnd_props hB v.val v.isLt
  change b1 < n at hb1_lt_n
  change b2 < n at hb2_lt_n
  change b1 ∉ B at hb1_not_B
  change b2 ∉ B at hb2_not_B
  have hv_lt_n : v.val < n := v.isLt
  have ha1_le_u : a1 ≤ u.val := leftEnd_le B u.val
  have ha2_le_v : a2 ≤ v.val := leftEnd_le B v.val
  have hb1_lt_a2 : b1 < a2 := rightEnd_lt_leftEnd_of_lt hB u.isLt v.isLt hlt_uv
  have hu_end : u.val = a1 ∨ u.val = b1 := hend_of_not_int u hu_ni
  have hv_end : v.val = a2 ∨ v.val = b2 := hend_of_not_int v hv_ni
  have ha1_prev : ¬ (0 < a1 ∧ a1 - 1 ∈ B) := leftEnd_prev_not_mem B u.val
  have ha2_prev : ¬ (0 < a2 ∧ a2 - 1 ∈ B) := leftEnd_prev_not_mem B v.val
  have h_all1 : ∀ t, a1 ≤ t → t < b1 → t ∈ B := by
    intro t ht1 ht2
    by_cases htu : t < u.val
    · exact leftEnd_mem_range B u.val t ht1 htu
    · exact hb1_range t (by omega) ht2
  have h_all2 : ∀ t, a2 ≤ t → t < b2 → t ∈ B := by
    intro t ht1 ht2
    by_cases htv : t < v.val
    · exact leftEnd_mem_range B v.val t ht1 htv
    · exact hb2_range t (by omega) ht2
  -- First reversal (if u.val ≠ b1) puts u at b1 while preserving stateSet = B and fixing [a2, b2]
  let st1 : ForestState n s π k (Nat.le_of_lt hk) :=
    if u.val = b1 then st
    else stepRevInterval st a1 b1 (by omega) hb1_lt_n ha1_prev hb1_not_B
  have hst1_B : stateSet st1 = B := by
    dsimp [st1]
    split_ifs with hub1
    · rfl
    · exact stepRevInterval_stateSet st a1 b1 (by omega) hb1_lt_n ha1_prev hb1_not_B h_all1
  have hst1_u : st1.φ ⟨b1, hb1_lt_n⟩ = st.φ u := by
    dsimp [st1]
    split_ifs with hub1
    · congr 1; exact Fin.ext hub1.symm
    · have hua1 : u.val = a1 := by rcases hu_end with h | h <;> [exact h; exact False.elim (hub1 h)]
      dsimp [stepRevInterval]
      congr 1; apply Fin.ext
      simp only [revInterval_val]
      split_ifs <;> omega
  have hst1_v : st1.φ v = st.φ v := by
    dsimp [st1]
    split_ifs with hub1
    · rfl
    · dsimp [stepRevInterval]
      congr 1; apply Fin.ext
      simp only [revInterval_val]
      split_ifs <;> omega
  -- Second reversal (if v.val ≠ a2) puts v at a2 while preserving stateSet = B and fixing b1
  have ha2_prev1 : ¬ (0 < a2 ∧ a2 - 1 ∈ stateSet st1) := by rwa [hst1_B]
  have hb2_not1 : b2 ∉ stateSet st1 := by rw [hst1_B]; exact hb2_not_B
  have h_all2_1 : ∀ t, a2 ≤ t → t < b2 → t ∈ stateSet st1 := by rw [hst1_B]; exact h_all2
  let st2 : ForestState n s π k (Nat.le_of_lt hk) :=
    if v.val = a2 then st1
    else stepRevInterval st1 a2 b2 (by omega) hb2_lt_n ha2_prev1 hb2_not1
  have hst2_B : stateSet st2 = B := by
    dsimp [st2]
    split_ifs with hva2
    · exact hst1_B
    · exact (stepRevInterval_stateSet st1 a2 b2 (by omega) hb2_lt_n
        ha2_prev1 hb2_not1 h_all2_1).trans hst1_B
  have hst2_u : st2.φ ⟨b1, hb1_lt_n⟩ = st.φ u := by
    dsimp [st2]
    split_ifs with hva2
    · exact hst1_u
    · have hfix : (stepRevInterval st1 a2 b2 (by omega) hb2_lt_n
          ha2_prev1 hb2_not1).φ ⟨b1, hb1_lt_n⟩ = st1.φ ⟨b1, hb1_lt_n⟩ := by
        dsimp [stepRevInterval]
        congr 1; apply Fin.ext
        simp only [revInterval_val]
        split_ifs <;> omega
      exact hfix.trans hst1_u
  have hst2_v : st2.φ ⟨a2, by omega⟩ = st.φ v := by
    dsimp [st2]
    split_ifs with hva2
    · have hveq : (⟨a2, by omega⟩ : Fin n) = v := Fin.ext hva2.symm
      rw [hveq, hst1_v]
    · have hvb2 : v.val = b2 := by rcases hv_end with h | h <;> [exact False.elim (hva2 h); exact h]
      have hrev : (stepRevInterval st1 a2 b2 (by omega) hb2_lt_n
          ha2_prev1 hb2_not1).φ ⟨a2, by omega⟩ = st1.φ v := by
        dsimp [stepRevInterval]
        congr 1; apply Fin.ext
        simp only [revInterval_val]
        split_ifs <;> omega
      exact hrev.trans hst1_v
  -- Third, swap blocks [b1 + 1, a2) and [a2, b2] so a2 moves to b1 + 1 and b1 stays at b1
  let τ : Fin n ≃ Fin n := swapBlocks n (b1 + 1) a2 b2 (by omega) (by omega) hb2_lt_n
  have hτ_b1 : τ ⟨b1, hb1_lt_n⟩ = ⟨b1, hb1_lt_n⟩ := by
    apply Fin.ext; change swapBlocksFun (b1 + 1) a2 b2 b1 = b1
    dsimp [swapBlocksFun]; split_ifs <;> omega
  have hτ_a2 : τ ⟨a2, by omega⟩ = ⟨b1 + 1, by omega⟩ := by
    apply Fin.ext; change swapBlocksFun (b1 + 1) a2 b2 a2 = b1 + 1
    dsimp [swapBlocksFun]; split_ifs <;> omega
  have hτ_step : ∀ j : Fin k,
      (τ ⟨(st2.pos j).val + 1, st2.pos_lt j⟩).val = (τ (st2.pos j)).val + 1 := by
    intro j
    have hmem : (st2.pos j).val ∈ B := by
      rw [← hst2_B]; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
    have hne_b1 : (st2.pos j).val ≠ b1 := fun h => hb1_not_B (by rw [← h]; exact hmem)
    have hne_b2 : (st2.pos j).val ≠ b2 := fun h => hb2_not_B (by rw [← h]; exact hmem)
    have hne_a2 : (st2.pos j).val + 1 ≠ a2 := by
      intro h
      exact ha2_prev ⟨by omega, by
        have : a2 - 1 = (st2.pos j).val := by omega
        rw [this]; exact hmem⟩
    change swapBlocksFun (b1 + 1) a2 b2 ((st2.pos j).val + 1) =
      swapBlocksFun (b1 + 1) a2 b2 (st2.pos j).val + 1
    dsimp [swapBlocksFun]
    split_ifs <;> omega
  let pos_new : Fin (k + 1) → Fin n :=
    Fin.snoc (fun j : Fin k => τ (st2.pos j)) ⟨b1, hb1_lt_n⟩
  have hpos_new_lt : ∀ j : Fin (k + 1), (pos_new j).val + 1 < n := by
    intro j
    rcases Fin.eq_castSucc_or_eq_last j with ⟨j0, rfl⟩ | rfl
    · dsimp [pos_new]
      rw [Fin.snoc_castSucc, ← hτ_step j0]
      exact (τ ⟨(st2.pos j0).val + 1, st2.pos_lt j0⟩).isLt
    · dsimp [pos_new]
      rw [Fin.snoc_last]
      dsimp
      omega
  refine ⟨{
    φ := τ.symm.trans st2.φ
    pos := pos_new
    pos_lt := hpos_new_lt
    pos_inj := ?_
    pos_edge := ?_ }⟩
  · intro j1 j2 h
    rcases Fin.eq_castSucc_or_eq_last j1 with ⟨i1, rfl⟩ | rfl <;>
      rcases Fin.eq_castSucc_or_eq_last j2 with ⟨i2, rfl⟩ | rfl
    · simp only [pos_new, Fin.snoc_castSucc] at h
      exact congrArg Fin.castSucc (st2.pos_inj (τ.injective h))
    · exfalso
      simp only [pos_new, Fin.snoc_castSucc, Fin.snoc_last] at h
      rw [← hτ_b1] at h
      have heq : (st2.pos i1).val = b1 := congrArg Fin.val (τ.injective h)
      have hmem : (st2.pos i1).val ∈ B := by
        rw [← hst2_B]; exact Finset.mem_image.mpr ⟨i1, Finset.mem_univ i1, rfl⟩
      exact hb1_not_B (by rw [← heq]; exact hmem)
    · exfalso
      simp only [pos_new, Fin.snoc_castSucc, Fin.snoc_last] at h
      rw [← hτ_b1] at h
      have heq : (st2.pos i2).val = b1 := congrArg Fin.val (τ.injective h.symm)
      have hmem : (st2.pos i2).val ∈ B := by
        rw [← hst2_B]; exact Finset.mem_image.mpr ⟨i2, Finset.mem_univ i2, rfl⟩
      exact hb1_not_B (by rw [← heq]; exact hmem)
    · rfl
  · intro j
    rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
    · have h1 : τ.symm (pos_new i.castSucc) = st2.pos i := by
        simp [pos_new, Fin.snoc_castSucc]
      have h2 : τ.symm ⟨(pos_new i.castSucc).val + 1, hpos_new_lt i.castSucc⟩ =
          ⟨(st2.pos i).val + 1, st2.pos_lt i⟩ := by
        apply τ.injective
        rw [τ.apply_symm_apply]
        ext
        dsimp [pos_new]
        rw [Fin.snoc_castSucc]
        exact (hτ_step i).symm
      change edgeOf _ (st2.φ (τ.symm _)) (st2.φ (τ.symm _))
      rw [h1, h2]
      exact st2.pos_edge i
    · have h1 : τ.symm (pos_new (Fin.last k)) = ⟨b1, hb1_lt_n⟩ := by
        dsimp [pos_new]; rw [Fin.snoc_last]
        exact τ.injective (by rw [τ.apply_symm_apply, hτ_b1])
      have h2 : τ.symm ⟨(pos_new (Fin.last k)).val + 1, hpos_new_lt (Fin.last k)⟩ =
          ⟨a2, by omega⟩ := by
        apply τ.injective
        rw [τ.apply_symm_apply, hτ_a2]
        ext; dsimp [pos_new]; rw [Fin.snoc_last]
      change edgeOf (π r_cur) (st2.φ (τ.symm _)) (st2.φ (τ.symm _))
      rw [h1, h2, hst2_u, hst2_v]
      exact hedge_uv

lemma linear_forest_ordering {V₂ : Type} [Fintype V₂] [DecidableEq V₂]
    {s : ℕ} (hn4 : 4 ≤ Fintype.card V₂) (h2s : 2 * s + 1 ≤ Fintype.card V₂)
    {π : Fin s → Perm V₂} (hcyc : ∀ r, (π r).IsCycleOn Set.univ) :
    ∃ (φ : ZMod (Fintype.card V₂) ≃ V₂) (y : Fin s → ZMod (Fintype.card V₂)),
      Function.Injective y ∧
      ∀ r : Fin s, edgeOf (π r) (φ (y r)) (φ (y r + 1)) := by
  let n := Fintype.card V₂
  have : NeZero n := ⟨by omega⟩
  have hbuild : ∀ (k : ℕ) (hk : k ≤ s), Nonempty (ForestState n s π k hk) := by
    intro k
    induction k with
    | zero =>
      intro hk
      exact ⟨{
        φ := (Fintype.equivFin V₂).symm
        pos := Fin.elim0
        pos_lt := fun j => Fin.elim0 j
        pos_inj := fun j => Fin.elim0 j
        pos_edge := fun j => Fin.elim0 j }⟩
    | succ k ih =>
      intro hk
      obtain ⟨st⟩ := ih (Nat.le_of_lt hk)
      exact forestState_step rfl hn4 h2s hcyc hk st
  obtain ⟨st⟩ := hbuild s le_rfl
  let z2f : ZMod n ≃ Fin n :=
    { toFun := fun z => ⟨z.val, z.val_lt⟩
      invFun := fun i => (i.val : ZMod n)
      left_inv := fun z => ZMod.natCast_zmod_val z
      right_inv := fun i => by ext; dsimp; rw [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt] }
  let φ : ZMod n ≃ V₂ := z2f.trans st.φ
  let y : Fin s → ZMod n := fun r => ((st.pos r).val : ZMod n)
  have hy_inj : Function.Injective y := by
    intro r1 r2 h
    have hv := congrArg ZMod.val h
    dsimp [y] at hv
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (st.pos r1).isLt, Nat.mod_eq_of_lt (st.pos r2).isLt] at hv
    exact st.pos_inj (Fin.ext hv)
  refine ⟨φ, y, hy_inj, ?_⟩
  intro r
  have h1 : z2f (y r) = st.pos r := by
    ext; dsimp [z2f, y]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (st.pos r).isLt]
  have h2 : z2f (y r + 1) = ⟨(st.pos r).val + 1, st.pos_lt r⟩ := by
    ext; dsimp [z2f, y]
    have hcast : (((st.pos r).val : ZMod n) + 1) = (((st.pos r).val + 1 : ℕ) : ZMod n) := by
      push_cast; rfl
    rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (st.pos_lt r)]
  change edgeOf (π r) (st.φ (z2f (y r))) (st.φ (z2f (y r + 1)))
  rw [h1, h2]
  exact st.pos_edge r

/-! #### Step 2 of Case B2: Caterpillar Cycles -/

def catGraph (m n : ℕ) (G2 : SimpleGraph (ZMod n)) (Y : Finset (ZMod n)) :
    SimpleGraph (ZMod m × ZMod n) where
  Adj p q :=
    (p.1 = q.1 ∧ G2.Adj p.2 q.2 ∧
      ¬ (∃ z ∈ Y, (p.2 = z ∧ q.2 = z + 1) ∨ (q.2 = z ∧ p.2 = z + 1))) ∨
    (p.1 ≠ q.1 ∧ ∃ z ∈ Y,
      (q.1 = p.1 + 1 ∧ p.2 = z ∧ q.2 = z + 1) ∨
      (p.1 = q.1 + 1 ∧ q.2 = z ∧ p.2 = z + 1))
  symm := ⟨by
    rintro ⟨x1, z1⟩ ⟨x2, z2⟩ (⟨hx, hadj, hno⟩ | ⟨hne, z, hzY, hdir⟩)
    · left
      refine ⟨hx.symm, G2.adj_symm hadj, ?_⟩
      rintro ⟨z, hz, h⟩
      exact hno ⟨z, hz, h.symm⟩
    · right
      exact ⟨hne.symm, z, hzY, hdir.symm⟩⟩
  loopless := ⟨by
    rintro ⟨x, z⟩ (⟨_, hadj, _⟩ | ⟨hne, _⟩)
    · exact G2.irrefl hadj
    · exact hne rfl⟩

set_option maxHeartbeats 800000 in
lemma caterpillar_decomp {m n s : ℕ} (hm : 3 ≤ m) (hn : 4 ≤ n) (_hs : 1 ≤ s)
    (G2 : SimpleGraph (ZMod n))
    (π : Fin s → Perm (ZMod n))
    (hcyc : ∀ r, (π r).IsCycleOn Set.univ)
    (hadj : ∀ r z, G2.Adj z (π r z))
    (hdis : ∀ r1 r2, r1 ≠ r2 → ∀ z, π r2 z ≠ π r1 z ∧ π r2 z ≠ (π r1)⁻¹ z)
    (hcov : ∀ e ∈ G2.edgeSet, ∃ r z, e = s(z, π r z))
    (y : Fin s → ZMod n) (hy_inj : Function.Injective y)
    (hy_edge : ∀ r : Fin s, edgeOf (π r) (y r) (y r + 1)) :
    HamDecomp.HasHamiltonDecomp
      (catGraph m n G2 (Finset.image y Finset.univ)) s := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  have h10m : (1 : ZMod m) ≠ 0 := zmod_one_ne_zero (by omega)
  have h20m : (2 : ZMod m) ≠ 0 := zmod_two_ne_zero hm
  have h10n : (1 : ZMod n) ≠ 0 := zmod_one_ne_zero (by omega)
  have h20n : (2 : ZMod n) ≠ 0 := zmod_two_ne_zero (by omega)
  let Y : Finset (ZMod n) := Finset.image y Finset.univ
  -- Orient each cycle δ r so δ r (y r) = y r + 1
  let δ : Fin s → Perm (ZMod n) := fun r =>
    if π r (y r) = y r + 1 then π r else (π r)⁻¹
  have hδ_yr : ∀ r : Fin s, δ r (y r) = y r + 1 := by
    intro r; dsimp [δ]
    split_ifs with h
    · exact h
    · rcases hy_edge r with h1 | h2
      · exact False.elim (h h1.symm)
      · exact h2.symm
  have hδ_cyc : ∀ r : Fin s, (δ r).IsCycleOn Set.univ := by
    intro r; dsimp [δ]
    split_ifs with h
    · exact hcyc r
    · apply HamDecomp.all_cycle ((π r)⁻¹) 0
      intro z
      obtain ⟨k, hk⟩ := (hcyc r).2 (Set.mem_univ (0 : ZMod n)) (Set.mem_univ z)
      refine ⟨-k, ?_⟩
      simpa [zpow_neg] using hk
  have hδ_edge_iff : ∀ r z w, (w = δ r z ∨ w = (δ r)⁻¹ z) ↔ (w = π r z ∨ w = (π r)⁻¹ z) := by
    intro r z w; dsimp [δ]
    split_ifs <;> tauto
  have hδ_adj : ∀ r z, G2.Adj z (δ r z) := by
    intro r z; dsimp [δ]
    split_ifs
    · exact hadj r z
    · simpa using G2.adj_symm (hadj r ((π r)⁻¹ z))
  have hδ_dis : ∀ r1 r2, r1 ≠ r2 → ∀ z, δ r2 z ≠ δ r1 z ∧ δ r2 z ≠ (δ r1)⁻¹ z := by
    intro r1 r2 hne z
    have h_no_common : ¬ ((δ r2 z = π r1 z ∨ δ r2 z = (π r1)⁻¹ z)) := by
      have hm2 : δ r2 z = π r2 z ∨ δ r2 z = (π r2)⁻¹ z :=
        (hδ_edge_iff r2 z (δ r2 z)).mp (Or.inl rfl)
      rcases hm2 with h2 | h2 <;> rintro (h1 | h1)
      · exact (hdis r1 r2 hne z).1 (h2.symm.trans h1)
      · exact (hdis r1 r2 hne z).2 (h2.symm.trans h1)
      · exact (hdis r2 r1 hne.symm z).2 (h1.symm.trans h2)
      · have hw : π r2 ((π r1)⁻¹ z) = π r1 ((π r1)⁻¹ z) := by
          have heq : (π r2)⁻¹ z = (π r1)⁻¹ z := h2.symm.trans h1
          calc π r2 ((π r1)⁻¹ z) = π r2 ((π r2)⁻¹ z) := by rw [← heq]
            _ = z := by simp
            _ = π r1 ((π r1)⁻¹ z) := by simp
        exact (hdis r1 r2 hne ((π r1)⁻¹ z)).1 hw
    rw [← hδ_edge_iff r1 z (δ r2 z)] at h_no_common
    exact ⟨fun h => h_no_common (Or.inl h), fun h => h_no_common (Or.inr h)⟩
  have hδ_cov : ∀ z1 z2, G2.Adj z1 z2 → ∃ r, z2 = δ r z1 ∨ z2 = (δ r)⁻¹ z1 := by
    intro z1 z2 hadj12
    obtain ⟨r, u, hu⟩ := hcov s(z1, z2) (G2.mem_edgeSet.mpr hadj12)
    refine ⟨r, (hδ_edge_iff r z1 z2).mpr ?_⟩
    rcases Sym2.eq_iff.mp hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (by simp)
  have hδ_ne2 : ∀ r z, δ r (δ r z) ≠ z := by
    intro r z
    have h := perm_pow_ne_self_of_lt (δ r) (hδ_cyc r) z (d := 2) (by omega)
      (by rw [ZMod.card]; omega)
    simpa [pow_two] using h
  -- Define caterpillar permutations on ZMod m × ZMod n
  let catPerm : Fin s → Perm (ZMod m × ZMod n) := fun r =>
    { toFun := fun ⟨x, z⟩ => if z = y r then (x + 1, y r + 1) else (x, δ r z)
      invFun := fun ⟨x, w⟩ => if w = y r + 1 then (x - 1, y r) else (x, (δ r)⁻¹ w)
      left_inv := fun ⟨x, z⟩ => by
        dsimp
        by_cases hz : z = y r
        · subst hz; simp
        · simp only [hz, ↓reduceIte]
          have hne : δ r z ≠ y r + 1 := by
            intro h; rw [← hδ_yr r] at h; exact hz ((δ r).injective h)
          simp only [hne, ↓reduceIte]; simp
      right_inv := fun ⟨x, w⟩ => by
        dsimp
        by_cases hw : w = y r + 1
        · subst hw; simp
        · simp only [hw, ↓reduceIte]
          have hne : (δ r)⁻¹ w ≠ y r := by
            intro h
            have h' : w = δ r (y r) := by simpa using congrArg (δ r) h
            exact hw (h'.trans (hδ_yr r))
          split_ifs with h2
          · exact False.elim (hne h2)
          · simp }
  have hcard : 3 ≤ Fintype.card (ZMod m × ZMod n) := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card]; nlinarith
  apply (HamDecomp.perm_iff (catGraph m n G2 Y) s hcard).mpr
  refine ⟨catPerm, ?_, ?_, ?_, ?_⟩
  · -- Each catPerm r is a single cycle
    intro r
    let z0 := y r + 1
    have hf : (δ r).IsCycleOn ((Finset.univ : Finset (ZMod n)) : Set (ZMod n)) := by
      simpa using hδ_cyc r
    have hpow_n : ((δ r) ^ n) z0 = z0 := by
      have hc := hf.pow_card_apply (Finset.mem_univ z0)
      rwa [Finset.card_univ, ZMod.card] at hc
    have hpow_nm1 : ((δ r) ^ (n - 1)) z0 = y r := by
      apply (δ r).injective
      have hsplit : (δ r) ^ n = (δ r) ^ (n - 1 + 1) := congrArg ((δ r) ^ ·) (by omega)
      have h1 : δ r (((δ r) ^ (n - 1)) z0) = ((δ r) ^ n) z0 := by
        rw [hsplit, pow_succ', Perm.mul_apply]
      rw [h1, hpow_n, hδ_yr r]
    have hnot_yr : ∀ t : ℕ, t < n - 1 → ((δ r) ^ t) z0 ≠ y r := by
      intro t ht heq
      have h1 : ((δ r) ^ (t + 1)) z0 = z0 := by
        rw [pow_succ', Perm.mul_apply, heq, hδ_yr r]
      exact perm_pow_ne_self_of_lt (δ r) (hδ_cyc r) z0 (d := t + 1) (by omega)
        (by rw [ZMod.card]; omega) h1
    have hcat_t : ∀ (x : ZMod m) (t : ℕ), t ≤ n - 1 →
        ((catPerm r) ^ t) (x, z0) = (x, ((δ r) ^ t) z0) := by
      intro x t
      induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro ht
        rw [pow_succ', Perm.mul_apply, ih (by omega)]
        have hne : ((δ r) ^ t) z0 ≠ y r := hnot_yr t (by omega)
        change (if ((δ r) ^ t) z0 = y r then _ else _) = _
        simp only [hne, ↓reduceIte]
        rw [pow_succ', Perm.mul_apply]
    have hcat_n : ∀ x : ZMod m, ((catPerm r) ^ n) (x, z0) = (x + 1, z0) := by
      intro x
      have hsplit : (catPerm r) ^ n = (catPerm r) ^ (n - 1 + 1) :=
        congrArg ((catPerm r) ^ ·) (by omega)
      rw [hsplit, pow_succ', Perm.mul_apply, hcat_t x (n - 1) le_rfl, hpow_nm1]
      change (if y r = y r then (x + 1, y r + 1) else _) = (x + 1, z0)
      simp only [↓reduceIte]; rfl
    have hcat_qn : ∀ q : ℕ, ((catPerm r) ^ (q * n)) (0, z0) = ((q : ZMod m), z0) := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.succ_mul, add_comm (q * n) n, pow_add, Perm.mul_apply, ih, hcat_n]
        push_cast; rfl
    apply HamDecomp.all_cycle (catPerm r) (0, z0)
    rintro ⟨x, z⟩
    obtain ⟨k, _, rfl⟩ := hf.exists_pow_eq (Finset.mem_univ z0) (Finset.mem_univ z)
    have hmul : ∀ q : ℕ, (((δ r) ^ n) ^ q) z0 = z0 := by
      intro q; induction q with
      | zero => rfl
      | succ q ih => rw [pow_succ', Perm.mul_apply, ih, hpow_n]
    let t := k % n
    have ht_le : t ≤ n - 1 := by have := Nat.mod_lt k (by omega : 0 < n); omega
    have hkt : ((δ r) ^ k) z0 = ((δ r) ^ t) z0 := by
      conv_lhs => rw [← Nat.mod_add_div k n]
      rw [pow_add, Perm.mul_apply, pow_mul, hmul]
    rw [hkt]
    refine ⟨((t + x.val * n : ℕ) : ℤ), ?_⟩
    rw [zpow_natCast, pow_add, Perm.mul_apply, hcat_qn x.val, ZMod.natCast_zmod_val,
      hcat_t x t ht_le]
  · -- Adjacency in catGraph
    intro r ⟨x, z⟩
    dsimp [catGraph, catPerm]
    split_ifs with hz
    · subst hz
      right
      refine ⟨fun h => h10m (by linear_combination -h), y r,
        Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · left
      refine ⟨rfl, hδ_adj r z, ?_⟩
      rintro ⟨y', hy', ⟨rfl, h1⟩ | ⟨h1, h2⟩⟩
      · obtain ⟨r', _, rfl⟩ := Finset.mem_image.mp hy'
        by_cases hrr : r' = r
        · subst hrr; exact hz rfl
        · exact (hδ_dis r' r hrr (y r')).1 (h1.trans (hδ_yr r').symm)
      · obtain ⟨r', _, rfl⟩ := Finset.mem_image.mp hy'
        dsimp at h1
        by_cases hrr : r' = r
        · subst r'
          have h2cyc : δ r (δ r (y r)) = y r := by
            rw [hδ_yr r, ← h2, h1]
          exact hδ_ne2 r (y r) h2cyc
        · have hinv : (δ r')⁻¹ (y r' + 1) = y r' := by
            apply (δ r').injective; simp [hδ_yr r']
          have heq_inv : δ r z = (δ r')⁻¹ z := by
            calc δ r z = y r' := h1
              _ = (δ r')⁻¹ (y r' + 1) := hinv.symm
              _ = (δ r')⁻¹ z := by rw [← h2]
          exact (hδ_dis r' r hrr z).2 heq_inv
  · -- Edge disjointness between catPerm r1 and catPerm r2
    intro r1 r2 hne ⟨x, z⟩
    have hy_ne : y r1 ≠ y r2 := fun h => hne (hy_inj h)
    constructor
    · change (if z = y r2 then (x + 1, y r2 + 1) else (x, δ r2 z)) ≠
        (if z = y r1 then (x + 1, y r1 + 1) else (x, δ r1 z))
      split_ifs with h2 h1 h1
      · exact False.elim (hy_ne (h1.symm.trans h2))
      · intro h; exact h10m (by linear_combination congrArg Prod.fst h)
      · intro h; exact h10m (by linear_combination -(congrArg Prod.fst h))
      · intro h; exact (hδ_dis r1 r2 hne z).1 (congrArg Prod.snd h)
    · change (if z = y r2 then (x + 1, y r2 + 1) else (x, δ r2 z)) ≠
        (if z = y r1 + 1 then (x - 1, y r1) else (x, (δ r1)⁻¹ z))
      split_ifs with h2 h1 h1
      · intro h; exact h20m (by linear_combination congrArg Prod.fst h)
      · intro h; exact h10m (by linear_combination congrArg Prod.fst h)
      · intro h; exact h10m (by linear_combination congrArg Prod.fst h)
      · intro h; exact (hδ_dis r1 r2 hne z).2 (congrArg Prod.snd h)
  · -- Edge coverage of catGraph
    intro ed hed
    induction ed using Sym2.inductionOn with
    | _ p q =>
      rcases p with ⟨x1, z1⟩
      rcases q with ⟨x2, z2⟩
      have hadj_cat := (catGraph m n G2 Y).mem_edgeSet.mp hed
      rcases hadj_cat with ⟨rfl, hadj2, hnoY⟩ | ⟨_, z, hzY, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
      · obtain ⟨r, hr | hr⟩ := hδ_cov z1 z2 hadj2
        · have hne_yr : z1 ≠ y r := by
            intro heq; subst heq
            exact hnoY ⟨y r, Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩,
              Or.inl ⟨rfl, hr.trans (hδ_yr r)⟩⟩
          refine ⟨r, (x1, z1), ?_⟩
          dsimp [catPerm]; simp only [hne_yr, ↓reduceIte, hr]
        · have hz1 : z1 = δ r z2 := by rw [hr]; simp
          have hne_yr : z2 ≠ y r := by
            intro heq; subst heq
            exact hnoY ⟨y r, Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩,
              Or.inr ⟨rfl, hz1.trans (hδ_yr r)⟩⟩
          refine ⟨r, (x1, z2), ?_⟩
          dsimp [catPerm]; simp only [hne_yr, ↓reduceIte, ← hz1, Sym2.eq_swap]
      · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hzY
        refine ⟨r, (x1, y r), ?_⟩
        dsimp [catPerm]; simp only [↓reduceIte]
      · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hzY
        refine ⟨r, (x2, y r), ?_⟩
        dsimp [catPerm]; simp only [↓reduceIte, Sym2.eq_swap]

/-! #### Step 3 of Case B2: Hstar Decomposition via Horizontal Shear -/

def Hstar (m n : ℕ) (Y : Finset (ZMod n)) : SimpleGraph (ZMod m × ZMod n) where
  Adj p q :=
    p ≠ q ∧ (
      (p.1 = q.1 ∧ ((p.2 ∈ Y ∧ q.2 = p.2 + 1) ∨ (q.2 ∈ Y ∧ p.2 = q.2 + 1))) ∨
      ((q.1 = p.1 + 1 ∧ p.2 ∉ Y ∧ q.2 = p.2 + 1) ∨ (p.1 = q.1 + 1 ∧ q.2 ∉ Y ∧ p.2 = q.2 + 1)) ∨
      ((q.1 = p.1 + 1 ∧ p.2 = q.2) ∨ (p.1 = q.1 + 1 ∧ p.2 = q.2)))
  symm := ⟨by
    rintro ⟨x1, z1⟩ ⟨x2, z2⟩ ⟨hne, ⟨hx, h⟩ | (h | h) | (h | h)⟩
    · exact ⟨hne.symm, Or.inl ⟨hx.symm, h.symm⟩⟩
    · exact ⟨hne.symm, Or.inr (Or.inl (Or.inr h))⟩
    · exact ⟨hne.symm, Or.inr (Or.inl (Or.inl h))⟩
    · exact ⟨hne.symm, Or.inr (Or.inr (Or.inr ⟨h.1, h.2.symm⟩))⟩
    · exact ⟨hne.symm, Or.inr (Or.inr (Or.inl ⟨h.1, h.2.symm⟩))⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def stepY {m n : ℕ} (Y : Finset (ZMod n)) (z : ZMod n) : ZMod m :=
  if z ∈ Y then 0 else 1

def offsetY {m n : ℕ} (Y : Finset (ZMod n)) : ℕ → ZMod m
  | 0 => 0
  | k + 1 => offsetY Y k + stepY Y (k : ZMod n)

set_option maxHeartbeats 800000 in
lemma hstar_decomp {m n : ℕ} (hm : 3 ≤ m) (hn : 4 ≤ n) (Y : Finset (ZMod n)) :
    HamDecomp.HasHamiltonDecomp (Hstar m n Y) 2 := by
  classical
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  have hmn_pos : 0 < m * n := Nat.mul_pos (by omega) (by omega)
  have : NeZero (m * n) := ⟨by omega⟩
  have h10m : (1 : ZMod m) ≠ 0 := zmod_one_ne_zero (by omega)
  have h20m : (2 : ZMod m) ≠ 0 := zmod_two_ne_zero hm
  have h10n : (1 : ZMod n) ≠ 0 := zmod_one_ne_zero (by omega)
  let t : ZMod m := offsetY Y n
  let B := ZMod m × ZMod (m * n)
  let gL : B := (-t, (n : ZMod (m * n)))
  let L : AddSubgroup B := AddSubgroup.zmultiples gL
  let A := B ⧸ L
  let mkL : B →+ A := QuotientAddGroup.mk' L
  have hmkL_gL : mkL (-t, (n : ZMod (m * n))) = 0 :=
    (QuotientAddGroup.eq_zero_iff gL).mpr (AddSubgroup.mem_zmultiples gL)
  -- Divisibility characterization of L
  have fact_L1 : ∀ (u : ZMod m) (d : ℤ),
      mkL (u, (d : ZMod (m * n))) = 0 → ∃ k : ℤ, d = (n : ℤ) * k := by
    intro u d h0
    obtain ⟨c, hc⟩ := AddSubgroup.mem_zmultiples_iff.mp ((QuotientAddGroup.eq_zero_iff _).mp h0)
    have hs : c • (n : ZMod (m * n)) = (d : ZMod (m * n)) := congrArg Prod.snd hc
    rw [zsmul_eq_mul] at hs
    have hsub : (((c * (n : ℤ) - d : ℤ) : ZMod (m * n))) = 0 := by
      push_cast; linear_combination hs
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (c * (n : ℤ) - d) (m * n)).mp hsub
    refine ⟨c - (m : ℤ) * k, ?_⟩
    push_cast at hk
    linarith
  have fact_L2 : ∀ (u : ZMod m), mkL (u, 0) = 0 → u = 0 := by
    intro u h0
    obtain ⟨c, hc⟩ := AddSubgroup.mem_zmultiples_iff.mp ((QuotientAddGroup.eq_zero_iff _).mp h0)
    have hf : c • (-t) = u := congrArg Prod.fst hc
    have hs : c • (n : ZMod (m * n)) = 0 := congrArg Prod.snd hc
    rw [zsmul_eq_mul] at hs
    have hcast : (((c * (n : ℤ) : ℤ) : ZMod (m * n))) = 0 := by
      push_cast; exact hs
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (c * (n : ℤ)) (m * n)).mp hcast
    have hc_eq : c = (m : ℤ) * k := by
      push_cast at hk
      nlinarith
    rw [← hf, hc_eq, zsmul_eq_mul]
    push_cast
    rw [ZMod.natCast_self, zero_mul, zero_mul]
  let a : A := mkL (1, 0)
  let b : A := mkL (0, 1)
  have ha0 : a ≠ 0 := fun h => h10m (fact_L2 1 h)
  have ha2 : a + a ≠ 0 := by
    intro h
    have h' : mkL (2, 0) = 0 := by
      have hm_add : a + a = mkL ((1, 0) + (1, 0)) := (map_add mkL _ _).symm
      rw [hm_add] at h
      have hp : (((1, 0) : B) + (1, 0)) = (2, 0) :=
        Prod.ext (by change (1 : ZMod m) + 1 = 2; ring) (by change (0 : ZMod (m * n)) + 0 = 0; ring)
      rwa [hp] at h
    exact h20m (fact_L2 2 h')
  have hb0 : b ≠ 0 := by
    intro h
    have h' : mkL (0, ((1 : ℤ) : ZMod (m * n))) = 0 := by simpa using h
    obtain ⟨k, hk⟩ := fact_L1 0 1 h'
    rcases le_or_gt k 0 with hk0 | hk1 <;> nlinarith
  have hb2 : b + b ≠ 0 := by
    intro h
    have h' : mkL (0, ((2 : ℤ) : ZMod (m * n))) = 0 := by
      have hm_add : b + b = mkL ((0, 1) + (0, 1)) := (map_add mkL _ _).symm
      rw [hm_add] at h
      have hp : (((0, 1) : B) + (0, 1)) = (0, ((2 : ℤ) : ZMod (m * n))) :=
        Prod.ext (by change (0 : ZMod m) + 0 = 0; ring)
          (by change (1 : ZMod (m * n)) + 1 = ((2 : ℤ) : ZMod (m * n)); push_cast; ring)
      rwa [hp] at h
    obtain ⟨k, hk⟩ := fact_L1 0 2 h'
    rcases le_or_gt k 0 with hk0 | hk1 <;> nlinarith
  have hab_ne : a ≠ b := by
    intro h
    have h' : mkL (1, ((-1 : ℤ) : ZMod (m * n))) = 0 := by
      have hsub : a - b = 0 := sub_eq_zero.mpr h
      have hm_sub : a - b = mkL ((1, 0) - (0, 1)) := (map_sub mkL _ _).symm
      rw [hm_sub] at hsub
      have hp : (((1, 0) : B) - (0, 1)) = (1, ((-1 : ℤ) : ZMod (m * n))) :=
        Prod.ext (by change (1 : ZMod m) - 0 = 1; ring)
          (by change (0 : ZMod (m * n)) - 1 = ((-1 : ℤ) : ZMod (m * n)); push_cast; ring)
      rwa [hp] at hsub
    obtain ⟨k, hk⟩ := fact_L1 1 (-1) h'
    rcases lt_or_ge k 0 with hk0 | hk1 <;> nlinarith
  have hab_neg_ne : a ≠ -b := by
    intro h
    have h' : mkL (1, ((1 : ℤ) : ZMod (m * n))) = 0 := by
      have hadd : a + b = 0 := add_eq_zero_iff_eq_neg.mpr h
      have hm_add : a + b = mkL ((1, 0) + (0, 1)) := (map_add mkL _ _).symm
      rw [hm_add] at hadd
      have hp : (((1, 0) : B) + (0, 1)) = (1, ((1 : ℤ) : ZMod (m * n))) :=
        Prod.ext (by change (1 : ZMod m) + 0 = 1; ring)
          (by change (0 : ZMod (m * n)) + 1 = ((1 : ℤ) : ZMod (m * n)); push_cast; ring)
      rwa [hp] at hadd
    obtain ⟨k, hk⟩ := fact_L1 1 1 h'
    rcases le_or_gt k 0 with hk0 | hk1 <;> nlinarith
  have hspans : HamTorus.Spans a b := by
    intro q
    obtain ⟨⟨u, v⟩, rfl⟩ := QuotientAddGroup.mk'_surjective L q
    refine ⟨(u.val : ℤ), (v.val : ℤ), ?_⟩
    dsimp [a, b]
    rw [← map_zsmul, ← map_zsmul, ← map_add]
    congr 1
    ext
    · change u = (u.val : ℤ) • (1 : ZMod m) + (v.val : ℤ) • (0 : ZMod m)
      rw [smul_zero, add_zero, zmod_zsmul_one]
    · change v = (u.val : ℤ) • (0 : ZMod (m * n)) + (v.val : ℤ) • (1 : ZMod (m * n))
      rw [smul_zero, zero_add, zmod_zsmul_one]
  have hpermA : HamDecomp.PermDecomp (SimpleGraph.addCayley ({a, -a, b, -b} : Set A)) 2 :=
    HamTorus.solveFour hspans (addOrderOf_ge_three ha0 ha2) (addOrderOf_ge_three hb0 hb2)
      hab_ne hab_neg_ne
  -- Shear bijection Ψ : ZMod m × ZMod n → A
  let Ψ : ZMod m × ZMod n → A := fun ⟨x, z⟩ =>
    mkL (x - offsetY Y z.val, (z.val : ZMod (m * n)))
  have hΨ_inj : Function.Injective Ψ := by
    rintro ⟨x1, z1⟩ ⟨x2, z2⟩ h
    have hsub : mkL ((x1 - offsetY Y z1.val) - (x2 - offsetY Y z2.val),
        (((z1.val : ℤ) - (z2.val : ℤ) : ℤ) : ZMod (m * n))) = 0 := by
      have h0 : Ψ (x1, z1) - Ψ (x2, z2) = 0 := sub_eq_zero.mpr h
      dsimp [Ψ] at h0
      rw [← map_sub] at h0
      convert h0 using 2
      push_cast; rfl
    obtain ⟨k, hk⟩ := fact_L1 _ ((z1.val : ℤ) - (z2.val : ℤ)) hsub
    have hz1_lt : z1.val < n := z1.val_lt
    have hz2_lt : z2.val < n := z2.val_lt
    have hk0 : k = 0 := by
      by_contra hkne
      rcases lt_or_gt_of_ne hkne with hlt | hgt <;> nlinarith
    rw [hk0, mul_zero] at hk
    have hval_eq : z1.val = z2.val := by omega
    have hz_eq : z1 = z2 := ZMod.val_injective n hval_eq
    subst hz_eq
    have hx0 : mkL (x1 - x2, 0) = 0 := by
      have hp : ((x1 - offsetY Y z1.val - (x2 - offsetY Y z1.val),
          (((z1.val : ℤ) - (z1.val : ℤ) : ℤ) : ZMod (m * n))) : B) = (x1 - x2, 0) :=
        Prod.ext (by ring) (by simp)
      rwa [hp] at hsub
    have hxeq : x1 = x2 := sub_eq_zero.mp (fact_L2 (x1 - x2) hx0)
    subst hxeq
    rfl
  have hΨ_surj : Function.Surjective Ψ := by
    intro q_el
    obtain ⟨⟨u, v⟩, rfl⟩ := QuotientAddGroup.mk'_surjective L q_el
    let r := v.val % n
    let q := v.val / n
    have hr_lt : r < n := Nat.mod_lt v.val (by omega)
    let z : ZMod n := (r : ZMod n)
    have hz_val : z.val = r := by
      dsimp [z]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hr_lt]
    let x : ZMod m := u + (q : ZMod m) * t + offsetY Y r
    refine ⟨(x, z), ?_⟩
    have hv_decomp : v = (r : ZMod (m * n)) + (q : ZMod (m * n)) * (n : ZMod (m * n)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val v, ← Nat.mod_add_div v.val n]
      dsimp [r, q]; push_cast; ring
    change mkL (x - offsetY Y z.val, (z.val : ZMod (m * n))) = mkL (u, v)
    rw [hz_val]
    apply sub_eq_zero.mp
    rw [← map_sub mkL]
    have hpair : ((x - offsetY Y r, (r : ZMod (m * n))) : B) - (u, v) =
        (-(q : ℤ)) • (-t, (n : ZMod (m * n))) := by
      refine Prod.ext ?_ ?_
      · change (x - offsetY Y r) - u = (-(q : ℤ)) • (-t)
        dsimp [x]; rw [neg_zsmul, natCast_zsmul, nsmul_eq_mul]; ring
      · change (r : ZMod (m * n)) - v = (-(q : ℤ)) • (n : ZMod (m * n))
        rw [hv_decomp, neg_zsmul, natCast_zsmul, nsmul_eq_mul]; ring
    rw [hpair, map_zsmul, hmkL_gL, smul_zero]
  have hΨ_step_a : ∀ (x : ZMod m) (z : ZMod n), Ψ (x + 1, z) = Ψ (x, z) + a := by
    intro x z
    change mkL (x + 1 - offsetY Y z.val, (z.val : ZMod (m * n))) =
      mkL (x - offsetY Y z.val, (z.val : ZMod (m * n))) + mkL (1, 0)
    rw [← map_add mkL]
    congr 1
    exact Prod.ext
      (by change x + 1 - offsetY Y z.val = x - offsetY Y z.val + 1; ring)
      (by change (z.val : ZMod (m * n)) = (z.val : ZMod (m * n)) + 0; ring)
  have hΨ_step_b : ∀ (x : ZMod m) (z : ZMod n),
      Ψ (x + stepY Y z, z + 1) = Ψ (x, z) + b := by
    intro x z
    have hlt_n : z.val < n := z.val_lt
    by_cases hlast : z.val + 1 < n
    · have hz1_val : (z + 1).val = z.val + 1 := by
        have heq : z + 1 = ((z.val + 1 : ℕ) : ZMod n) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val z]
          push_cast; rfl
        rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt hlast]
      change mkL (x + stepY Y z - offsetY Y (z + 1).val, ((z + 1).val : ZMod (m * n))) =
        mkL (x - offsetY Y z.val, (z.val : ZMod (m * n))) + mkL (0, 1)
      rw [hz1_val, ← map_add mkL]
      congr 1
      refine Prod.ext ?_ ?_
      · change x + stepY Y z - (offsetY Y z.val + stepY Y (z.val : ZMod n)) =
          x - offsetY Y z.val + 0
        rw [ZMod.natCast_zmod_val]; ring
      · change ((z.val + 1 : ℕ) : ZMod (m * n)) = (z.val : ZMod (m * n)) + 1
        push_cast; ring
    · have hz_eq : z.val = n - 1 := by omega
      have hz1_zero : z + 1 = 0 := by
        have heq : z + 1 = (n : ZMod n) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val z, hz_eq]
          have hc : ((n - 1 : ℕ) : ZMod n) + 1 = ((n - 1 + 1 : ℕ) : ZMod n) := by
            push_cast; rfl
          rw [hc, show n - 1 + 1 = n by omega]
        rw [heq, ZMod.natCast_self]
      have ht_eq : t = offsetY Y (n - 1) + stepY Y z := by
        have hn_split : @offsetY m n Y n = @offsetY m n Y ((n - 1) + 1) :=
          congrArg (@offsetY m n Y) (by omega)
        change @offsetY m n Y n = _
        rw [hn_split]
        dsimp [offsetY]
        rw [← hz_eq, ZMod.natCast_zmod_val]
      change mkL (x + stepY Y z - offsetY Y (z + 1).val, ((z + 1).val : ZMod (m * n))) =
        mkL (x - offsetY Y z.val, (z.val : ZMod (m * n))) + mkL (0, 1)
      rw [hz1_zero, ZMod.val_zero, Nat.cast_zero, hz_eq, ← map_add mkL]
      apply sub_eq_zero.mp
      rw [← map_sub mkL]
      have hpair : ((x + stepY Y z - offsetY Y 0, (0 : ZMod (m * n))) : B) -
          ((x - offsetY Y (n - 1), ((n - 1 : ℕ) : ZMod (m * n))) + (0, 1)) =
          -(((-t, (n : ZMod (m * n))) : B)) := by
        refine Prod.ext ?_ ?_
        · change (x + stepY Y z - 0) - ((x - offsetY Y (n - 1)) + 0) = -(-t)
          rw [ht_eq]; ring
        · change (0 : ZMod (m * n)) - (((n - 1 : ℕ) : ZMod (m * n)) + 1) = -(n : ZMod (m * n))
          have hn1 : (((n - 1 : ℕ) : ZMod (m * n)) + 1) = (n : ZMod (m * n)) := by
            have hc : (((n - 1 : ℕ) : ZMod (m * n)) + 1) = ((n - 1 + 1 : ℕ) : ZMod (m * n)) := by
              push_cast; rfl
            rw [hc, show n - 1 + 1 = n by omega]
          rw [hn1]; ring
      rw [hpair, map_neg, hmkL_gL, neg_zero]
  let eqv : ZMod m × ZMod n ≃ A := Equiv.ofBijective Ψ ⟨hΨ_inj, hΨ_surj⟩
  let iso : Hstar m n Y ≃g SimpleGraph.addCayley ({a, -a, b, -b} : Set A) :=
    { toEquiv := eqv
      map_rel_iff' := by
        rintro ⟨x1, z1⟩ ⟨x2, z2⟩
        change (SimpleGraph.addCayley ({a, -a, b, -b} : Set A)).Adj (Ψ (x1, z1)) (Ψ (x2, z2)) ↔
          (Hstar m n Y).Adj (x1, z1) (x2, z2)
        rw [addCayley_four_adj ha0 hb0]
        have h_a_pos : Ψ (x2, z2) - Ψ (x1, z1) = a ↔ (x2, z2) = (x1 + 1, z1) := by
          rw [sub_eq_iff_eq_add', ← hΨ_step_a x1 z1]
          exact ⟨fun h => hΨ_inj h, fun h => congrArg Ψ h⟩
        have h_a_neg : Ψ (x2, z2) - Ψ (x1, z1) = -a ↔ (x1, z1) = (x2 + 1, z2) := by
          have : Ψ (x2, z2) - Ψ (x1, z1) = -a ↔ Ψ (x1, z1) = Ψ (x2, z2) + a := by
            constructor
            · intro h
              calc Ψ (x1, z1) = Ψ (x2, z2) - (Ψ (x2, z2) - Ψ (x1, z1)) := by abel
                _ = Ψ (x2, z2) - (-a) := by rw [h]
                _ = Ψ (x2, z2) + a := by abel
            · intro h; rw [h]; abel
          rw [this, ← hΨ_step_a x2 z2]
          exact ⟨fun h => hΨ_inj h, fun h => congrArg Ψ h⟩
        have h_b_pos : Ψ (x2, z2) - Ψ (x1, z1) = b ↔ (x2, z2) = (x1 + stepY Y z1, z1 + 1) := by
          rw [sub_eq_iff_eq_add', ← hΨ_step_b x1 z1]
          exact ⟨fun h => hΨ_inj h, fun h => congrArg Ψ h⟩
        have h_b_neg : Ψ (x2, z2) - Ψ (x1, z1) = -b ↔ (x1, z1) = (x2 + stepY Y z2, z2 + 1) := by
          have : Ψ (x2, z2) - Ψ (x1, z1) = -b ↔ Ψ (x1, z1) = Ψ (x2, z2) + b := by
            constructor
            · intro h
              calc Ψ (x1, z1) = Ψ (x2, z2) - (Ψ (x2, z2) - Ψ (x1, z1)) := by abel
                _ = Ψ (x2, z2) - (-b) := by rw [h]
                _ = Ψ (x2, z2) + b := by abel
            · intro h; rw [h]; abel
          rw [this, ← hΨ_step_b x2 z2]
          exact ⟨fun h => hΨ_inj h, fun h => congrArg Ψ h⟩
        rw [h_a_pos, h_a_neg, h_b_pos, h_b_neg]
        dsimp [Hstar, stepY]
        constructor
        · rintro (h | h | h | h)
          · rcases (Prod.mk.injEq _ _ _ _).mp h with ⟨rfl, rfl⟩
            refine ⟨fun heq => h10m (by linear_combination -(congrArg Prod.fst heq)), ?_⟩
            exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
          · rcases (Prod.mk.injEq _ _ _ _).mp h with ⟨rfl, rfl⟩
            refine ⟨fun heq => h10m (by linear_combination congrArg Prod.fst heq), ?_⟩
            exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
          · rcases (Prod.mk.injEq _ _ _ _).mp h with ⟨hx, rfl⟩
            refine ⟨fun heq => h10n (by linear_combination -(congrArg Prod.snd heq)), ?_⟩
            by_cases hzY : z1 ∈ Y
            · simp only [hzY, ↓reduceIte, add_zero] at hx
              exact Or.inl ⟨hx.symm, Or.inl ⟨hzY, rfl⟩⟩
            · simp only [hzY, ↓reduceIte] at hx
              exact Or.inr (Or.inl (Or.inl ⟨hx, hzY, rfl⟩))
          · rcases (Prod.mk.injEq _ _ _ _).mp h with ⟨hx, rfl⟩
            refine ⟨fun heq => h10n (by linear_combination congrArg Prod.snd heq), ?_⟩
            by_cases hzY : z2 ∈ Y
            · simp only [hzY, ↓reduceIte, add_zero] at hx
              exact Or.inl ⟨hx, Or.inr ⟨hzY, rfl⟩⟩
            · simp only [hzY, ↓reduceIte] at hx
              exact Or.inr (Or.inl (Or.inr ⟨hx, hzY, rfl⟩))
        · rintro ⟨_, ⟨hx, ⟨hzY, hz⟩ | ⟨hzY, hz⟩⟩ |
            (⟨hx, hzY, hz⟩ | ⟨hx, hzY, hz⟩) |
            (⟨hx, hz⟩ | ⟨hx, hz⟩)⟩
          · right; right; left
            simp only [hzY, ↓reduceIte, add_zero]; exact Prod.ext hx.symm hz
          · right; right; right
            simp only [hzY, ↓reduceIte, add_zero]; exact Prod.ext hx hz
          · right; right; left
            simp only [hzY, ↓reduceIte]; exact Prod.ext hx hz
          · right; right; right
            simp only [hzY, ↓reduceIte]; exact Prod.ext hx hz
          · left; exact Prod.ext hx hz.symm
          · right; left; exact Prod.ext hx hz }
  have hcard : 3 ≤ Fintype.card (ZMod m × ZMod n) := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card]; nlinarith
  have : Nonempty A := ⟨0⟩
  exact (HamDecomp.perm_iff (Hstar m n Y) 2 hcard).mpr (permDecomp_of_iso iso.symm hpermA)

/-! #### Step 4 of Case B2: Remaining Constant Shifts {2, ..., n - 1} -/

def shiftGraph (m n : ℕ) (c : ZMod n) : SimpleGraph (ZMod m × ZMod n) where
  Adj p q :=
    p ≠ q ∧ ((q.1 = p.1 + 1 ∧ q.2 = p.2 + c) ∨ (p.1 = q.1 + 1 ∧ p.2 = q.2 + c))
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma shiftGraph_disjoint {m n : ℕ} (hm : 3 ≤ m) {c1 c2 : ZMod n} (hne : c1 ≠ c2) :
    ∀ p q : ZMod m × ZMod n, (shiftGraph m n c1).Adj p q → ¬ (shiftGraph m n c2).Adj p q := by
  have h20m : (2 : ZMod m) ≠ 0 := zmod_two_ne_zero hm
  rintro ⟨x1, z1⟩ ⟨x2, z2⟩ ⟨_, ⟨hx1, hz1⟩ | ⟨hx1, hz1⟩⟩ ⟨_, ⟨hx2, hz2⟩ | ⟨hx2, hz2⟩⟩
  · exact hne (add_left_cancel (hz1.symm.trans hz2))
  · exact h20m (by linear_combination -hx1 - hx2)
  · exact h20m (by linear_combination -hx1 - hx2)
  · exact hne (add_left_cancel (hz1.symm.trans hz2))

lemma consec_shift_pair_decomp {m n : ℕ} (hm : 3 ≤ m) (hn : 4 ≤ n) (c : ZMod n) :
    HamDecomp.HasHamiltonDecomp (shiftGraph m n c ⊔ shiftGraph m n (c + 1)) 2 := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  have h10m : (1 : ZMod m) ≠ 0 := zmod_one_ne_zero (by omega)
  have h20m : (2 : ZMod m) ≠ 0 := zmod_two_ne_zero hm
  have h10n : (1 : ZMod n) ≠ 0 := zmod_one_ne_zero (by omega)
  let a : ZMod m × ZMod n := (1, c)
  let b : ZMod m × ZMod n := (1, c + 1)
  have ha0 : a ≠ 0 := fun h => h10m (congrArg Prod.fst h)
  have hb0 : b ≠ 0 := fun h => h10m (congrArg Prod.fst h)
  have hcard : 3 ≤ Fintype.card (ZMod m × ZMod n) := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card]; nlinarith
  have heq : shiftGraph m n c ⊔ shiftGraph m n (c + 1) =
      SimpleGraph.addCayley ({a, -a, b, -b} : Set (ZMod m × ZMod n)) := by
    ext p q
    rcases p with ⟨x1, z1⟩
    rcases q with ⟨x2, z2⟩
    rw [sup_adj, addCayley_four_adj ha0 hb0]
    dsimp [shiftGraph, a, b]
    simp only [Prod.mk.injEq]
    constructor
    · rintro (⟨_, ⟨hx, hz⟩ | ⟨hx, hz⟩⟩ | ⟨_, ⟨hx, hz⟩ | ⟨hx, hz⟩⟩)
      · left; exact ⟨by linear_combination hx, by linear_combination hz⟩
      · right; left; exact ⟨by linear_combination -hx, by linear_combination -hz⟩
      · right; right; left; exact ⟨by linear_combination hx, by linear_combination hz⟩
      · right; right; right; exact ⟨by linear_combination -hx, by linear_combination -hz⟩
    · rintro (⟨hf, hs⟩ | ⟨hf, hs⟩ | ⟨hf, hs⟩ | ⟨hf, hs⟩)
      · left; refine ⟨fun heq => h10m (by rw [heq.1, sub_self] at hf; exact hf.symm), ?_⟩
        left; exact ⟨by linear_combination hf, by linear_combination hs⟩
      · left; refine ⟨fun heq => h10m (by
          rw [heq.1, sub_self] at hf; exact neg_eq_zero.mp hf.symm), ?_⟩
        right; exact ⟨by linear_combination -hf, by linear_combination -hs⟩
      · right; refine ⟨fun heq => h10m (by rw [heq.1, sub_self] at hf; exact hf.symm), ?_⟩
        left; exact ⟨by linear_combination hf, by linear_combination hs⟩
      · right; refine ⟨fun heq => h10m (by
          rw [heq.1, sub_self] at hf; exact neg_eq_zero.mp hf.symm), ?_⟩
        right; exact ⟨by linear_combination -hf, by linear_combination -hs⟩
  rw [heq]
  apply (HamDecomp.perm_iff _ 2 hcard).mpr
  refine HamTorus.solveFour ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x, z⟩
    let u : ℤ := (x.val : ℤ)
    let v : ℤ := ((z - u • c).val : ℤ)
    refine ⟨u - v, v, ?_⟩
    have hba : b - a = ((0 : ZMod m), (1 : ZMod n)) :=
      Prod.ext (by change (1 : ZMod m) - 1 = 0; ring) (by change c + 1 - c = 1; ring)
    have hlin : (u - v) • a + v • b = u • a + v • (b - a) := by
      rw [sub_zsmul, zsmul_sub]; abel
    rw [hlin, hba]
    ext
    · change x = u • (1 : ZMod m) + v • (0 : ZMod m)
      rw [smul_zero, add_zero]; exact (zmod_zsmul_one x).symm
    · change z = u • c + v • (1 : ZMod n)
      have hv : v • (1 : ZMod n) = z - u • c := zmod_zsmul_one _
      rw [hv]; abel
  · refine addOrderOf_ge_three ha0 (fun h => h20m ?_)
    have hf : (1 : ZMod m) + 1 = 0 := congrArg Prod.fst h
    simpa [one_add_one_eq_two] using hf
  · refine addOrderOf_ge_three hb0 (fun h => h20m ?_)
    have hf : (1 : ZMod m) + 1 = 0 := congrArg Prod.fst h
    simpa [one_add_one_eq_two] using hf
  · intro h
    have hs : c = c + 1 := congrArg Prod.snd h
    exact h10n (by linear_combination -hs)
  · intro h
    have hf : (1 : ZMod m) = -1 := congrArg Prod.fst h
    exact h20m (by linear_combination hf)

set_option maxHeartbeats 800000 in
lemma triple_shift_decomp {m n : ℕ} (hm : 3 ≤ m) (hn : 5 ≤ n) :
    HamDecomp.HasHamiltonDecomp
      (shiftGraph m n 2 ⊔ shiftGraph m n 3 ⊔ shiftGraph m n 4) 3 := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  have h10m : (1 : ZMod m) ≠ 0 := zmod_one_ne_zero (by omega)
  have h20m : (2 : ZMod m) ≠ 0 := zmod_two_ne_zero hm
  have h1_ne_neg1 : (1 : ZMod m) ≠ -1 := fun h => h20m (by linear_combination h)
  have hv2 : ((2 : ZMod n)).val = 2 := by
    change (((2 : ℕ) : ZMod n)).val = 2; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hv3 : ((3 : ZMod n)).val = 3 := by
    change (((3 : ℕ) : ZMod n)).val = 3; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hv4 : ((4 : ZMod n)).val = 4 := by
    change (((4 : ℕ) : ZMod n)).val = 4; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have h23 : (2 : ZMod n) ≠ 3 := fun h => by
    have hv := congrArg ZMod.val h; rw [hv2, hv3] at hv; omega
  have h24 : (2 : ZMod n) ≠ 4 := fun h => by
    have hv := congrArg ZMod.val h; rw [hv2, hv4] at hv; omega
  have h34 : (3 : ZMod n) ≠ 4 := fun h => by
    have hv := congrArg ZMod.val h; rw [hv3, hv4] at hv; omega
  let p2 : ZMod m × ZMod n := (1, 2)
  let n2 : ZMod m × ZMod n := (-1, -2)
  let p3 : ZMod m × ZMod n := (1, 3)
  let n3 : ZMod m × ZMod n := (-1, -3)
  let p4 : ZMod m × ZMod n := (1, 4)
  let n4 : ZMod m × ZMod n := (-1, -4)
  let S : Finset (ZMod m × ZMod n) := {p2, n2, p3, n3, p4, n4}
  have hS_card : S.card = 6 := by
    have m1 : p2 ∉ ({n2, p3, n3, p4, n4} : Finset (ZMod m × ZMod n)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h => h1_ne_neg1 (congrArg Prod.fst h),
        fun h => h23 (congrArg Prod.snd h),
        fun h => h1_ne_neg1 (congrArg Prod.fst h),
        fun h => h24 (congrArg Prod.snd h),
        fun h => h1_ne_neg1 (congrArg Prod.fst h)⟩
    have m2 : n2 ∉ ({p3, n3, p4, n4} : Finset (ZMod m × ZMod n)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h => h1_ne_neg1 (congrArg Prod.fst h).symm,
        fun h => h23 (neg_injective (congrArg Prod.snd h)),
        fun h => h1_ne_neg1 (congrArg Prod.fst h).symm,
        fun h => h24 (neg_injective (congrArg Prod.snd h))⟩
    have m3 : p3 ∉ ({n3, p4, n4} : Finset (ZMod m × ZMod n)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h => h1_ne_neg1 (congrArg Prod.fst h),
        fun h => h34 (congrArg Prod.snd h),
        fun h => h1_ne_neg1 (congrArg Prod.fst h)⟩
    have m4 : n3 ∉ ({p4, n4} : Finset (ZMod m × ZMod n)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h => h1_ne_neg1 (congrArg Prod.fst h).symm,
        fun h => h34 (neg_injective (congrArg Prod.snd h))⟩
    have m5 : p4 ∉ ({n4} : Finset (ZMod m × ZMod n)) := by
      simp only [Finset.mem_singleton]
      exact fun h => h1_ne_neg1 (congrArg Prod.fst h)
    dsimp [S]
    rw [Finset.card_insert_of_notMem m1, Finset.card_insert_of_notMem m2,
      Finset.card_insert_of_notMem m3, Finset.card_insert_of_notMem m4,
      Finset.card_insert_of_notMem m5, Finset.card_singleton]
  have h0_not_S : ((0 : ZMod m × ZMod n)) ∉ S := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h => h10m (congrArg Prod.fst h).symm,
      fun h => h10m (neg_eq_zero.mp (congrArg Prod.fst h).symm),
      fun h => h10m (congrArg Prod.fst h).symm,
      fun h => h10m (neg_eq_zero.mp (congrArg Prod.fst h).symm),
      fun h => h10m (congrArg Prod.fst h).symm,
      fun h => h10m (neg_eq_zero.mp (congrArg Prod.fst h).symm)⟩
  have hsymm_S : ∀ s ∈ S, -s ∈ S := by
    intro s hs
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs ⊢
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · right; left; rfl
    · left; ext <;> simp [n2, p2]
    · right; right; right; left; rfl
    · right; right; left; ext <;> simp [n3, p3]
    · right; right; right; right; right; rfl
    · right; right; right; right; left; ext <;> simp [n4, p4]
  have hclos_S : AddSubgroup.closure (S : Set (ZMod m × ZMod n)) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, z⟩ _
    let H := AddSubgroup.closure (S : Set (ZMod m × ZMod n))
    have hp2 : p2 ∈ H := AddSubgroup.subset_closure (by simp [S])
    have hp3 : p3 ∈ H := AddSubgroup.subset_closure (by simp [S])
    have he2 : ((0 : ZMod m), (1 : ZMod n)) ∈ H := by
      have hsub := H.sub_mem hp3 hp2
      convert hsub using 1
      exact Prod.ext (by change 0 = (1 : ZMod m) - 1; ring) (by change 1 = (3 : ZMod n) - 2; ring)
    have he1 : ((1 : ZMod m), (0 : ZMod n)) ∈ H := by
      have hsub := H.sub_mem hp2 (H.nsmul_mem he2 2)
      convert hsub using 1
      refine Prod.ext ?_ ?_
      · change 1 = (1 : ZMod m) - 2 • (0 : ZMod m); simp
      · change 0 = (2 : ZMod n) - 2 • (1 : ZMod n); rw [nsmul_eq_mul]; ring
    have hcomb := H.add_mem (H.nsmul_mem he1 x.val) (H.nsmul_mem he2 z.val)
    convert hcomb using 1
    refine Prod.ext ?_ ?_
    · change x = x.val • (1 : ZMod m) + z.val • (0 : ZMod m)
      rw [smul_zero, add_zero, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    · change z = x.val • (0 : ZMod n) + z.val • (1 : ZMod n)
      rw [smul_zero, zero_add, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  have hhd_cay : HamDecomp.HasHamiltonDecomp
      (SimpleGraph.addCayley (S : Set (ZMod m × ZMod n))) 3 := by
    rcases Nat.even_or_odd (Fintype.card (ZMod m × ZMod n)) with hev | hodd
    · exact Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder
        (ZMod m × ZMod n) S hev ⟨by omega, h0_not_S, hsymm_S, hS_card, hclos_S⟩
    · exact Conjectures.AbelianCayleyHamilton.SixRegularOddOrder
        (ZMod m × ZMod n) S hodd ⟨by omega, h0_not_S, hsymm_S, hS_card, hclos_S⟩
  have heqG : shiftGraph m n 2 ⊔ shiftGraph m n 3 ⊔ shiftGraph m n 4 =
      SimpleGraph.addCayley (S : Set (ZMod m × ZMod n)) := by
    ext p q
    rcases p with ⟨x1, z1⟩
    rcases q with ⟨x2, z2⟩
    rw [sup_adj, sup_adj, SimpleGraph.addCayley_adj]
    simp only [S, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    dsimp [shiftGraph, p2, n2, p3, n3, p4, n4]
    simp only [Prod.mk.injEq]
    constructor
    · rintro ((⟨hne, ⟨hx, hz⟩ | ⟨hx, hz⟩⟩ | ⟨hne, ⟨hx, hz⟩ | ⟨hx, hz⟩⟩) |
        ⟨hne, ⟨hx, hz⟩ | ⟨hx, hz⟩⟩)
      · exact ⟨hne, Or.inl (Or.inl ⟨by linear_combination hx, by linear_combination hz⟩)⟩
      · exact ⟨hne, Or.inl (Or.inr (Or.inl ⟨by linear_combination -hx, by linear_combination -hz⟩))⟩
      · exact ⟨hne, Or.inl (Or.inr (Or.inr (Or.inl ⟨by linear_combination hx, by linear_combination hz⟩)))⟩
      · exact ⟨hne, Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linear_combination -hx, by linear_combination -hz⟩))))⟩
      · exact ⟨hne, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linear_combination hx, by linear_combination hz⟩)))))⟩
      · exact ⟨hne, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by linear_combination -hx, by linear_combination -hz⟩)))))⟩
    · rintro ⟨hne, (⟨hf, hs⟩ | ⟨hf, hs⟩ | ⟨hf, hs⟩ | ⟨hf, hs⟩ | ⟨hf, hs⟩ | ⟨hf, hs⟩) |
        (⟨hf, hs⟩ | ⟨hf, hs⟩ | ⟨hf, hs⟩ | ⟨hf, hs⟩ | ⟨hf, hs⟩ | ⟨hf, hs⟩)⟩
      · left; left; exact ⟨hne, Or.inl ⟨by linear_combination hf, by linear_combination hs⟩⟩
      · left; left; exact ⟨hne, Or.inr ⟨by linear_combination -hf, by linear_combination -hs⟩⟩
      · left; right; exact ⟨hne, Or.inl ⟨by linear_combination hf, by linear_combination hs⟩⟩
      · left; right; exact ⟨hne, Or.inr ⟨by linear_combination -hf, by linear_combination -hs⟩⟩
      · right; exact ⟨hne, Or.inl ⟨by linear_combination hf, by linear_combination hs⟩⟩
      · right; exact ⟨hne, Or.inr ⟨by linear_combination -hf, by linear_combination -hs⟩⟩
      · left; left; exact ⟨hne, Or.inr ⟨by linear_combination hf, by linear_combination hs⟩⟩
      · left; left; exact ⟨hne, Or.inl ⟨by linear_combination -hf, by linear_combination -hs⟩⟩
      · left; right; exact ⟨hne, Or.inr ⟨by linear_combination hf, by linear_combination hs⟩⟩
      · left; right; exact ⟨hne, Or.inl ⟨by linear_combination -hf, by linear_combination -hs⟩⟩
      · right; exact ⟨hne, Or.inr ⟨by linear_combination hf, by linear_combination hs⟩⟩
      · right; exact ⟨hne, Or.inl ⟨by linear_combination -hf, by linear_combination -hs⟩⟩
  rwa [heqG]

def remShiftsGraph (m n : ℕ) : SimpleGraph (ZMod m × ZMod n) where
  Adj p q := ∃ c : ZMod n, c ≠ 0 ∧ c ≠ 1 ∧ (shiftGraph m n c).Adj p q
  symm := ⟨fun _ _ ⟨c, hc0, hc1, h⟩ => ⟨c, hc0, hc1, (shiftGraph m n c).adj_symm h⟩⟩
  loopless := ⟨fun _ ⟨c, _, _, h⟩ => (shiftGraph m n c).irrefl h⟩

set_option maxHeartbeats 800000 in
lemma rem_shifts_decomp {m n : ℕ} (hm : 3 ≤ m) (hn : 4 ≤ n) :
    HamDecomp.HasHamiltonDecomp (remShiftsGraph m n) (n - 2) := by
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨by omega⟩
  have hval_ge2_iff : ∀ c : ZMod n, (c ≠ 0 ∧ c ≠ 1) ↔ 2 ≤ c.val := by
    intro c
    constructor
    · rintro ⟨hc0, hc1⟩
      have hne0 : c.val ≠ 0 := fun h => hc0 (ZMod.val_injective n (h.trans ZMod.val_zero.symm))
      have hne1 : c.val ≠ 1 := fun h => hc1 (ZMod.val_injective n (h.trans (ZMod.val_one n).symm))
      omega
    · intro h2
      refine ⟨fun h => by rw [h, ZMod.val_zero] at h2; omega,
        fun h => by rw [h, ZMod.val_one n] at h2; omega⟩
  rcases Nat.even_or_odd n with ⟨q, hq_eq⟩ | ⟨q, hq_eq⟩
  · -- Even n = q + q = 2 * q (q >= 2)
    have hq2 : 2 ≤ q := by omega
    let P : Fin (q - 1) → SimpleGraph (ZMod m × ZMod n) := fun i =>
      shiftGraph m n ((2 * i.val + 2 : ℕ) : ZMod n) ⊔
      shiftGraph m n ((2 * i.val + 3 : ℕ) : ZMod n)
    have hP_hd : ∀ i : Fin (q - 1), HamDecomp.HasHamiltonDecomp (P i) 2 := by
      intro i
      have h1 : (((2 * i.val + 3 : ℕ) : ZMod n)) = ((2 * i.val + 2 : ℕ) : ZMod n) + 1 := by
        push_cast; ring
      dsimp [P]; rw [h1]
      exact consec_shift_pair_decomp hm hn _
    have hcov : ∀ p1 p2, (remShiftsGraph m n).Adj p1 p2 ↔ ∃ i, (P i).Adj p1 p2 := by
      intro p1 p2
      dsimp [remShiftsGraph, P]
      constructor
      · rintro ⟨c, hc0, hc1, hadj⟩
        have hc2 : 2 ≤ c.val := (hval_ge2_iff c).mp ⟨hc0, hc1⟩
        have hclt : c.val < n := c.val_lt
        let i : Fin (q - 1) := ⟨(c.val - 2) / 2, by omega⟩
        refine ⟨i, ?_⟩
        rw [sup_adj]
        by_cases hpar : (c.val - 2) % 2 = 0
        · left
          have hceq : c = ((2 * i.val + 2 : ℕ) : ZMod n) := by
            apply ZMod.val_injective n
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by dsimp [i]; omega)]
            dsimp [i]; omega
          rwa [← hceq]
        · right
          have hceq : c = ((2 * i.val + 3 : ℕ) : ZMod n) := by
            apply ZMod.val_injective n
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by dsimp [i]; omega)]
            dsimp [i]; omega
          rwa [← hceq]
      · rintro ⟨i, hi⟩
        rw [sup_adj] at hi
        rcases hi with h | h
        · have hv : (((2 * i.val + 2 : ℕ) : ZMod n)).val = 2 * i.val + 2 := by
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
          have hc_ok := (hval_ge2_iff ((2 * i.val + 2 : ℕ) : ZMod n)).mpr (by omega)
          exact ⟨_, hc_ok.1, hc_ok.2, h⟩
        · have hv : (((2 * i.val + 3 : ℕ) : ZMod n)).val = 2 * i.val + 3 := by
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
          have hc_ok := (hval_ge2_iff ((2 * i.val + 3 : ℕ) : ZMod n)).mpr (by omega)
          exact ⟨_, hc_ok.1, hc_ok.2, h⟩
    have hdis : ∀ i j, i ≠ j → ∀ p1 p2, (P i).Adj p1 p2 → ¬ (P j).Adj p1 p2 := by
      intro i j hij p1 p2 hi hj
      have hij_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
      dsimp [P] at hi hj
      rw [sup_adj] at hi hj
      have hne_cast : ∀ a b : ℕ, a < n → b < n → a ≠ b → ((a : ZMod n)) ≠ ((b : ZMod n)) := by
        intro a b ha hb hab h
        have hv := congrArg ZMod.val h
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv
        exact hab hv
      rcases hi with hi | hi <;> rcases hj with hj | hj
      · exact shiftGraph_disjoint hm (hne_cast _ _ (by omega) (by omega) (by omega)) p1 p2 hi hj
      · exact shiftGraph_disjoint hm (hne_cast _ _ (by omega) (by omega) (by omega)) p1 p2 hi hj
      · exact shiftGraph_disjoint hm (hne_cast _ _ (by omega) (by omega) (by omega)) p1 p2 hi hj
      · exact shiftGraph_disjoint hm (hne_cast _ _ (by omega) (by omega) (by omega)) p1 p2 hi hj
    have hsup := hd_fin_sup P (fun _ => 2) hcov hdis hP_hd
    have hsum : (∑ _ : Fin (q - 1), 2) = n - 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; omega
    rwa [hsum] at hsup
  · -- Odd n = 2 * q + 1 (q >= 2, n >= 5)
    have hn5 : 5 ≤ n := by omega
    have hq2 : 2 ≤ q := by omega
    let G_trip := shiftGraph m n 2 ⊔ shiftGraph m n 3 ⊔ shiftGraph m n 4
    have hhd_trip : HamDecomp.HasHamiltonDecomp G_trip 3 := triple_shift_decomp hm hn5
    let G_rest : SimpleGraph (ZMod m × ZMod n) :=
      { Adj := fun p1 p2 => ∃ c : ZMod n, 5 ≤ c.val ∧ (shiftGraph m n c).Adj p1 p2
        symm := ⟨fun _ _ ⟨c, hc, h⟩ => ⟨c, hc, (shiftGraph m n c).adj_symm h⟩⟩
        loopless := ⟨fun _ ⟨c, _, h⟩ => (shiftGraph m n c).irrefl h⟩ }
    let P : Fin (q - 2) → SimpleGraph (ZMod m × ZMod n) := fun i =>
      shiftGraph m n ((2 * i.val + 5 : ℕ) : ZMod n) ⊔
      shiftGraph m n ((2 * i.val + 6 : ℕ) : ZMod n)
    have hP_hd : ∀ i : Fin (q - 2), HamDecomp.HasHamiltonDecomp (P i) 2 := by
      intro i
      have h1 : (((2 * i.val + 6 : ℕ) : ZMod n)) = ((2 * i.val + 5 : ℕ) : ZMod n) + 1 := by
        push_cast; ring
      dsimp [P]; rw [h1]
      exact consec_shift_pair_decomp hm hn _
    have hne_cast : ∀ a b : ℕ, a < n → b < n → a ≠ b → ((a : ZMod n)) ≠ ((b : ZMod n)) := by
      intro a b ha hb hab h
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv
      exact hab hv
    have hcov_rest : ∀ p1 p2, G_rest.Adj p1 p2 ↔ ∃ i, (P i).Adj p1 p2 := by
      intro p1 p2
      dsimp [G_rest, P]
      constructor
      · rintro ⟨c, hc5, hadj⟩
        have hclt : c.val < n := c.val_lt
        let i : Fin (q - 2) := ⟨(c.val - 5) / 2, by omega⟩
        refine ⟨i, ?_⟩
        rw [sup_adj]
        by_cases hpar : (c.val - 5) % 2 = 0
        · left
          have hceq : c = ((2 * i.val + 5 : ℕ) : ZMod n) := by
            apply ZMod.val_injective n
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by dsimp [i]; omega)]
            dsimp [i]; omega
          rwa [← hceq]
        · right
          have hceq : c = ((2 * i.val + 6 : ℕ) : ZMod n) := by
            apply ZMod.val_injective n
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by dsimp [i]; omega)]
            dsimp [i]; omega
          rwa [← hceq]
      · rintro ⟨i, hi⟩
        rw [sup_adj] at hi
        rcases hi with h | h
        · refine ⟨((2 * i.val + 5 : ℕ) : ZMod n), ?_, h⟩
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega
        · refine ⟨((2 * i.val + 6 : ℕ) : ZMod n), ?_, h⟩
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega
    have hdis_rest : ∀ i j, i ≠ j → ∀ p1 p2, (P i).Adj p1 p2 → ¬ (P j).Adj p1 p2 := by
      intro i j hij p1 p2 hi hj
      have hij_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
      dsimp [P] at hi hj; rw [sup_adj] at hi hj
      rcases hi with hi | hi <;> rcases hj with hj | hj
      · exact shiftGraph_disjoint hm (hne_cast _ _ (by omega) (by omega) (by omega)) p1 p2 hi hj
      · exact shiftGraph_disjoint hm (hne_cast _ _ (by omega) (by omega) (by omega)) p1 p2 hi hj
      · exact shiftGraph_disjoint hm (hne_cast _ _ (by omega) (by omega) (by omega)) p1 p2 hi hj
      · exact shiftGraph_disjoint hm (hne_cast _ _ (by omega) (by omega) (by omega)) p1 p2 hi hj
    have hhd_rest := hd_fin_sup P (fun _ => 2) hcov_rest hdis_rest hP_hd
    have hv2 : ((2 : ZMod n)).val = 2 := by
      change (((2 : ℕ) : ZMod n)).val = 2; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have hv3 : ((3 : ZMod n)).val = 3 := by
      change (((3 : ℕ) : ZMod n)).val = 3; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have hv4 : ((4 : ZMod n)).val = 4 := by
      change (((4 : ℕ) : ZMod n)).val = 4; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have hdis_tr : ∀ p1 p2, G_trip.Adj p1 p2 → ¬ G_rest.Adj p1 p2 := by
      rintro p1 p2 ((h | h) | h) ⟨c, hc5, hc⟩
      · exact shiftGraph_disjoint hm (fun heq => by rw [← heq, hv2] at hc5; omega) p1 p2 h hc
      · exact shiftGraph_disjoint hm (fun heq => by rw [← heq, hv3] at hc5; omega) p1 p2 h hc
      · exact shiftGraph_disjoint hm (fun heq => by rw [← heq, hv4] at hc5; omega) p1 p2 h hc
    have heq_rem : remShiftsGraph m n = G_trip ⊔ G_rest := by
      ext p1 p2
      rw [sup_adj]
      dsimp [remShiftsGraph, G_trip, G_rest]
      rw [sup_adj, sup_adj]
      constructor
      · rintro ⟨c, hc0, hc1, hadj⟩
        have hc2 : 2 ≤ c.val := (hval_ge2_iff c).mp ⟨hc0, hc1⟩
        by_cases hc4 : c.val ≤ 4
        · left
          have hcases : c.val = 2 ∨ c.val = 3 ∨ c.val = 4 := by omega
          rcases hcases with h2 | h3 | h4
          · left; left
            have : c = 2 := ZMod.val_injective n (h2.trans hv2.symm)
            rwa [← this]
          · left; right
            have : c = 3 := ZMod.val_injective n (h3.trans hv3.symm)
            rwa [← this]
          · right
            have : c = 4 := ZMod.val_injective n (h4.trans hv4.symm)
            rwa [← this]
        · right; exact ⟨c, by omega, hadj⟩
      · rintro (((h | h) | h) | ⟨c, hc5, h⟩)
        · exact ⟨2, ((hval_ge2_iff 2).mpr (by rw [hv2])).1,
            ((hval_ge2_iff 2).mpr (by rw [hv2])).2, h⟩
        · exact ⟨3, ((hval_ge2_iff 3).mpr (by rw [hv3]; omega)).1,
            ((hval_ge2_iff 3).mpr (by rw [hv3]; omega)).2, h⟩
        · exact ⟨4, ((hval_ge2_iff 4).mpr (by rw [hv4]; omega)).1,
            ((hval_ge2_iff 4).mpr (by rw [hv4]; omega)).2, h⟩
        · exact ⟨c, ((hval_ge2_iff c).mpr (by omega)).1,
            ((hval_ge2_iff c).mpr (by omega)).2, h⟩
    rw [heq_rem]
    have hcomb := hd_combine hdis_tr hhd_trip hhd_rest
    have hsum : 3 + (∑ _ : Fin (q - 2), 2) = n - 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; omega
    rwa [hsum] at hcomb

/-! #### Assembly of Lemma B and Part 1 -/

set_option maxHeartbeats 800000 in
lemma lemma_B {m : ℕ} (hm : 3 ≤ m)
    {V₂ : Type} [Fintype V₂] [DecidableEq V₂]
    {G₂ : SimpleGraph V₂} {s : ℕ} (hs : 1 ≤ s)
    (hhd₂ : HamDecomp.HasHamiltonDecomp G₂ s) :
    HamDecomp.HasHamiltonDecomp (lexProd (cycZMod m) G₂) (Fintype.card V₂ + s) := by
  have : NeZero m := ⟨by omega⟩
  have h2s : 2 * s + 1 ≤ Fintype.card V₂ := two_mul_add_one_le_card hs hhd₂
  by_cases hn3 : Fintype.card V₂ = 3
  · have hs1 : s = 1 := by omega
    subst hs1
    obtain ⟨_, P, hisoP, hcovP, _⟩ := decomp_into_cycles (le_rfl : 1 ≤ 1) hhd₂
    obtain ⟨e0⟩ := hisoP ⟨0, by omega⟩
    have hP0 : P ⟨0, by omega⟩ = G₂ := by
      ext u v
      rw [hcovP]
      refine ⟨fun h => ⟨⟨0, by omega⟩, h⟩, fun ⟨i, hi⟩ => ?_⟩
      have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by omega)
      rwa [← hi0]
    rw [hP0] at e0
    -- Cast cycZMod (Fintype.card V₂) to cycZMod 3 via hn3
    have e3 : cycZMod 3 ≃g G₂ := hn3 ▸ e0
    have h4 := lemma_B_card3 hm
    have h4' := hd_of_iso (lexProdCongrIso Iso.refl e3) h4
    rwa [show Fintype.card V₂ + 1 = 4 by omega]
  · have hn4 : 4 ≤ Fintype.card V₂ := by omega
    let n := Fintype.card V₂
    have : NeZero m := ⟨by omega⟩
    have : NeZero n := ⟨by omega⟩
    have h10m : (1 : ZMod m) ≠ 0 := zmod_one_ne_zero (by omega)
    have h20m : (2 : ZMod m) ≠ 0 := zmod_two_ne_zero hm
    have h10n : (1 : ZMod n) ≠ 0 := zmod_one_ne_zero (by omega)
    obtain ⟨π_raw, hcyc_raw, hadj_raw, hdis_raw, hcov_raw⟩ :=
      (HamDecomp.perm_iff G₂ s (by omega)).mp hhd₂
    obtain ⟨φ, y, hy_inj, hy_edge_raw⟩ := linear_forest_ordering hn4 h2s hcyc_raw
    -- Transport G₂ along φ.symm : V₂ ≃ ZMod n to G2z on ZMod n
    let G2z : SimpleGraph (ZMod n) := G₂.comap φ
    let isoG2 : G2z ≃g G₂ :=
      { toEquiv := φ
        map_rel_iff' := by intro _ _; rfl }
    have : Nonempty V₂ := Fintype.card_pos_iff.mp (by omega)
    -- Unpack explicit transported permutations πz := φ.symm.permCongr (π_raw r)
    let πz : Fin s → Perm (ZMod n) := fun r => φ.symm.permCongr (π_raw r)
    have hπz_apply : ∀ r z, φ (πz r z) = π_raw r (φ z) := fun r z => by dsimp [πz]; simp
    have hπz_inv_apply : ∀ r z, φ ((πz r)⁻¹ z) = (π_raw r)⁻¹ (φ z) := fun r z => by
      apply (π_raw r).injective
      rw [← hπz_apply]
      simp
    have hcyc_z : ∀ r, (πz r).IsCycleOn Set.univ := by
      intro r
      obtain ⟨v0⟩ := ‹Nonempty V₂›
      apply HamDecomp.all_cycle (πz r) (φ.symm v0)
      intro z
      obtain ⟨k, hk⟩ := (hcyc_raw r).2 (Set.mem_univ v0) (Set.mem_univ (φ z))
      refine ⟨k, ?_⟩
      have hπz_symm : ∀ w, πz r (φ.symm w) = φ.symm (π_raw r w) := fun w => by dsimp [πz]; simp
      have hπz_inv_symm : ∀ w, (πz r)⁻¹ (φ.symm w) = φ.symm ((π_raw r)⁻¹ w) := fun w => by
        apply (πz r).injective; simp [hπz_symm]
      have hpow : ∀ (t : ℤ) (w : V₂),
          ((πz r) ^ t) (φ.symm w) = φ.symm (((π_raw r) ^ t) w) := by
        intro t
        induction t using Int.induction_on with
        | zero => intro w; simp
        | succ d ih =>
          intro w; rw [zpow_add_one, zpow_add_one, Perm.mul_apply, Perm.mul_apply, hπz_symm, ih]
        | pred d ih =>
          intro w
          rw [zpow_sub_one, zpow_sub_one, Perm.mul_apply, Perm.mul_apply, hπz_inv_symm, ih]
      rw [hpow k v0, hk, φ.symm_apply_apply]
    have hadj_z : ∀ r z, G2z.Adj z (πz r z) := by
      intro r z; change G₂.Adj (φ z) (φ (πz r z)); rw [hπz_apply]; exact hadj_raw r (φ z)
    have hdis_z : ∀ r1 r2, r1 ≠ r2 → ∀ z, πz r2 z ≠ πz r1 z ∧ πz r2 z ≠ (πz r1)⁻¹ z := by
      intro r1 r2 hne z
      obtain ⟨h1, h2⟩ := hdis_raw r1 r2 hne (φ z)
      refine ⟨fun h => h1 ?_, fun h => h2 ?_⟩
      · have := congrArg φ h; rwa [hπz_apply, hπz_apply] at this
      · have := congrArg φ h; rwa [hπz_apply, hπz_inv_apply] at this
    have hcov_z : ∀ e ∈ G2z.edgeSet, ∃ r z, e = s(z, πz r z) := by
      intro ed hed
      induction ed using Sym2.inductionOn with
      | _ z1 z2 =>
        have hadjG : G₂.Adj (φ z1) (φ z2) := G2z.mem_edgeSet.mp hed
        obtain ⟨r, u, hu⟩ := hcov_raw s(φ z1, φ z2) (G₂.mem_edgeSet.mpr hadjG)
        refine ⟨r, φ.symm u, ?_⟩
        rcases Sym2.eq_iff.mp hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hz1 : z1 = φ.symm u := by simpa using congrArg φ.symm h1
          have hz2 : z2 = πz r (φ.symm u) := by
            apply φ.injective; rw [hπz_apply, φ.apply_symm_apply, h2]
          rw [hz1, hz2]
        · have hz2 : z2 = φ.symm u := by simpa using congrArg φ.symm h2
          have hz1 : z1 = πz r (φ.symm u) := by
            apply φ.injective; rw [hπz_apply, φ.apply_symm_apply, h1]
          rw [hz1, hz2, Sym2.eq_swap]
    have hy_edge_z : ∀ r : Fin s, edgeOf (πz r) (y r) (y r + 1) := by
      intro r
      rcases hy_edge_raw r with h | h
      · left; apply φ.injective; rw [hπz_apply]; exact h
      · right; apply φ.injective; rw [hπz_inv_apply]; exact h
    let Y : Finset (ZMod n) := Finset.image y Finset.univ
    have hY_adj : ∀ z ∈ Y, G2z.Adj z (z + 1) := by
      intro z hz
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hz
      rcases hy_edge_z r with h | h
      · rw [h]; exact hadj_z r (y r)
      · have h' : πz r (y r + 1) = y r := by rw [h]; simp
        have hadj' := hadj_z r (y r + 1)
        rw [h'] at hadj'
        exact G2z.adj_symm hadj'
    have hhd_cat : HamDecomp.HasHamiltonDecomp (catGraph m n G2z Y) s :=
      caterpillar_decomp hm hn4 hs G2z πz hcyc_z hadj_z hdis_z hcov_z y hy_inj hy_edge_z
    have hhd_hs : HamDecomp.HasHamiltonDecomp (Hstar m n Y) 2 :=
      hstar_decomp hm hn4 Y
    have hhd_rem : HamDecomp.HasHamiltonDecomp (remShiftsGraph m n) (n - 2) :=
      rem_shifts_decomp hm hn4
    -- Disjointness 1: catGraph and Hstar
    have hdis1 : ∀ p q, (catGraph m n G2z Y).Adj p q → ¬ (Hstar m n Y).Adj p q := by
      rintro ⟨x1, z1⟩ ⟨x2, z2⟩ hcat hhs
      dsimp [catGraph] at hcat
      dsimp [Hstar] at hhs
      rcases hcat with ⟨rfl, _, hnoY⟩ | ⟨hne_x, z, hzY, ⟨hx, rfl, rfl⟩ | ⟨hx, rfl, rfl⟩⟩
      · rcases hhs.2 with ⟨_, ⟨hzY, hz⟩ | ⟨hzY, hz⟩⟩ |
          (⟨hx, _⟩ | ⟨hx, _⟩) | (⟨hx, _⟩ | ⟨hx, _⟩)
        · exact hnoY ⟨z1, hzY, Or.inl ⟨rfl, hz⟩⟩
        · exact hnoY ⟨z2, hzY, Or.inr ⟨rfl, hz⟩⟩
        · exact h10m (by linear_combination -hx)
        · exact h10m (by linear_combination -hx)
        · exact h10m (by linear_combination -hx)
        · exact h10m (by linear_combination -hx)
      · rcases hhs.2 with ⟨hx', _⟩ |
          (⟨_, hnotY, _⟩ | ⟨hx', hnotY, hz'⟩) |
          (⟨_, hz'⟩ | ⟨_, hz'⟩)
        · exact hne_x hx'
        · exact hnotY hzY
        · exact h20m (by linear_combination -hx - hx')
        · exact h10n (by linear_combination -hz')
        · exact h10n (by linear_combination -hz')
      · rcases hhs.2 with ⟨hx', _⟩ |
          (⟨hx', hnotY, _⟩ | ⟨_, hnotY, _⟩) |
          (⟨_, hz'⟩ | ⟨_, hz'⟩)
        · exact hne_x hx'
        · exact h20m (by linear_combination -hx - hx')
        · exact hnotY hzY
        · exact h10n (by linear_combination hz')
        · exact h10n (by linear_combination hz')
    have hhd_cat_hs := hd_combine hdis1 hhd_cat hhd_hs
    -- Disjointness 2: (catGraph ⊔ Hstar) and remShiftsGraph
    have hdis2 : ∀ p q, (catGraph m n G2z Y ⊔ Hstar m n Y).Adj p q →
        ¬ (remShiftsGraph m n).Adj p q := by
      rintro ⟨x1, z1⟩ ⟨x2, z2⟩ h12 ⟨c, hc0, hc1, _, ⟨hxc, hzc⟩ | ⟨hxc, hzc⟩⟩
      · rw [sup_adj] at h12
        rcases h12 with (⟨rfl, _⟩ | ⟨_, z, _, ⟨hx, rfl, rfl⟩ | ⟨hx, rfl, rfl⟩⟩) |
          ⟨_, ⟨rfl, _⟩ | (⟨hx, _, hz⟩ | ⟨hx, _, _⟩) | (⟨hx, hz⟩ | ⟨hx, _⟩)⟩
        · exact h10m (by linear_combination -hxc)
        · exact hc1 (add_left_cancel hzc.symm)
        · exact h20m (by linear_combination -hxc - hx)
        · exact h10m (by linear_combination -hxc)
        · exact hc1 (add_left_cancel (hzc.symm.trans hz))
        · exact h20m (by linear_combination -hxc - hx)
        · exact hc0 (by linear_combination -(hz.trans hzc))
        · exact h20m (by linear_combination -hxc - hx)
      · rw [sup_adj] at h12
        rcases h12 with (⟨rfl, _⟩ | ⟨_, z, _, ⟨hx, rfl, rfl⟩ | ⟨hx, rfl, rfl⟩⟩) |
          ⟨_, ⟨rfl, _⟩ | (⟨hx, _, _⟩ | ⟨hx, _, hz⟩) | (⟨hx, _⟩ | ⟨hx, hz⟩)⟩
        · exact h10m (by linear_combination -hxc)
        · exact h20m (by linear_combination -hxc - hx)
        · exact hc1 (add_left_cancel hzc.symm)
        · exact h10m (by linear_combination -hxc)
        · exact h20m (by linear_combination -hxc - hx)
        · exact hc1 (add_left_cancel (hzc.symm.trans hz))
        · exact h20m (by linear_combination -hxc - hx)
        · exact hc0 (by linear_combination hz - hzc)
    have hhd_all := hd_combine hdis2 hhd_cat_hs hhd_rem
    -- Equality with lexProd (cycZMod m) G2z
    have heq_lex : lexProd (cycZMod m) G2z =
        (catGraph m n G2z Y ⊔ Hstar m n Y) ⊔ remShiftsGraph m n := by
      ext p q
      rcases p with ⟨x1, z1⟩
      rcases q with ⟨x2, z2⟩
      rw [sup_adj, sup_adj, lexProd_adj, cycZMod_adj hm]
      dsimp [catGraph, Hstar, remShiftsGraph, shiftGraph]
      constructor
      · rintro ((hx | hx) | ⟨rfl, hadj2⟩)
        · have hne_p : ((x1, z1) : ZMod m × ZMod n) ≠ (x2, z2) := fun h => by
            have hf : x1 = x2 := congrArg Prod.fst h
            rw [hf] at hx; exact h10m (by linear_combination -hx)
          let c : ZMod n := z2 - z1
          have hzc : z2 = z1 + c := by dsimp [c]; ring
          by_cases hc0 : c = 0
          · left; right
            refine ⟨hne_p, Or.inr (Or.inr (Or.inl ⟨hx, ?_⟩))⟩
            rw [hc0, add_zero] at hzc; exact hzc.symm
          · by_cases hc1 : c = 1
            · rw [hc1] at hzc
              by_cases hzY : z1 ∈ Y
              · left; left
                exact Or.inr ⟨fun h => by rw [h] at hx; exact h10m (by linear_combination -hx),
                  z1, hzY, Or.inl ⟨hx, rfl, hzc⟩⟩
              · left; right
                exact ⟨hne_p, Or.inr (Or.inl (Or.inl ⟨hx, hzY, hzc⟩))⟩
            · right
              exact ⟨c, hc0, hc1, hne_p, Or.inl ⟨hx, hzc⟩⟩
        · have hne_p : ((x1, z1) : ZMod m × ZMod n) ≠ (x2, z2) := fun h => by
            have hf : x1 = x2 := congrArg Prod.fst h
            rw [hf] at hx; exact h10m (by linear_combination -hx)
          let c : ZMod n := z1 - z2
          have hzc : z1 = z2 + c := by dsimp [c]; ring
          by_cases hc0 : c = 0
          · left; right
            refine ⟨hne_p, Or.inr (Or.inr (Or.inr ⟨hx, ?_⟩))⟩
            rw [hc0, add_zero] at hzc; exact hzc
          · by_cases hc1 : c = 1
            · rw [hc1] at hzc
              by_cases hzY : z2 ∈ Y
              · left; left
                exact Or.inr ⟨fun h => by rw [h] at hx; exact h10m (by linear_combination -hx),
                  z2, hzY, Or.inr ⟨hx, rfl, hzc⟩⟩
              · left; right
                exact ⟨hne_p, Or.inr (Or.inl (Or.inr ⟨hx, hzY, hzc⟩))⟩
            · right
              exact ⟨c, hc0, hc1, hne_p, Or.inr ⟨hx, hzc⟩⟩
        · by_cases hexY : ∃ z ∈ Y, (z1 = z ∧ z2 = z + 1) ∨ (z2 = z ∧ z1 = z + 1)
          · left; right
            refine ⟨fun h => ?_, Or.inl ⟨rfl, ?_⟩⟩
            · have hz_eq : z1 = z2 := congrArg Prod.snd h
              rw [hz_eq] at hadj2; exact G2z.irrefl hadj2
            · obtain ⟨z, hzY, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hexY
              · exact Or.inl ⟨hzY, rfl⟩
              · exact Or.inr ⟨hzY, rfl⟩
          · left; left; exact Or.inl ⟨rfl, hadj2, hexY⟩
      · rintro (((⟨rfl, hadj2, _⟩ | ⟨_, _, _, ⟨hx, _⟩ | ⟨hx, _⟩⟩) |
            ⟨_, ⟨rfl, ⟨hzY, rfl⟩ | ⟨hzY, rfl⟩⟩ |
              (⟨hx, _⟩ | ⟨hx, _⟩) | (⟨hx, _⟩ | ⟨hx, _⟩)⟩) |
            ⟨c, _, _, _, ⟨hx, _⟩ | ⟨hx, _⟩⟩)
        · exact Or.inr ⟨rfl, hadj2⟩
        · exact Or.inl (Or.inl hx)
        · exact Or.inl (Or.inr hx)
        · exact Or.inr ⟨rfl, hY_adj z1 hzY⟩
        · exact Or.inr ⟨rfl, G2z.adj_symm (hY_adj z2 hzY)⟩
        · exact Or.inl (Or.inl hx)
        · exact Or.inl (Or.inr hx)
        · exact Or.inl (Or.inl hx)
        · exact Or.inl (Or.inr hx)
        · exact Or.inl (Or.inl hx)
        · exact Or.inl (Or.inr hx)
    rw [← heq_lex] at hhd_all
    have hcnt : s + 2 + (n - 2) = Fintype.card V₂ + s := by dsimp [n]; omega
    rw [hcnt] at hhd_all
    exact hd_of_iso (lexProdCongrIso Iso.refl isoG2) hhd_all

theorem part1_lexProd (V₁ V₂ : Type) [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (r s : ℕ)
    (hr : 1 ≤ r) (hn : 1 ≤ Fintype.card V₂)
    (hhd₁ : HamDecomp.HasHamiltonDecomp G₁ r)
    (hhd₂ : HamDecomp.HasHamiltonDecomp G₂ s) :
    HamDecomp.HasHamiltonDecomp (lexProd G₁ G₂) (r * Fintype.card V₂ + s) := by
  obtain ⟨hm, P, hisoP, hcovP, hdisP⟩ := decomp_into_cycles hr hhd₁
  have : NeZero (Fintype.card V₁) := ⟨by omega⟩
  by_cases hs0 : s = 0
  · subst hs0
    have hG2_bot : G₂ = ⊥ := (hd_zero_iff G₂).mp hhd₂
    subst hG2_bot
    let Q : Fin r → SimpleGraph (V₁ × V₂) := fun i => lexProd (P i) (⊥ : SimpleGraph V₂)
    have hQ_hd : ∀ i : Fin r, HamDecomp.HasHamiltonDecomp (Q i) (Fintype.card V₂) := by
      intro i
      obtain ⟨ei⟩ := hisoP i
      exact hd_of_iso (lexProdCongrIso ei Iso.refl) (lemma_A_empty_wreath hm V₂ hn)
    have hsup : HamDecomp.HasHamiltonDecomp (lexProd G₁ (⊥ : SimpleGraph V₂))
        (∑ _ : Fin r, Fintype.card V₂) := by
      refine hd_fin_sup Q (fun _ => Fintype.card V₂) ?_ ?_ hQ_hd
      · rintro ⟨a1, a2⟩ ⟨b1, b2⟩
        simp only [Q, lexProd_adj, bot_adj, and_false, or_false]
        exact hcovP a1 b1
      · intro i j hij ⟨a1, a2⟩ ⟨b1, b2⟩ hi hj
        simp only [Q, lexProd_adj, bot_adj, and_false, or_false] at hi hj
        exact hdisP i j hij a1 b1 hi hj
    have hsum : (∑ _ : Fin r, Fintype.card V₂) = r * Fintype.card V₂ + 0 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, add_zero]
    rwa [hsum] at hsup
  · have hs1 : 1 ≤ s := by omega
    let i0 : Fin r := ⟨0, by omega⟩
    let Q : Fin r → SimpleGraph (V₁ × V₂) := fun i =>
      if i = i0 then lexProd (P i) G₂ else lexProd (P i) (⊥ : SimpleGraph V₂)
    let k : Fin r → ℕ := fun i =>
      Fintype.card V₂ + if i = i0 then s else 0
    have hQ_hd : ∀ i : Fin r, HamDecomp.HasHamiltonDecomp (Q i) (k i) := by
      intro i
      obtain ⟨ei⟩ := hisoP i
      dsimp [Q, k]
      by_cases hi : i = i0
      · subst hi
        simp only [↓reduceIte]
        exact hd_of_iso (lexProdCongrIso ei Iso.refl) (lemma_B hm hs1 hhd₂)
      · simp only [hi, ↓reduceIte, add_zero]
        exact hd_of_iso (lexProdCongrIso ei Iso.refl) (lemma_A_empty_wreath hm V₂ hn)
    have hsup : HamDecomp.HasHamiltonDecomp (lexProd G₁ G₂) (∑ i : Fin r, k i) := by
      refine hd_fin_sup Q k ?_ ?_ hQ_hd
      · rintro ⟨a1, a2⟩ ⟨b1, b2⟩
        rw [lexProd_adj]
        constructor
        · rintro (h1 | ⟨rfl, h2⟩)
          · obtain ⟨i, hi⟩ := (hcovP a1 b1).mp h1
            refine ⟨i, ?_⟩
            dsimp [Q]
            split_ifs <;> exact Or.inl hi
          · refine ⟨i0, ?_⟩
            dsimp [Q]; exact Or.inr ⟨rfl, h2⟩
        · rintro ⟨i, hi⟩
          dsimp [Q] at hi
          by_cases hi0 : i = i0
          · simp only [hi0, ↓reduceIte, lexProd_adj] at hi
            rcases hi with h1 | ⟨heq, h2⟩
            · exact Or.inl ((hcovP a1 b1).mpr ⟨i0, h1⟩)
            · exact Or.inr ⟨heq, h2⟩
          · simp only [hi0, ↓reduceIte, lexProd_adj, bot_adj] at hi
            rcases hi with h1 | ⟨_, h2⟩
            · exact Or.inl ((hcovP a1 b1).mpr ⟨i, h1⟩)
            · exact False.elim h2
      · intro i j hij ⟨a1, a2⟩ ⟨b1, b2⟩ hi hj
        dsimp [Q] at hi hj
        have extract_or : ∀ idx,
            (if idx = i0 then lexProd (P idx) G₂ else lexProd (P idx) ⊥).Adj (a1, a2) (b1, b2) →
            (P idx).Adj a1 b1 ∨ (idx = i0 ∧ a1 = b1) := by
          intro idx h
          by_cases h0 : idx = i0
          · subst h0
            simp only [↓reduceIte, lexProd_adj] at h
            rcases h with h1 | ⟨heq, _⟩
            · exact Or.inl h1
            · exact Or.inr ⟨rfl, heq⟩
          · simp only [h0, ↓reduceIte, lexProd_adj, bot_adj] at h
            rcases h with h1 | ⟨_, h2⟩
            · exact Or.inl h1
            · exact False.elim h2
        rcases extract_or i hi with hi1 | ⟨hi0, hab⟩ <;>
          rcases extract_or j hj with hj1 | ⟨hj0, hab'⟩
        · exact hdisP i j hij a1 b1 hi1 hj1
        · subst hab'; exact (P i).irrefl hi1
        · subst hab; exact (P j).irrefl hj1
        · exact hij (hi0.trans hj0.symm)
    have hsum : (∑ i : Fin r, k i) = r * Fintype.card V₂ + s := by
      dsimp [k]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, Finset.sum_ite_eq' Finset.univ i0 (fun _ => s)]
      simp only [Finset.mem_univ, ↓reduceIte]
    rwa [hsum] at hsup

end LexEquipartiteProof
