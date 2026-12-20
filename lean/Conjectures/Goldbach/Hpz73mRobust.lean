import Mathlib

namespace Hpz73mRobustAux

private lemma pascal_sum (n e : ℕ) :
    (∑ k ∈ Finset.range (e + 1), Nat.choose (n + 1) k) =
    (∑ k ∈ Finset.range (e + 1), Nat.choose n k) + (∑ j ∈ Finset.range e, Nat.choose n j) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (f := fun k => Nat.choose n k) (e + 1),
        Finset.sum_range_succ (f := fun k => Nat.choose n k) e, Nat.choose_succ_succ]
    ring

private lemma branches_exact (n : ℕ) (g : Fin (n + 1) → (Fin (n + 1) → Bool) → Bool)
    (hg : ∀ i x y, (∀ j < i, x j = y j) → g i x = g i y) (k : ℕ) :
    let E := fun x : Fin (n + 1) → Bool => Finset.univ.filter fun i => x i ≠ g i x
    (Finset.univ.filter fun x => 0 ∉ E x ∧ (E x).card = k).card = Nat.choose n k ∧
    (Finset.univ.filter fun x => 0 ∈ E x ∧ (E x).card = k + 1).card = Nat.choose n k := by
  classical
  intro E
  have hE_inj : Function.Injective E := by
    intro x y hxy
    funext i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have hgi : g i x = g i y := hg i x y (fun j hj => ih j hj)
      have hmem : (i ∈ E x) ↔ (i ∈ E y) := by rw [hxy]
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, hgi] at hmem
      cases hx : x i <;> cases hy : y i <;> cases hgy : g i y <;> simp_all
  have hcard_eq : Fintype.card (Fin (n + 1) → Bool) = Fintype.card (Finset (Fin (n + 1))) := by
    simp
  have hE_bij : Function.Bijective E :=
    (Fintype.bijective_iff_injective_and_card E).mpr ⟨hE_inj, hcard_eq⟩
  let base : Finset (Fin (n + 1)) := Finset.univ.erase (0 : Fin (n + 1))
  have hbase_card : base.card = n := by simp [base]
  have hpc_card : (base.powersetCard k).card = Nat.choose n k := by
    rw [Finset.card_powersetCard, hbase_card]
  constructor
  · have himg : (Finset.univ.filter fun x => 0 ∉ E x ∧ (E x).card = k).image E =
        base.powersetCard k := by
      ext S
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_powersetCard, base]
      constructor
      · rintro ⟨x, ⟨h0, hcard⟩, rfl⟩
        refine ⟨fun i hi => Finset.mem_erase.mpr ⟨fun h => h0 (h ▸ hi), Finset.mem_univ i⟩, hcard⟩
      · rintro ⟨hsub, hcard⟩
        rcases hE_bij.2 S with ⟨x, rfl⟩
        exact ⟨x, ⟨fun h0 => (Finset.mem_erase.mp (hsub h0)).1 rfl, hcard⟩, rfl⟩
    rw [← hpc_card, ← himg, Finset.card_image_of_injective _ hE_inj]
  · have himg : (Finset.univ.filter fun x => 0 ∈ E x ∧ (E x).card = k + 1).image (fun x => (E x).erase 0) =
        base.powersetCard k := by
      ext T
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_powersetCard, base]
      constructor
      · rintro ⟨x, ⟨h0, hcard⟩, rfl⟩
        refine ⟨fun i hi => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1, Finset.mem_univ i⟩, ?_⟩
        rw [Finset.card_erase_of_mem h0, hcard]
        omega
      · rintro ⟨hsub, hcard⟩
        have h0T : (0 : Fin (n + 1)) ∉ T := fun h0 => (Finset.mem_erase.mp (hsub h0)).1 rfl
        rcases hE_bij.2 (insert 0 T) with ⟨x, hx⟩
        refine ⟨x, ⟨?_, ?_⟩, ?_⟩
        · rw [hx]; exact Finset.mem_insert_self 0 T
        · rw [hx, Finset.card_insert_of_notMem h0T, hcard]
        · rw [hx, Finset.erase_insert h0T]
    have hinj_on : Set.InjOn (fun x => (E x).erase 0)
        ((Finset.univ.filter fun x => 0 ∈ E x ∧ (E x).card = k + 1) : Set (Fin (n + 1) → Bool)) := by
      intro x hx y hy hxy
      dsimp only at hxy
      have hx0 : 0 ∈ E x := (Finset.mem_filter.mp hx).2.1
      have hy0 : 0 ∈ E y := (Finset.mem_filter.mp hy).2.1
      apply hE_inj
      rw [← Finset.insert_erase hx0, ← Finset.insert_erase hy0, hxy]
    rw [← hpc_card, ← himg, Finset.card_image_of_injOn hinj_on]

private lemma branches_le (n e : ℕ) (g : Fin (n + 1) → (Fin (n + 1) → Bool) → Bool)
    (hg : ∀ i x y, (∀ j < i, x j = y j) → g i x = g i y) :
    let E := fun x : Fin (n + 1) → Bool => Finset.univ.filter fun i => x i ≠ g i x
    (Finset.univ.filter fun x => 0 ∉ E x ∧ (E x).card ≤ e).card =
      (∑ k ∈ Finset.range (e + 1), Nat.choose n k) ∧
    (Finset.univ.filter fun x => 0 ∈ E x ∧ (E x).card ≤ e).card =
      (∑ j ∈ Finset.range e, Nat.choose n j) := by
  classical
  intro E
  constructor
  · have hfib := Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter fun x => 0 ∉ E x ∧ (E x).card ≤ e)
      (t := Finset.range (e + 1))
      (f := fun x => (E x).card)
      (fun x hx => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hx).2.2))
    rw [hfib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hfilt : ((Finset.univ.filter fun x => 0 ∉ E x ∧ (E x).card ≤ e).filter fun x => (E x).card = k) =
        (Finset.univ.filter fun x => 0 ∉ E x ∧ (E x).card = k) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨h0, _⟩, hcard⟩; exact ⟨h0, hcard⟩
      · rintro ⟨h0, hcard⟩; exact ⟨⟨h0, by omega⟩, hcard⟩
    rw [hfilt]
    exact (branches_exact n g hg k).1
  · have hfib := Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter fun x => 0 ∈ E x ∧ (E x).card ≤ e)
      (t := Finset.range e)
      (f := fun x => (E x).card - 1)
      (fun x hx => by
        have h0 : 0 ∈ E x := (Finset.mem_filter.mp hx).2.1
        have hle : (E x).card ≤ e := (Finset.mem_filter.mp hx).2.2
        have hpos : 0 < (E x).card := Finset.card_pos.mpr ⟨0, h0⟩
        dsimp only
        exact Finset.mem_range.mpr (by omega))
    rw [hfib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_lt : j < e := Finset.mem_range.mp hj
    have hfilt : ((Finset.univ.filter fun x => 0 ∈ E x ∧ (E x).card ≤ e).filter fun x => (E x).card - 1 = j) =
        (Finset.univ.filter fun x => 0 ∈ E x ∧ (E x).card = j + 1) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨h0, _⟩, hsub⟩
        have hpos : 0 < (E x).card := Finset.card_pos.mpr ⟨0, h0⟩
        exact ⟨h0, by omega⟩
      · rintro ⟨h0, hcard⟩
        exact ⟨⟨h0, by omega⟩, by omega⟩
    rw [hfilt]
    exact (branches_exact n g hg j).2

private lemma card_first_bit (n : ℕ) (b : Bool) :
    (Finset.univ.filter fun x : Fin (n + 1) → Bool => x 0 = b).card = 2 ^ n := by
  classical
  let consB : (Fin n → Bool) → Fin (n + 1) → Bool := fun y i => Fin.cases b y i
  have himg : (Finset.univ : Finset (Fin n → Bool)).image consB =
      Finset.univ.filter fun x : Fin (n + 1) → Bool => x 0 = b := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨y, rfl⟩
      simp [consB]
    · intro hx0
      refine ⟨fun j => x j.succ, ?_⟩
      funext i
      refine Fin.cases ?_ ?_ i
      · simp [consB, hx0]
      · intro j; simp [consB]
  have hinj : Function.Injective consB := by
    intro y₁ y₂ hy
    funext j
    have h := congr_fun hy j.succ
    simpa [consB] using h
  rw [← himg, Finset.card_image_of_injective _ hinj]
  simp

end Hpz73mRobustAux

theorem Conjectures.Goldbach.Hpz73mRobust : (by
  classical
  exact
    ∀ (n m e : ℕ) (U : Finset ℕ) (s t : ℕ → ℕ)
      (f : ℕ → Fin (n+1) → (Fin (n+1) → Bool) → Bool)
      (L : ℕ → (Fin (n+1) → Bool) → Finset ℕ),
      (∀ a i x y, (∀ j < i, x j = y j) → f a i x = f a i y) →
      (∀ u x, (L u x).card ≤ m) →
      let B := ∑ k ∈ Finset.range (e+1), Nat.choose (n+1) k
      let K := ((Finset.range (2^(n+1)*m+1)).filter fun z =>
        z*B + (z % 2)*Nat.choose n e ≤ 2^(n+1)*m).sup id
      let good := U.filter fun a => ∀ x, (Finset.univ.filter fun i => x i ≠ f a i x).card ≤ e →
        t a ∈ L (s a) x
      let W := fun u => (((U.image t).powerset).filter fun A => A.card ≤ K).sup
        (fun A => (U.filter fun a => s a = u ∧ t a ∈ A).card)
      good.card ≤ ∑ u ∈ U.image s, W u) := by
  classical
  intro n m e U s t f L hf hL B K good W
  have hpart : good.card = ∑ u ∈ U.image s, (good.filter fun a => s a = u).card := by
    refine Finset.card_eq_sum_card_fiberwise ?_
    intro a ha
    exact Finset.mem_image_of_mem s (Finset.mem_filter.mp ha).1
  rw [hpart]
  refine Finset.sum_le_sum fun u _ => ?_
  let Gu : Finset ℕ := good.filter fun a => s a = u
  let A : Finset ℕ := Gu.image t
  have hGu_le : Gu.card ≤ (U.filter fun a => s a = u ∧ t a ∈ A).card := by
    refine Finset.card_le_card fun a ha => ?_
    have ha_good : a ∈ good := (Finset.mem_filter.mp ha).1
    have ha_u : s a = u := (Finset.mem_filter.mp ha).2
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha_good).1, ha_u, Finset.mem_image_of_mem t ha⟩
  have hA_sub : A ⊆ U.image t := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩
    exact Finset.mem_image_of_mem t (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
  let P₀ : ℕ := ∑ k ∈ Finset.range (e + 1), Nat.choose n k
  let P₁ : ℕ := ∑ j ∈ Finset.range e, Nat.choose n j
  have hP₀_eq : P₀ = P₁ + Nat.choose n e := Finset.sum_range_succ (fun k => Nat.choose n k) e
  have hB_eq : B = P₀ + P₁ := Hpz73mRobustAux.pascal_sum n e
  have hB_pos : 1 ≤ B := by
    have h0 : 0 ∈ Finset.range (e + 1) := Finset.mem_range.mpr (Nat.succ_pos e)
    have hle : Nat.choose (n + 1) 0 ≤ B :=
      Finset.single_le_sum (f := fun k => Nat.choose (n + 1) k) (fun _ _ => Nat.zero_le _) h0
    simpa using hle
  let rep : ℕ → ℕ := fun y =>
    if h : ∃ a ∈ Gu, t a = y then Classical.choose h else 0
  have hrep_spec : ∀ y ∈ A, rep y ∈ Gu ∧ t (rep y) = y := by
    intro y hy
    have hex : ∃ a ∈ Gu, t a = y := Finset.mem_image.mp hy
    dsimp only [rep]
    simp only [hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  let b₀ : ℕ → Bool := fun y => f (rep y) 0 (fun _ => false)
  have hf0_const : ∀ y : ℕ, ∀ x : Fin (n + 1) → Bool, f (rep y) 0 x = b₀ y := by
    intro y x
    exact hf (rep y) 0 x (fun _ => false) (fun j hj => False.elim (Fin.not_lt_zero j hj))
  let AF : Finset ℕ := A.filter fun y => b₀ y = false
  let AT : Finset ℕ := A.filter fun y => b₀ y = true
  have hA_split : A.card = AF.card + AT.card := by
    have hdisj : Disjoint AF AT := by
      rw [Finset.disjoint_left]
      intro y hyF hyT
      have hF : b₀ y = false := (Finset.mem_filter.mp hyF).2
      have hT : b₀ y = true := (Finset.mem_filter.mp hyT).2
      rw [hF] at hT
      cases hT
    have hunion : AF ∪ AT = A := by
      ext y
      simp only [AF, AT, Finset.mem_union, Finset.mem_filter]
      cases b₀ y <;> simp
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hdouble : ∀ b : Bool,
      (∑ y ∈ A, if b₀ y = b then P₀ else P₁) ≤ 2 ^ n * m := by
    intro b
    let Xb : Finset (Fin (n + 1) → Bool) := Finset.univ.filter fun x => x 0 = b
    have hXb_card : Xb.card = 2 ^ n := Hpz73mRobustAux.card_first_bit n b
    have hterm : ∀ y ∈ A, (if b₀ y = b then P₀ else P₁) ≤ (Xb.filter fun x => y ∈ L u x).card := by
      intro y hy
      rcases hrep_spec y hy with ⟨haGu, hta⟩
      have ha_good := (Finset.mem_filter.mp haGu).1
      have ha_u : s (rep y) = u := (Finset.mem_filter.mp haGu).2
      have ha_cov : ∀ x, (Finset.univ.filter fun i => x i ≠ f (rep y) i x).card ≤ e → y ∈ L u x := by
        intro x hcard
        have hm := (Finset.mem_filter.mp ha_good).2 x hcard
        rwa [hta, ha_u] at hm
      have hbr := Hpz73mRobustAux.branches_le n e (f (rep y)) (hf (rep y))
      by_cases hby : b₀ y = b
      · simp only [hby, ↓reduceIte]
        dsimp only [P₀]
        rw [← hbr.1]
        refine Finset.card_le_card fun x hx => ?_
        have h0not : (0 : Fin (n + 1)) ∉ Finset.univ.filter (fun i => x i ≠ f (rep y) i x) :=
          (Finset.mem_filter.mp hx).2.1
        have hle : (Finset.univ.filter fun i => x i ≠ f (rep y) i x).card ≤ e :=
          (Finset.mem_filter.mp hx).2.2
        have hx0 : x 0 = b := by
          have hnotne : ¬ x 0 ≠ f (rep y) 0 x := fun hne =>
            h0not (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hne⟩)
          have hxeq : x 0 = f (rep y) 0 x := not_not.mp hnotne
          rw [hxeq, hf0_const y x, hby]
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx0⟩, ha_cov x hle⟩
      · simp only [hby, ↓reduceIte]
        dsimp only [P₁]
        rw [← hbr.2]
        refine Finset.card_le_card fun x hx => ?_
        have h0mem : (0 : Fin (n + 1)) ∈ Finset.univ.filter (fun i => x i ≠ f (rep y) i x) :=
          (Finset.mem_filter.mp hx).2.1
        have hle : (Finset.univ.filter fun i => x i ≠ f (rep y) i x).card ≤ e :=
          (Finset.mem_filter.mp hx).2.2
        have hx0 : x 0 = b := by
          have hne : x 0 ≠ f (rep y) 0 x := (Finset.mem_filter.mp h0mem).2
          rw [hf0_const y x] at hne
          cases h1 : x 0 <;> cases h2 : b₀ y <;> cases h3 : b <;> simp_all
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx0⟩, ha_cov x hle⟩
    have hsum_le : (∑ y ∈ A, if b₀ y = b then P₀ else P₁) ≤
        ∑ y ∈ A, (Xb.filter fun x => y ∈ L u x).card := Finset.sum_le_sum hterm
    have hswap : (∑ y ∈ A, (Xb.filter fun x => y ∈ L u x).card) =
        ∑ x ∈ Xb, (A.filter fun y => y ∈ L u x).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    have hupper : (∑ x ∈ Xb, (A.filter fun y => y ∈ L u x).card) ≤ 2 ^ n * m := by
      calc
        (∑ x ∈ Xb, (A.filter fun y => y ∈ L u x).card)
            ≤ ∑ x ∈ Xb, (L u x).card := by
              refine Finset.sum_le_sum fun x _ => Finset.card_le_card fun y hy => (Finset.mem_filter.mp hy).2
        _ ≤ ∑ _x ∈ Xb, m := Finset.sum_le_sum fun x _ => hL u x
        _ = 2 ^ n * m := by rw [Finset.sum_const, smul_eq_mul, hXb_card]
    exact le_trans hsum_le (hswap.le.trans hupper)
  have hF_bound : AF.card * P₀ + AT.card * P₁ ≤ 2 ^ n * m := by
    have h1 := hdouble false
    have hsplit_sum : (∑ y ∈ A, if b₀ y = false then P₀ else P₁) = AF.card * P₀ + AT.card * P₁ := by
      have hsum := Finset.sum_ite (s := A) (p := fun y => b₀ y = false) (f := fun _ => P₀) (g := fun _ => P₁)
      rw [hsum]
      have hAT_eq : A.filter (fun y => ¬ b₀ y = false) = AT := by
        ext y; simp only [AT, Finset.mem_filter]; cases b₀ y <;> simp
      rw [hAT_eq]
      simp [AF]
    linarith
  have hT_bound : AT.card * P₀ + AF.card * P₁ ≤ 2 ^ n * m := by
    have h1 := hdouble true
    have hsplit_sum : (∑ y ∈ A, if b₀ y = true then P₀ else P₁) = AT.card * P₀ + AF.card * P₁ := by
      have hsum := Finset.sum_ite (s := A) (p := fun y => b₀ y = true) (f := fun _ => P₀) (g := fun _ => P₁)
      rw [hsum]
      have hAF_eq : A.filter (fun y => ¬ b₀ y = true) = AF := by
        ext y; simp only [AF, Finset.mem_filter]; cases b₀ y <;> simp
      rw [hAF_eq]
      simp [AT]
    linarith
  have hcap : A.card * B + (A.card % 2) * Nat.choose n e ≤ 2 ^ (n + 1) * m := by
    have hpow : 2 ^ (n + 1) * m = 2 * (2 ^ n * m) := by rw [pow_succ]; ring
    rw [hpow, hB_eq, hA_split]
    have hmod := Nat.mod_two_eq_zero_or_one (AF.card + AT.card)
    rcases hmod with heven | hodd
    · rw [heven, zero_mul, add_zero]
      have hid : (AF.card + AT.card) * (P₀ + P₁) =
          (AF.card * P₀ + AT.card * P₁) + (AT.card * P₀ + AF.card * P₁) := by ring
      linarith
    · rw [hodd, one_mul]
      have hne : AF.card ≠ AT.card := by omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (AF.card + AT.card) * (P₀ + P₁) + Nat.choose n e ≤
            2 * (AT.card * P₀ + AF.card * P₁) := by
          rw [hP₀_eq]
          zify
          nlinarith
        linarith
      · have hle : (AF.card + AT.card) * (P₀ + P₁) + Nat.choose n e ≤
            2 * (AF.card * P₀ + AT.card * P₁) := by
          rw [hP₀_eq]
          zify
          nlinarith
        linarith
  have hA_le_K : A.card ≤ K := by
    have hA_lt : A.card < 2 ^ (n + 1) * m + 1 := by
      have h1 : A.card * 1 ≤ A.card * B := Nat.mul_le_mul_left A.card hB_pos
      omega
    have hmem : A.card ∈ (Finset.range (2 ^ (n + 1) * m + 1)).filter
        (fun z => z * B + (z % 2) * Nat.choose n e ≤ 2 ^ (n + 1) * m) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hA_lt, hcap⟩
    exact Finset.le_sup (f := id) hmem
  have hA_mem_W : A ∈ ((U.image t).powerset).filter fun A => A.card ≤ K :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA_sub, hA_le_K⟩
  exact le_trans hGu_le (Finset.le_sup (f := fun A => (U.filter fun a => s a = u ∧ t a ∈ A).card) hA_mem_W)
