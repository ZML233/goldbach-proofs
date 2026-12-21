import Mathlib

open Finset Polynomial Classical

namespace Conjectures.TwinPrimes.OddspecLevelSieveAux

noncomputable section

private def lvMkV (F : Type) [Field F] (k : ℕ) (c : Fin k → F) : Polynomial F :=
  ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)

private def lvMkM (F : Type) [Field F] (k : ℕ) (c : Fin k → F) : Polynomial F :=
  Polynomial.X ^ k + lvMkV F k c

private def lvResChar (F : Type) [Field F] (ψ : AddChar F ℂ) (c A : Polynomial F) : ℂ :=
  ψ ((A %ₘ c).coeff (c.natDegree - 1))

private def lvModInv (F : Type) [Field F] (x c : Polynomial F) : Polynomial F :=
  if h : IsCoprime x c then h.choose else 0

private def lvKl (F : Type) [Field F] [Fintype F] (ψ : AddChar F ℂ)
    (c a b : Polynomial F) : ℂ :=
  ∑ x ∈ (Finset.univ : Finset (Fin c.natDegree → F)).filter
    (fun x => IsCoprime (lvMkV F c.natDegree x) c),
    lvResChar F ψ c (a * lvMkV F c.natDegree x + b * lvModInv F (lvMkV F c.natDegree x) c)

private def lvU (F : Type) [Field F] [Fintype F] (ψ : AddChar F ℂ)
    (c H m l : Polynomial F) : ℂ :=
  ∑ x : Fin c.natDegree → F, ∑ y : Fin c.natDegree → F,
    if c ∣ lvMkV F _ x * lvMkV F _ y - H then
      lvResChar F ψ c (m * lvMkV F _ x + l * lvMkV F _ y)
    else 0

private def lvDivs (F : Type) [Field F] [Fintype F] (H : Polynomial F) : Finset (Polynomial F) :=
  (Finset.range (H.natDegree + 1)).biUnion fun k =>
    ((Finset.univ : Finset (Fin k → F)).image (lvMkM F k)).filter (fun B => B ∣ H)

private def lvRead {F : Type} [Field F] (k : ℕ) (P : Polynomial F) : Fin k → F :=
  fun i => P.coeff (i : ℕ)

private lemma mkV_degree_lt {F : Type} [Field F] (k : ℕ) (c : Fin k → F) :
    (lvMkV F k c).degree < (k : WithBot ℕ) := by
  refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe k)).mpr fun i _ => ?_
  exact (Polynomial.degree_C_mul_X_pow_le (i : ℕ) (c i)).trans_lt (WithBot.coe_lt_coe.mpr i.isLt)

private lemma mkV_natDegree_lt {F : Type} [Field F] (k : ℕ) (c : Fin k → F) (hk : 0 < k) :
    (lvMkV F k c).natDegree < k := by
  by_cases h0 : lvMkV F k c = 0
  · rw [h0, Polynomial.natDegree_zero]
    exact hk
  · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr (mkV_degree_lt k c)

private lemma lvMkV_of_deg_zero {F : Type} [Field F] {k : ℕ} (hk : k = 0) (x : Fin k → F) :
    lvMkV F k x = 0 := by
  subst hk
  simp [lvMkV]

private lemma mkM_spec {F : Type} [Field F] (k : ℕ) (c : Fin k → F) :
    (lvMkM F k c).Monic ∧ (lvMkM F k c).natDegree = k := by
  have hlt : (lvMkV F k c).degree < (Polynomial.X ^ k : Polynomial F).degree := by
    rw [Polynomial.degree_X_pow]
    exact mkV_degree_lt k c
  refine ⟨(Polynomial.monic_X_pow k).add_of_left hlt, ?_⟩
  rw [lvMkM, Polynomial.natDegree_add_eq_left_of_degree_lt hlt, Polynomial.natDegree_X_pow]

private lemma mkV_read {F : Type} [Field F] (k : ℕ) (P : Polynomial F)
    (hdeg : P.natDegree < k ∨ P = 0) (hk : 0 < k ∨ P = 0) :
    lvMkV F k (lvRead k P) = P := by
  ext m
  dsimp only [lvMkV]
  rw [Polynomial.finsetSum_coeff]
  by_cases hm : m < k
  · rw [Finset.sum_eq_single ⟨m, hm⟩]
    · simp [lvRead]
    · intro j _ hj
      simp only [Polynomial.coeff_C_mul_X_pow]
      split_ifs with hjm
      · exact absurd (Fin.ext hjm.symm) hj
      · rfl
    · intro hmem
      simp at hmem
  · have hzero : P.coeff m = 0 := by
      rcases hdeg with hd | rfl
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hd (not_lt.mp hm))
      · simp
    rw [hzero]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [Polynomial.coeff_C_mul_X_pow]
    split_ifs with hjm
    · exact absurd (hjm ▸ j.isLt) hm
    · rfl

private lemma mkV_inj {F : Type} [Field F] (k : ℕ) :
    Function.Injective (lvMkV F k) := by
  intro c1 c2 heq
  ext i
  have hc := congrArg (fun P : Polynomial F => P.coeff (i : ℕ)) heq
  simp only [lvMkV, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow] at hc
  rw [Finset.sum_eq_single i, Finset.sum_eq_single i] at hc
  · simpa using hc
  · intro j _ hj
    split_ifs with hji
    · exact absurd (Fin.ext hji.symm) hj
    · rfl
  · intro hmem; exact absurd (Finset.mem_univ i) hmem
  · intro j _ hj
    split_ifs with hji
    · exact absurd (Fin.ext hji.symm) hj
    · rfl
  · intro hmem; exact absurd (Finset.mem_univ i) hmem

private lemma mkM_read {F : Type} [Field F] (k : ℕ) (P : Polynomial F)
    (hm : P.Monic) (hdeg : P.natDegree = k) :
    lvMkM F k (lvRead k P) = P := by
  have hsub : (P - Polynomial.X ^ k).natDegree < k ∨ P - Polynomial.X ^ k = 0 := by
    by_cases h0 : P - Polynomial.X ^ k = 0
    · exact Or.inr h0
    · left
      have hlt : (P - Polynomial.X ^ k).degree < (k : WithBot ℕ) := by
        rw [← hdeg, ← Polynomial.degree_eq_natDegree hm.ne_zero]
        exact Polynomial.degree_sub_lt_left
          (by rw [hdeg, Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hm.ne_zero, hdeg])
          hm.ne_zero (by rw [hm.leadingCoeff, Polynomial.leadingCoeff_X_pow])
      exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr hlt
  have hk : 0 < k ∨ P - Polynomial.X ^ k = 0 := by
    by_cases hk0 : k = 0
    · subst hk0
      right
      rw [Polynomial.eq_one_of_monic_natDegree_zero hm hdeg, pow_zero, sub_self]
    · exact Or.inl (Nat.pos_of_ne_zero hk0)
  have hcoeff : ∀ i : Fin k, lvRead k (P - Polynomial.X ^ k) i = lvRead k P i := by
    intro i
    simp [lvRead, Polynomial.coeff_X_pow, i.isLt.ne]
  have heq : lvMkV F k (lvRead k P) = P - Polynomial.X ^ k := by
    calc lvMkV F k (lvRead k P)
        = lvMkV F k (lvRead k (P - Polynomial.X ^ k)) := by
          dsimp only [lvMkV]
          refine Finset.sum_congr rfl fun i _ => by rw [hcoeff i]
      _ = P - Polynomial.X ^ k := mkV_read k (P - Polynomial.X ^ k) hsub hk
  rw [lvMkM, heq]
  ring

private lemma mkM_inj {F : Type} [Field F] (k : ℕ) :
    Function.Injective (lvMkM F k) := by
  intro c1 c2 heq
  apply mkV_inj k
  exact add_left_cancel heq

private lemma resChar_add {F : Type} [Field F] (ψ : AddChar F ℂ) (c A B : Polynomial F) :
    lvResChar F ψ c (A + B) = lvResChar F ψ c A * lvResChar F ψ c B := by
  dsimp only [lvResChar]
  rw [← Polynomial.modByMonicHom_apply, map_add, Polynomial.coeff_add,
    Polynomial.modByMonicHom_apply, Polynomial.modByMonicHom_apply, ψ.map_add_eq_mul]

private lemma resChar_congr {F : Type} [Field F] (ψ : AddChar F ℂ) {c A B : Polynomial F}
    (hc : c.Monic) (hdvd : c ∣ A - B) : lvResChar F ψ c A = lvResChar F ψ c B := by
  dsimp only [lvResChar]
  rw [Polynomial.modByMonic_eq_of_dvd_sub hc hdvd]

private lemma resChar_descent {F : Type} [Field F] (ψ : AddChar F ℂ) (B c A : Polynomial F)
    (hB : B.Monic) (hc : c.Monic) :
    lvResChar F ψ (B * c) (B * A) = lvResChar F ψ c A := by
  dsimp only [lvResChar]
  have hm := hB.mul hc
  have he : B * c ∣ B * A - B * (A %ₘ c) := by
    refine ⟨A /ₘ c, ?_⟩
    rw [Polynomial.modByMonic_eq_sub_mul_div, ← mul_sub, sub_sub_cancel, mul_assoc]
  rw [Polynomial.modByMonic_eq_of_dvd_sub hm he]
  by_cases h : c = 1
  · simp [h]
  have hn := Polynomial.natDegree_modByMonic_lt A hc h
  have ht : (B * (A %ₘ c)).natDegree < (B * c).natDegree := by
    rw [hB.natDegree_mul hc]
    exact (Polynomial.natDegree_mul_le).trans_lt (by omega)
  rw [(Polynomial.modByMonic_eq_self_iff hm).mpr (Polynomial.degree_lt_degree ht),
    hB.natDegree_mul hc,
    show B.natDegree + c.natDegree - 1 = B.natDegree + (c.natDegree - 1) by omega,
    Polynomial.coeff_mul_add_eq_of_natDegree_le le_rfl (by omega), hB.coeff_natDegree, one_mul]

private lemma modInv_mul_sub_one {F : Type} [Field F] {x c : Polynomial F}
    (hx : IsCoprime x c) : c ∣ lvModInv F x c * x - 1 := by
  have hdef : lvModInv F x c = hx.choose := by
    simp only [lvModInv, hx, ↓reduceDIte]
  obtain ⟨b, hb⟩ := hx.choose_spec
  refine ⟨-b, ?_⟩
  rw [hdef]
  linear_combination hb

private lemma primitive_determinant {F : Type} [Field F] [Fintype F] (ψ : AddChar F ℂ)
    (c H m l : Polynomial F) (hc : c.Monic) :
    (∑ x : Fin c.natDegree → F, ∑ y : Fin c.natDegree → F,
      if c ∣ lvMkV F _ x * lvMkV F _ y - H ∧ IsCoprime (lvMkV F _ y) c then
        lvResChar F ψ c (m * lvMkV F _ x + l * lvMkV F _ y)
      else 0) = lvKl F ψ c (H * m) l := by
  by_cases hdeg0 : c.natDegree = 0
  · have hc1 : c = 1 := Polynomial.eq_one_of_monic_natDegree_zero hc hdeg0
    subst hc1
    dsimp only [lvKl]
    simp [lvResChar]
  have hdeg_pos : 0 < c.natDegree := Nat.pos_of_ne_zero hdeg0
  have hc_ne1 : c ≠ 1 := by
    intro h1
    rw [h1, Polynomial.natDegree_one] at hdeg0
    exact hdeg0 rfl
  have hinner : ∀ y : Fin c.natDegree → F,
      (∑ x : Fin c.natDegree → F,
        if c ∣ lvMkV F _ x * lvMkV F _ y - H ∧ IsCoprime (lvMkV F _ y) c then
          lvResChar F ψ c (m * lvMkV F _ x + l * lvMkV F _ y)
        else 0) =
      if IsCoprime (lvMkV F _ y) c then
        lvResChar F ψ c (H * m * lvModInv F (lvMkV F _ y) c + l * lvMkV F _ y)
      else 0 := by
    intro y
    by_cases hy : IsCoprime (lvMkV F _ y) c
    · rw [ite_eq_left_iff.mpr (fun h => False.elim (h hy))]
      let u := lvModInv F (lvMkV F _ y) c
      let x0 := (H * u) %ₘ c
      let x_vec := lvRead c.natDegree x0
      have hx0_deg : x0.natDegree < c.natDegree :=
        Polynomial.natDegree_modByMonic_lt (H * u) hc hc_ne1
      have hx0_eq : lvMkV F c.natDegree x_vec = x0 :=
        mkV_read c.natDegree x0 (Or.inl hx0_deg) (Or.inl hdeg_pos)
      have huniq : ∀ x : Fin c.natDegree → F,
          c ∣ lvMkV F _ x * lvMkV F _ y - H ↔ x = x_vec := by
        intro x
        constructor
        · intro hdvd
          have hu := modInv_mul_sub_one hy
          have hd1 : c ∣ (lvMkV F _ x - H * u) := by
            have h1 := dvd_mul_of_dvd_right hdvd u
            have h2 := dvd_mul_of_dvd_right hu (lvMkV F _ x)
            have h3 : lvMkV F _ x - H * u =
                u * (lvMkV F _ x * lvMkV F _ y - H) - lvMkV F _ x * (u * lvMkV F _ y - 1) := by
              ring
            rw [h3]
            exact dvd_sub h1 h2
          have hd2 : c ∣ lvMkV F _ x - x0 := by
            have hrem := eq_sub_of_add_eq (Polynomial.modByMonic_add_div (H * u) c)
            have hsub : lvMkV F _ x - x0 = (lvMkV F _ x - H * u) + c * ((H * u) /ₘ c) := by
              dsimp only [x0]
              rw [hrem]
              ring
            rw [hsub]
            exact dvd_add hd1 (dvd_mul_right c _)
          have hmod := Polynomial.modByMonic_eq_of_dvd_sub hc hd2
          have hlt_x : (lvMkV F _ x).degree < c.degree := by
            rw [Polynomial.degree_eq_natDegree hc.ne_zero]
            exact mkV_degree_lt c.natDegree x
          have hlt_0 : x0.degree < c.degree := by
            rw [Polynomial.degree_eq_natDegree hc.ne_zero]
            by_cases h0 : x0 = 0
            · rw [h0, Polynomial.degree_zero]
              exact WithBot.bot_lt_coe c.natDegree
            · rw [Polynomial.degree_eq_natDegree h0]
              exact WithBot.coe_lt_coe.mpr hx0_deg
          rw [(Polynomial.modByMonic_eq_self_iff hc).mpr hlt_x,
            (Polynomial.modByMonic_eq_self_iff hc).mpr hlt_0] at hmod
          exact mkV_inj c.natDegree (hmod.trans hx0_eq.symm)
        · rintro rfl
          rw [hx0_eq]
          have hrem := eq_sub_of_add_eq (Polynomial.modByMonic_add_div (H * u) c)
          have hu := modInv_mul_sub_one hy
          have h1 := dvd_mul_of_dvd_right hu H
          have h2 : x0 * lvMkV F _ y - H =
              H * (u * lvMkV F _ y - 1) - c * ((H * u) /ₘ c) * lvMkV F _ y := by
            dsimp only [x0]
            rw [hrem]
            ring
          rw [h2]
          exact dvd_sub h1 (dvd_mul_of_dvd_left (dvd_mul_right c _) _)
      rw [Finset.sum_eq_single x_vec]
      · rw [ite_eq_left_iff.mpr (fun h => False.elim (h ⟨(huniq x_vec).mpr rfl, hy⟩)), hx0_eq]
        apply resChar_congr ψ hc
        have hrem := eq_sub_of_add_eq (Polynomial.modByMonic_add_div (H * u) c)
        refine ⟨-m * ((H * u) /ₘ c), ?_⟩
        dsimp only [x0]
        rw [hrem]
        ring
      · intro x _ hne
        have hnd : ¬ c ∣ lvMkV F _ x * lvMkV F _ y - H := fun hd => hne ((huniq x).mp hd)
        rw [ite_eq_right_iff.mpr (fun h => False.elim (hnd h.1))]
      · intro hmem; exact absurd (Finset.mem_univ x_vec) hmem
    · rw [ite_eq_right_iff.mpr (fun h => False.elim (hy h))]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [ite_eq_right_iff.mpr (fun h => False.elim (hy h.2))]
  rw [Finset.sum_comm]
  simp_rw [hinner]
  rw [← Finset.sum_filter]
  dsimp only [lvKl]
  let invMap : (Fin c.natDegree → F) → (Fin c.natDegree → F) :=
    fun y => lvRead c.natDegree ((lvModInv F (lvMkV F _ y) c) %ₘ c)
  have hinv_mem : ∀ y ∈ (Finset.univ : Finset (Fin c.natDegree → F)).filter
      (fun x => IsCoprime (lvMkV F c.natDegree x) c),
      invMap y ∈ (Finset.univ : Finset (Fin c.natDegree → F)).filter
        (fun x => IsCoprime (lvMkV F c.natDegree x) c) := by
    intro y hy
    rw [Finset.mem_filter] at hy ⊢
    rcases hy with ⟨_, hycop⟩
    refine ⟨Finset.mem_univ _, ?_⟩
    have hw_deg : ((lvModInv F (lvMkV F _ y) c) %ₘ c).natDegree < c.natDegree :=
      Polynomial.natDegree_modByMonic_lt _ hc hc_ne1
    have hw_eq : lvMkV F _ (invMap y) = (lvModInv F (lvMkV F _ y) c) %ₘ c :=
      mkV_read c.natDegree _ (Or.inl hw_deg) (Or.inl hdeg_pos)
    rw [hw_eq]
    have hu := modInv_mul_sub_one hycop
    have hrem := eq_sub_of_add_eq (Polynomial.modByMonic_add_div (lvModInv F (lvMkV F _ y) c) c)
    obtain ⟨b, hb⟩ := hu
    refine ⟨lvMkV F _ y, lvModInv F (lvMkV F _ y) c /ₘ c * lvMkV F _ y - b, ?_⟩
    have hinv_eq : lvModInv F (lvMkV F _ y) c * lvMkV F _ y = c * b + 1 := eq_add_of_sub_eq hb
    rw [hrem]
    have hmid : lvMkV F _ y *
          (lvModInv F (lvMkV F _ y) c - c * (lvModInv F (lvMkV F _ y) c /ₘ c)) +
          (lvModInv F (lvMkV F _ y) c /ₘ c * lvMkV F _ y - b) * c =
        lvModInv F (lvMkV F _ y) c * lvMkV F _ y - c * b := by ring
    rw [hmid, hinv_eq]
    ring
  have hinv_inv : ∀ y ∈ (Finset.univ : Finset (Fin c.natDegree → F)).filter
      (fun x => IsCoprime (lvMkV F c.natDegree x) c),
      invMap (invMap y) = y := by
    intro y hy
    rw [Finset.mem_filter] at hy
    have hycop := hy.2
    have hmem := hinv_mem y (Finset.mem_filter.mpr hy)
    have hwcop := (Finset.mem_filter.mp hmem).2
    have hw_deg : ((lvModInv F (lvMkV F _ y) c) %ₘ c).natDegree < c.natDegree :=
      Polynomial.natDegree_modByMonic_lt _ hc hc_ne1
    have hw_eq : lvMkV F _ (invMap y) = (lvModInv F (lvMkV F _ y) c) %ₘ c :=
      mkV_read c.natDegree _ (Or.inl hw_deg) (Or.inl hdeg_pos)
    have hu1 := modInv_mul_sub_one hycop
    have hu2 := modInv_mul_sub_one hwcop
    have hrem := eq_sub_of_add_eq (Polynomial.modByMonic_add_div (lvModInv F (lvMkV F _ y) c) c)
    have hd_prod : c ∣ (lvModInv F (lvMkV F _ (invMap y)) c - lvMkV F _ y) *
        lvMkV F _ (invMap y) := by
      have h1 : (lvModInv F (lvMkV F _ (invMap y)) c - lvMkV F _ y) * lvMkV F _ (invMap y) =
          (lvModInv F (lvMkV F _ (invMap y)) c * lvMkV F _ (invMap y) - 1) -
            (lvModInv F (lvMkV F _ y) c * lvMkV F _ y - 1) +
            c * ((lvModInv F (lvMkV F _ y) c /ₘ c) * lvMkV F _ y) := by
        rw [hw_eq, hrem]
        ring
      rw [h1]
      exact dvd_add (dvd_sub hu2 hu1) (dvd_mul_right c _)
    have hd_diff : c ∣ lvModInv F (lvMkV F _ (invMap y)) c - lvMkV F _ y :=
      hwcop.symm.dvd_of_dvd_mul_right hd_prod
    have hmod := Polynomial.modByMonic_eq_of_dvd_sub hc hd_diff
    have hlt_y : (lvMkV F _ y).degree < c.degree := by
      rw [Polynomial.degree_eq_natDegree hc.ne_zero]
      exact mkV_degree_lt c.natDegree y
    rw [(Polynomial.modByMonic_eq_self_iff hc).mpr hlt_y] at hmod
    have hy_deg : (lvMkV F _ y).natDegree < c.natDegree := mkV_natDegree_lt c.natDegree y hdeg_pos
    have hr := mkV_read c.natDegree (lvMkV F _ y) (Or.inl hy_deg) (Or.inl hdeg_pos)
    dsimp only [invMap]
    rw [hmod]
    exact mkV_inj c.natDegree hr
  refine Finset.sum_bij (fun y _ => invMap y) hinv_mem ?_ ?_ ?_
  · intro y1 hy1 y2 hy2 heq
    have h := congrArg invMap heq
    rw [hinv_inv y1 hy1, hinv_inv y2 hy2] at h
    exact h
  · intro z hz
    exact ⟨invMap z, hinv_mem z hz, hinv_inv z hz⟩
  · intro y hy
    have hmem := hinv_mem y hy
    have hycop := (Finset.mem_filter.mp hy).2
    have hwcop := (Finset.mem_filter.mp hmem).2
    have hw_deg : ((lvModInv F (lvMkV F _ y) c) %ₘ c).natDegree < c.natDegree :=
      Polynomial.natDegree_modByMonic_lt _ hc hc_ne1
    have hw_eq : lvMkV F _ (invMap y) = (lvModInv F (lvMkV F _ y) c) %ₘ c :=
      mkV_read c.natDegree _ (Or.inl hw_deg) (Or.inl hdeg_pos)
    have hu1 := modInv_mul_sub_one hycop
    have hu2 := modInv_mul_sub_one hwcop
    have hrem := eq_sub_of_add_eq (Polynomial.modByMonic_add_div (lvModInv F (lvMkV F _ y) c) c)
    have hd_prod : c ∣ (lvModInv F (lvMkV F _ (invMap y)) c - lvMkV F _ y) *
        lvMkV F _ (invMap y) := by
      have h1 : (lvModInv F (lvMkV F _ (invMap y)) c - lvMkV F _ y) * lvMkV F _ (invMap y) =
          (lvModInv F (lvMkV F _ (invMap y)) c * lvMkV F _ (invMap y) - 1) -
            (lvModInv F (lvMkV F _ y) c * lvMkV F _ y - 1) +
            c * ((lvModInv F (lvMkV F _ y) c /ₘ c) * lvMkV F _ y) := by
        rw [hw_eq, hrem]
        ring
      rw [h1]
      exact dvd_add (dvd_sub hu2 hu1) (dvd_mul_right c _)
    have hd_diff1 : c ∣ lvModInv F (lvMkV F _ (invMap y)) c - lvMkV F _ y :=
      hwcop.symm.dvd_of_dvd_mul_right hd_prod
    have hd_diff2 : c ∣ lvModInv F (lvMkV F _ y) c - lvMkV F _ (invMap y) := by
      rw [hw_eq]
      refine ⟨lvModInv F (lvMkV F _ y) c /ₘ c, ?_⟩
      rw [hrem]
      ring
    apply resChar_congr ψ hc
    have hsub : (H * m * lvModInv F (lvMkV F _ y) c + l * lvMkV F _ y) -
        (H * m * lvMkV F _ (invMap y) + l * lvModInv F (lvMkV F _ (invMap y)) c) =
        H * m * (lvModInv F (lvMkV F _ y) c - lvMkV F _ (invMap y)) -
          l * (lvModInv F (lvMkV F _ (invMap y)) c - lvMkV F _ y) := by
      ring
    rw [hsub]
    exact dvd_sub (dvd_mul_of_dvd_right hd_diff2 _) (dvd_mul_of_dvd_right hd_diff1 _)

private lemma addChar_sum_resChar_eq_zero {F : Type} [Field F] [Fintype F]
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) {B r : Polynomial F} (hB : B.Monic)
    (hBpos : 0 < B.natDegree) (hr0 : r ≠ 0) (hrdeg : r.natDegree < B.natDegree) :
    (∑ z : Fin B.natDegree → F, lvResChar F ψ B (r * lvMkV F B.natDegree z)) = 0 := by
  have hex : ∃ a : F, ψ a ≠ 1 := by
    by_contra h
    push Not at h
    apply hψ
    ext a
    exact h a
  obtain ⟨a, ha⟩ := hex
  let k : Fin B.natDegree := ⟨B.natDegree - 1 - r.natDegree, by omega⟩
  let α : F := a * r.leadingCoeff⁻¹
  let Δ : Fin B.natDegree → F := fun i => if i = k then α else 0
  have hmkΔ : lvMkV F B.natDegree Δ = Polynomial.C α * Polynomial.X ^ (k : ℕ) := by
    dsimp only [lvMkV]
    rw [Finset.sum_eq_single k]
    · simp [Δ]
    · intro i _ hi
      simp [Δ, hi]
    · intro hmem; exact absurd (Finset.mem_univ k) hmem
  have hterm : lvResChar F ψ B (r * lvMkV F B.natDegree Δ) = ψ a := by
    rw [hmkΔ]
    have hdeg_lt : (r * (Polynomial.C α * Polynomial.X ^ (k : ℕ))).degree < B.degree := by
      rw [Polynomial.degree_eq_natDegree hB.ne_zero]
      by_cases h0 : r * (Polynomial.C α * Polynomial.X ^ (k : ℕ)) = 0
      · rw [h0, Polynomial.degree_zero]
        exact WithBot.bot_lt_coe B.natDegree
      · rw [Polynomial.degree_eq_natDegree h0]
        have hle : (r * (Polynomial.C α * Polynomial.X ^ (k : ℕ))).natDegree ≤
            r.natDegree + (k : ℕ) :=
          Polynomial.natDegree_mul_le.trans
            (Nat.add_le_add_left (Polynomial.natDegree_C_mul_X_pow_le α (k : ℕ)) _)
        have hk_val : (k : ℕ) = B.natDegree - 1 - r.natDegree := rfl
        exact Nat.cast_lt.mpr (lt_of_le_of_lt hle (by rw [hk_val]; omega))
    dsimp only [lvResChar]
    rw [(Polynomial.modByMonic_eq_self_iff hB).mpr hdeg_lt]
    have hcoeff : (r * (Polynomial.C α * Polynomial.X ^ (k : ℕ))).coeff (B.natDegree - 1) = a := by
      have hmul : r * (Polynomial.C α * Polynomial.X ^ (k : ℕ)) =
          Polynomial.C α * (r * Polynomial.X ^ (k : ℕ)) := by ring
      rw [hmul, Polynomial.coeff_C_mul, show B.natDegree - 1 = r.natDegree + (k : ℕ) by
        change B.natDegree - 1 = r.natDegree + (B.natDegree - 1 - r.natDegree); omega,
        Polynomial.coeff_mul_X_pow, Polynomial.coeff_natDegree]
      have hlc : r.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hr0
      dsimp only [α]
      rw [mul_assoc, inv_mul_cancel₀ hlc, mul_one]
    rw [hcoeff]
  have hshift : ψ a * (∑ z : Fin B.natDegree → F, lvResChar F ψ B (r * lvMkV F B.natDegree z)) =
      ∑ z : Fin B.natDegree → F, lvResChar F ψ B (r * lvMkV F B.natDegree z) := by
    rw [Finset.mul_sum]
    have hsum1 : (∑ z : Fin B.natDegree → F,
        ψ a * lvResChar F ψ B (r * lvMkV F B.natDegree z)) =
        ∑ z : Fin B.natDegree → F, lvResChar F ψ B (r * lvMkV F B.natDegree (Δ + z)) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      have hadd : lvMkV F B.natDegree (Δ + z) =
          lvMkV F B.natDegree Δ + lvMkV F B.natDegree z := by
        dsimp only [lvMkV]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [map_add, add_mul]
      rw [hadd, mul_add, resChar_add, hterm]
    rw [hsum1]
    exact Fintype.sum_equiv (Equiv.addLeft Δ) _ _ fun _ => rfl
  have h0 : (ψ a - 1) * (∑ z : Fin B.natDegree → F, lvResChar F ψ B (r * lvMkV F B.natDegree z)) = 0 := by
    calc (ψ a - 1) * (∑ z : Fin B.natDegree → F, lvResChar F ψ B (r * lvMkV F B.natDegree z))
        = ψ a * (∑ z : Fin B.natDegree → F, lvResChar F ψ B (r * lvMkV F B.natDegree z)) -
            ∑ z : Fin B.natDegree → F, lvResChar F ψ B (r * lvMkV F B.natDegree z) := by ring
      _ = 0 := sub_eq_zero.mpr hshift
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr ha)

private lemma lift_orthogonality {F : Type} [Field F] [Fintype F]
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (B c x m : Polynomial F)
    (hB : B.Monic) (hc : c.Monic) :
    (∑ z : Fin B.natDegree → F, lvResChar F ψ (B * c) (m * (x + c * lvMkV F B.natDegree z))) =
      if B ∣ m then (Fintype.card F : ℂ) ^ B.natDegree * lvResChar F ψ c ((m /ₘ B) * x) else 0 := by
  by_cases hd0 : B.natDegree = 0
  · have hB1 : B = 1 := Polynomial.eq_one_of_monic_natDegree_zero hB hd0
    subst hB1
    simp [lvMkV]
  have hBpos : 0 < B.natDegree := Nat.pos_of_ne_zero hd0
  by_cases hdiv : B ∣ m
  · rw [ite_eq_left_iff.mpr (fun h => False.elim (h hdiv))]
    have hm_eq : m = B * (m /ₘ B) := by
      have hdv := Polynomial.modByMonic_add_div m B
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd hB).mpr hdiv, zero_add] at hdv
      exact hdv.symm
    have hterm : ∀ z : Fin B.natDegree → F,
        lvResChar F ψ (B * c) (m * (x + c * lvMkV F B.natDegree z)) =
          lvResChar F ψ c ((m /ₘ B) * x) := by
      intro z
      have hcongr : lvResChar F ψ (B * c) (m * (x + c * lvMkV F B.natDegree z)) =
          lvResChar F ψ (B * c) (B * ((m /ₘ B) * x)) := by
        apply resChar_congr ψ (hB.mul hc)
        refine ⟨(m /ₘ B) * lvMkV F B.natDegree z, ?_⟩
        conv_lhs => arg 1; rw [hm_eq]
        ring
      rw [hcongr, resChar_descent ψ B c ((m /ₘ B) * x) hB hc]
    simp_rw [hterm]
    simp
  · rw [ite_eq_right_iff.mpr (fun h => False.elim (hdiv h))]
    have hsplit : ∀ z : Fin B.natDegree → F,
        lvResChar F ψ (B * c) (m * (x + c * lvMkV F B.natDegree z)) =
          lvResChar F ψ (B * c) (m * x) * lvResChar F ψ B ((m %ₘ B) * lvMkV F B.natDegree z) := by
      intro z
      rw [mul_add, resChar_add]
      congr 1
      have h1 : m * (c * lvMkV F B.natDegree z) = c * (m * lvMkV F B.natDegree z) := by ring
      rw [h1, mul_comm B c, resChar_descent ψ c B _ hc hB]
      apply resChar_congr ψ hB
      have hrem := eq_sub_of_add_eq (Polynomial.modByMonic_add_div m B)
      refine ⟨(m /ₘ B) * lvMkV F B.natDegree z, ?_⟩
      rw [hrem]
      ring
    simp_rw [hsplit, ← Finset.mul_sum]
    have hB_ne1 : B ≠ 1 := by
      intro h1
      rw [h1, Polynomial.natDegree_one] at hd0
      exact hd0 rfl
    have hr0 : m %ₘ B ≠ 0 := fun h0 => hdiv ((Polynomial.modByMonic_eq_zero_iff_dvd hB).mp h0)
    have hrdeg : (m %ₘ B).natDegree < B.natDegree :=
      Polynomial.natDegree_modByMonic_lt m hB hB_ne1
    rw [addChar_sum_resChar_eq_zero ψ hψ hB hBpos hr0 hrdeg, mul_zero]

private lemma mem_divs_iff {F : Type} [Field F] [Fintype F] {H B : Polynomial F} (hH : H ≠ 0) :
    B ∈ lvDivs F H ↔ B.Monic ∧ B ∣ H := by
  dsimp only [lvDivs]
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨k, _, hB⟩
    rw [Finset.mem_filter, Finset.mem_image] at hB
    rcases hB with ⟨⟨c, _, rfl⟩, hdvd⟩
    exact ⟨(mkM_spec k c).1, hdvd⟩
  · rintro ⟨hm, hdvd⟩
    have hdeg : B.natDegree ≤ H.natDegree := Polynomial.natDegree_le_of_dvd hdvd hH
    refine ⟨B.natDegree, Finset.mem_range.mpr (by omega), ?_⟩
    rw [Finset.mem_filter, Finset.mem_image]
    exact ⟨⟨lvRead B.natDegree B, Finset.mem_univ _, mkM_read B.natDegree B hm rfl⟩, hdvd⟩

private lemma sum_powerset_neg_one {α : Type} [DecidableEq α] (S : Finset α) :
    (∑ T ∈ S.powerset, (-1 : ℤ) ^ T.card) = if S = ∅ then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.powerset_insert]
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      rw [Finset.mem_image] at ht2
      obtain ⟨t', _, rfl⟩ := ht2
      have h1 : a ∈ insert a t' := Finset.mem_insert_self a t'
      have h2 := Finset.mem_powerset.mp ht1 h1
      exact ha h2
    rw [Finset.sum_union hdisj, Finset.sum_image]
    · have hneg : (∑ x ∈ s.powerset, (-1 : ℤ) ^ (insert a x).card) =
          - ∑ x ∈ s.powerset, (-1 : ℤ) ^ x.card := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hax : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
        rw [Finset.card_insert_of_notMem hax, pow_succ]
        ring
      rw [hneg, add_neg_cancel, ite_eq_right_iff.mpr (fun h => False.elim (Finset.insert_ne_empty a s h))]
    · intro t1 ht1 t2 ht2 heq
      have h1 : a ∉ t1 := fun h => ha (Finset.mem_powerset.mp ht1 h)
      have h2 : a ∉ t2 := fun h => ha (Finset.mem_powerset.mp ht2 h)
      have he := congrArg (fun u => Finset.erase u a) heq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using he

private lemma monic_prod_of_mem_normalizedFactors {F : Type} [Field F] {G : Polynomial F}
    (hG : G.Monic) (hsq : Squarefree G) :
    let S := (UniqueFactorizationMonoid.normalizedFactors G).toFinset
    (∀ P ∈ S, P.Monic ∧ Irreducible P) ∧
    (∏ P ∈ S, P) = G := by
  intro S
  have hmem : ∀ P ∈ S, P.Monic ∧ Irreducible P := by
    intro P hP
    rw [Multiset.mem_toFinset] at hP
    have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor P hP
    have hnorm := UniqueFactorizationMonoid.normalize_normalized_factor P hP
    exact ⟨hnorm ▸ Polynomial.monic_normalize hirr.ne_zero, hirr⟩
  have hnodup : (UniqueFactorizationMonoid.normalizedFactors G).Nodup :=
    (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hG.ne_zero).mp hsq
  have hprod : (∏ P ∈ S, P) = G := by
    have hS_mon : (∏ P ∈ S, P).Monic :=
      Finset.prod_induction _ (fun (x : Polynomial F) => x.Monic) (fun _ _ ha hb => ha.mul hb)
        Polynomial.monic_one (fun P hP => (hmem P hP).1)
    have h1 : (∏ P ∈ S, P) = (UniqueFactorizationMonoid.normalizedFactors G).prod := by
      dsimp only [S]
      rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, hnodup.dedup, Multiset.map_id']
    have h2 := UniqueFactorizationMonoid.prod_normalizedFactors hG.ne_zero
    exact Polynomial.eq_of_monic_of_associated hS_mon hG (h1.symm ▸ h2)
  exact ⟨hmem, hprod⟩

private lemma monic_irreducible_eq_of_dvd {F : Type} [Field F] {a Q : Polynomial F}
    (ha : a.Monic) (ha_irr : Irreducible a) (hQ : Q.Monic) (hQ_irr : Irreducible Q)
    (hdvd : a ∣ Q) : a = Q := by
  obtain ⟨u, hu⟩ := hdvd
  have hu_unit : IsUnit u := (hQ_irr.isUnit_or_isUnit hu).resolve_left ha_irr.not_isUnit
  have hu_deg : u.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu_unit
  have hdeg : Q.natDegree ≤ a.natDegree := by
    rw [hu, Polynomial.natDegree_mul ha.ne_zero hu_unit.ne_zero, hu_deg]
    omega
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le ha hQ ⟨u, hu⟩ hdeg).symm

private lemma irreducible_dvd_finset_prod {F : Type} [Field F] {a : Polynomial F}
    (ha : Irreducible a) {t : Finset (Polynomial F)} (hdvd : a ∣ ∏ P ∈ t, P) :
    ∃ Q ∈ t, a ∣ Q := by
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact absurd hdvd ha.not_dvd_one
  | @insert b s hb ih =>
    rw [Finset.prod_insert hb] at hdvd
    rcases (UniqueFactorizationMonoid.irreducible_iff_prime.mp ha).dvd_or_dvd hdvd with h | h
    · exact ⟨b, Finset.mem_insert_self b s, h⟩
    · obtain ⟨Q, hQs, haQ⟩ := ih h
      exact ⟨Q, Finset.mem_insert_of_mem hQs, haQ⟩

private lemma prod_irreducibles_props {F : Type} [Field F] {G : Polynomial F}
    {S : Finset (Polynomial F)} (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P ∧ P ∣ G) :
    ∀ T ⊆ S,
      (∏ P ∈ T, P).Monic ∧ (∏ P ∈ T, P) ∣ G ∧ Squarefree (∏ P ∈ T, P) ∧
        UniqueFactorizationMonoid.moebius (∏ P ∈ T, P) = (-1 : ℤ) ^ T.card := by
  intro T hTS
  induction T using Finset.induction_on with
  | empty =>
    simp [Polynomial.monic_one]
  | @insert a t ha ih =>
    have ha_props := hS a (hTS (Finset.mem_insert_self a t))
    have ht_sub : t ⊆ S := Finset.Subset.trans (Finset.subset_insert a t) hTS
    obtain ⟨hm_t, hdvd_t, hsq_t, hmu_t⟩ := ih ht_sub
    have hnd : ¬ a ∣ ∏ P ∈ t, P := by
      intro hdvd
      obtain ⟨Q, hQt, haQ⟩ := irreducible_dvd_finset_prod ha_props.2.1 hdvd
      have hQ_props := hS Q (ht_sub hQt)
      exact ha ((monic_irreducible_eq_of_dvd ha_props.1 ha_props.2.1 hQ_props.1 hQ_props.2.1 haQ) ▸ hQt)
    have hcop : IsCoprime a (∏ P ∈ t, P) := ha_props.2.1.coprime_iff_not_dvd.mpr hnd
    rw [Finset.prod_insert ha]
    refine ⟨ha_props.1.mul hm_t, hcop.mul_dvd ha_props.2.2 hdvd_t,
      squarefree_mul_iff.mpr ⟨hcop.isRelPrime, ha_props.2.1.squarefree, hsq_t⟩, ?_⟩
    rw [hcop.isRelPrime.moebius_mul, ha_props.2.1.moebius_eq, hmu_t, Finset.card_insert_of_notMem ha,
      pow_succ]
    ring

private lemma mobius_coprime_indicator {F : Type} [Field F] [Fintype F]
    (w c : Polynomial F) (hc : c.Monic) :
    (∑ B ∈ (lvDivs F c).filter (fun B => B ∣ w), (UniqueFactorizationMonoid.moebius B : ℂ)) =
      if IsCoprime w c then 1 else 0 := by
  let g0 := EuclideanDomain.gcd w c
  have hg0_ne : g0 ≠ 0 := fun h0 => hc.ne_zero (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right w c))
  let G := normalize g0
  have hG_mon : G.Monic := Polynomial.monic_normalize hg0_ne
  have hG_dvd_w : G ∣ w := normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_left w c)
  have hG_dvd_c : G ∣ c := normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_right w c)
  have hG_iff : ∀ B : Polynomial F, B ∣ c ∧ B ∣ w ↔ B ∣ G := fun B =>
    ⟨fun ⟨hBc, hBw⟩ => dvd_normalize_iff.mpr (EuclideanDomain.dvd_gcd hBw hBc),
      fun hBG => ⟨hBG.trans hG_dvd_c, hBG.trans hG_dvd_w⟩⟩
  have hfilt_eq : (lvDivs F c).filter (fun B => B ∣ w) = lvDivs F G := by
    ext B
    rw [Finset.mem_filter, mem_divs_iff hc.ne_zero, mem_divs_iff hG_mon.ne_zero]
    constructor
    · rintro ⟨⟨hBm, hBc⟩, hBw⟩
      exact ⟨hBm, (hG_iff B).mp ⟨hBc, hBw⟩⟩
    · rintro ⟨hBm, hBG⟩
      exact ⟨⟨hBm, ((hG_iff B).mpr hBG).1⟩, ((hG_iff B).mpr hBG).2⟩
  rw [hfilt_eq]
  have hcop_iff : IsCoprime w c ↔ G = 1 := by
    constructor
    · rintro ⟨u, v, huv⟩
      have hdvd1 : G ∣ 1 := by
        rw [← huv]
        exact dvd_add (dvd_mul_of_dvd_right hG_dvd_w u) (dvd_mul_of_dvd_right hG_dvd_c v)
      have hdeg0 : G.natDegree = 0 := by
        have hle := Polynomial.natDegree_le_of_dvd hdvd1 one_ne_zero
        rw [Polynomial.natDegree_one] at hle
        exact Nat.eq_zero_of_le_zero hle
      exact Polynomial.eq_one_of_monic_natDegree_zero hG_mon hdeg0
    · intro hG1
      have hunit : IsUnit g0 :=
        (associated_normalize g0).isUnit_iff.mpr (by
          change IsUnit G
          rw [hG1]
          exact isUnit_one)
      let u : (Polynomial F)ˣ := hunit.unit
      have hu : (u : Polynomial F) = g0 := hunit.unit_spec
      have hbez := EuclideanDomain.gcd_eq_gcd_ab w c
      refine ⟨(u⁻¹ : (Polynomial F)ˣ) * EuclideanDomain.gcdA w c,
        (u⁻¹ : (Polynomial F)ˣ) * EuclideanDomain.gcdB w c, ?_⟩
      calc ((u⁻¹ : (Polynomial F)ˣ) : Polynomial F) * EuclideanDomain.gcdA w c * w +
            ((u⁻¹ : (Polynomial F)ˣ) : Polynomial F) * EuclideanDomain.gcdB w c * c
          = ((u⁻¹ : (Polynomial F)ˣ) : Polynomial F) *
              (w * EuclideanDomain.gcdA w c + c * EuclideanDomain.gcdB w c) := by ring
        _ = ((u⁻¹ : (Polynomial F)ˣ) : Polynomial F) * g0 := by rw [← hbez]
        _ = ((u⁻¹ : (Polynomial F)ˣ) : Polynomial F) * u := by rw [hu]
        _ = 1 := congrArg Units.val (inv_mul_cancel u)
  let S := (UniqueFactorizationMonoid.normalizedFactors G).toFinset
  have hS_props : ∀ P ∈ S, P.Monic ∧ Irreducible P ∧ P ∣ G := by
    intro P hP
    rw [Multiset.mem_toFinset] at hP
    have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor P hP
    have hnorm := UniqueFactorizationMonoid.normalize_normalized_factor P hP
    have hdvd : P ∣ G := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP
    exact ⟨hnorm ▸ Polynomial.monic_normalize hirr.ne_zero, hirr, hdvd⟩
  have hsum_int : (∑ B ∈ lvDivs F G, UniqueFactorizationMonoid.moebius B) =
      ∑ T ∈ S.powerset, (-1 : ℤ) ^ T.card := by
    have hsq_only : (∑ B ∈ lvDivs F G, UniqueFactorizationMonoid.moebius B) =
        ∑ B ∈ (lvDivs F G).filter Squarefree, UniqueFactorizationMonoid.moebius B := by
      rw [← Finset.sum_filter_add_sum_filter_not (lvDivs F G) Squarefree]
      have hz : ∑ B ∈ (lvDivs F G).filter (fun B => ¬ Squarefree B),
          UniqueFactorizationMonoid.moebius B = 0 := by
        refine Finset.sum_eq_zero fun B hB => ?_
        exact UniqueFactorizationMonoid.moebius_of_not_squarefree (Finset.mem_filter.mp hB).2
      linarith
    rw [hsq_only]
    symm
    refine Finset.sum_bij (fun T _ => ∏ P ∈ T, P) ?_ ?_ ?_ ?_
    · intro T hT
      have hTS := Finset.mem_powerset.mp hT
      obtain ⟨hmT, hdvdT, hsqT, _⟩ := prod_irreducibles_props hS_props T hTS
      exact Finset.mem_filter.mpr ⟨(mem_divs_iff hG_mon.ne_zero).mpr ⟨hmT, hdvdT⟩, hsqT⟩
    · intro T1 hT1 T2 hT2 heq
      have h1S := Finset.mem_powerset.mp hT1
      have h2S := Finset.mem_powerset.mp hT2
      ext a
      constructor
      · intro ha1
        have ha_props := hS_props a (h1S ha1)
        have ha_dvd : a ∣ ∏ P ∈ T2, P := heq ▸ Finset.dvd_prod_of_mem _ ha1
        obtain ⟨Q, hQ2, haQ⟩ := irreducible_dvd_finset_prod ha_props.2.1 ha_dvd
        have hQ_props := hS_props Q (h2S hQ2)
        exact (monic_irreducible_eq_of_dvd ha_props.1 ha_props.2.1 hQ_props.1 hQ_props.2.1 haQ) ▸ hQ2
      · intro ha2
        have ha_props := hS_props a (h2S ha2)
        have ha_dvd : a ∣ ∏ P ∈ T1, P := heq.symm ▸ Finset.dvd_prod_of_mem _ ha2
        obtain ⟨Q, hQ1, haQ⟩ := irreducible_dvd_finset_prod ha_props.2.1 ha_dvd
        have hQ_props := hS_props Q (h1S hQ1)
        exact (monic_irreducible_eq_of_dvd ha_props.1 ha_props.2.1 hQ_props.1 hQ_props.2.1 haQ) ▸ hQ1
    · intro B hB
      rw [Finset.mem_filter, mem_divs_iff hG_mon.ne_zero] at hB
      rcases hB with ⟨⟨hBm, hBG⟩, hBsq⟩
      obtain ⟨_, hBprod⟩ := monic_prod_of_mem_normalizedFactors hBm hBsq
      let T := (UniqueFactorizationMonoid.normalizedFactors B).toFinset
      have hTS : T ⊆ S := by
        intro P hP
        rw [Multiset.mem_toFinset] at hP ⊢
        have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor P hP
        have hnorm := UniqueFactorizationMonoid.normalize_normalized_factor P hP
        have hPdvdG : P ∣ G := (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP).trans hBG
        exact (UniqueFactorizationMonoid.mem_normalizedFactors_iff' hG_mon.ne_zero).mpr
          ⟨hirr, hnorm, hPdvdG⟩
      exact ⟨T, Finset.mem_powerset.mpr hTS, hBprod⟩
    · intro T hT
      exact (prod_irreducibles_props hS_props T (Finset.mem_powerset.mp hT)).2.2.2.symm
  rw [sum_powerset_neg_one S] at hsum_int
  have hS_empty : S = ∅ ↔ G = 1 := by
    constructor
    · intro hSe
      have hnf0 : UniqueFactorizationMonoid.normalizedFactors G = 0 := by
        by_contra hne
        obtain ⟨P, hP⟩ := Multiset.exists_mem_of_ne_zero hne
        have : P ∈ S := Multiset.mem_toFinset.mpr hP
        rw [hSe] at this
        exact Finset.notMem_empty P this
      have hprod := UniqueFactorizationMonoid.prod_normalizedFactors hG_mon.ne_zero
      rw [hnf0, Multiset.prod_zero] at hprod
      exact Polynomial.eq_of_monic_of_associated hG_mon Polynomial.monic_one hprod.symm
    · intro hG1
      dsimp only [S]
      rw [hG1, UniqueFactorizationMonoid.normalizedFactors_one]
      rfl
  have hcast := congrArg (Int.cast : ℤ → ℂ) hsum_int
  push_cast at hcast
  rw [hcast, hcop_iff]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hS_empty.mp h1) h2
  · exact absurd (hS_empty.mpr h2) h1
  · rfl

private lemma mul_mkV_sum {F : Type} [Field F] [Fintype F]
    {B c' : Polynomial F} (hB : B.Monic) (_hc' : c'.Monic) {k : ℕ}
    (hk : k = B.natDegree + c'.natDegree) (g : (Fin k → F) → ℂ) :
    (∑ y ∈ (Finset.univ : Finset (Fin k → F)).filter (fun y => B ∣ lvMkV F k y), g y) =
      ∑ y' : Fin c'.natDegree → F, g (lvRead k (B * lvMkV F c'.natDegree y')) := by
  have hdeg_lt : ∀ y' : Fin c'.natDegree → F,
      (B * lvMkV F c'.natDegree y').natDegree < k ∨ B * lvMkV F c'.natDegree y' = 0 := by
    intro y'
    by_cases h0 : lvMkV F c'.natDegree y' = 0
    · right; rw [h0, mul_zero]
    · left
      have hc'pos : 0 < c'.natDegree := by
        by_contra hc0
        exact h0 (lvMkV_of_deg_zero (by omega) y')
      have hy'deg := mkV_natDegree_lt c'.natDegree y' hc'pos
      rw [Polynomial.natDegree_mul hB.ne_zero h0, hk]
      omega
  have hk_pos : ∀ y' : Fin c'.natDegree → F, 0 < k ∨ B * lvMkV F c'.natDegree y' = 0 := by
    intro y'
    by_cases h0 : lvMkV F c'.natDegree y' = 0
    · right; rw [h0, mul_zero]
    · left
      have : 0 < c'.natDegree := by
        by_contra hc0
        exact h0 (lvMkV_of_deg_zero (by omega) y')
      omega
  symm
  refine Finset.sum_bij (fun y' _ => lvRead k (B * lvMkV F c'.natDegree y')) ?_ ?_ ?_ ?_
  · intro y' _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [mkV_read k _ (hdeg_lt y') (hk_pos y')]
    exact dvd_mul_right B _
  · intro y1 _ y2 _ heq
    have hpoly := congrArg (lvMkV F k) heq
    rw [mkV_read k _ (hdeg_lt y1) (hk_pos y1), mkV_read k _ (hdeg_lt y2) (hk_pos y2)] at hpoly
    exact mkV_inj c'.natDegree (mul_left_cancel₀ hB.ne_zero hpoly)
  · intro y hy
    rw [Finset.mem_filter] at hy
    obtain ⟨Q, hQ⟩ := hy.2
    have hQ_deg : Q.natDegree < c'.natDegree ∨ Q = 0 := by
      by_cases hQ0 : Q = 0
      · exact Or.inr hQ0
      · left
        have hkpos : 0 < k := by
          have : B * Q ≠ 0 := mul_ne_zero hB.ne_zero hQ0
          rw [← hQ] at this
          by_contra hk0
          exact this (lvMkV_of_deg_zero (by omega) y)
        have hvy := mkV_natDegree_lt k y hkpos
        rw [hQ, Polynomial.natDegree_mul hB.ne_zero hQ0, hk] at hvy
        omega
    have hc'_pos : 0 < c'.natDegree ∨ Q = 0 := by
      rcases hQ_deg with h | hQ0
      · exact Or.inl (by omega)
      · exact Or.inr hQ0
    refine ⟨lvRead c'.natDegree Q, Finset.mem_univ _, ?_⟩
    rw [mkV_read c'.natDegree Q hQ_deg hc'_pos, ← hQ]
    have hvy_deg : (lvMkV F k y).natDegree < k ∨ lvMkV F k y = 0 := by
      by_cases h0 : lvMkV F k y = 0
      · exact Or.inr h0
      · left
        have hkpos : 0 < k := by
          by_contra hk0
          exact h0 (lvMkV_of_deg_zero (by omega) y)
        exact mkV_natDegree_lt k y hkpos
    have hky : 0 < k ∨ lvMkV F k y = 0 := by
      rcases hvy_deg with h | h0
      · exact Or.inl (by omega)
      · exact Or.inr h0
    exact mkV_inj k (mkV_read k (lvMkV F k y) hvy_deg hky)
  · intro _ _; rfl

private lemma mul_mkV_read_eq {F : Type} [Field F]
    {B c' : Polynomial F} (hB : B.Monic) (k : ℕ) (hk : k = B.natDegree + c'.natDegree)
    (y' : Fin c'.natDegree → F) :
    lvMkV F k (lvRead k (B * lvMkV F c'.natDegree y')) = B * lvMkV F c'.natDegree y' := by
  by_cases h0 : lvMkV F c'.natDegree y' = 0
  · rw [h0, mul_zero]
    dsimp only [lvMkV]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [lvRead]
  · have hc'pos : 0 < c'.natDegree := by
      by_contra hc0
      exact h0 (lvMkV_of_deg_zero (by omega) y')
    have hdeg_lt : (B * lvMkV F c'.natDegree y').natDegree < k := by
      rw [Polynomial.natDegree_mul hB.ne_zero h0, hk]
      have := mkV_natDegree_lt c'.natDegree y' hc'pos
      omega
    exact mkV_read k _ (Or.inl hdeg_lt) (Or.inl (by omega))

private lemma divMod_mkV_sum {F : Type} [Field F] [Fintype F]
    {c' : Polynomial F} (hc' : c'.Monic) (Bdeg k : ℕ) (hk : k = Bdeg + c'.natDegree)
    (g : (Fin k → F) → ℂ) :
    (∑ x : Fin k → F, g x) =
      ∑ x' : Fin c'.natDegree → F, ∑ z : Fin Bdeg → F,
        g (lvRead k (lvMkV F c'.natDegree x' + c' * lvMkV F Bdeg z)) := by
  have hdeg_fwd : ∀ x' : Fin c'.natDegree → F, ∀ z : Fin Bdeg → F,
      (lvMkV F c'.natDegree x' + c' * lvMkV F Bdeg z).natDegree < k ∨
        lvMkV F c'.natDegree x' + c' * lvMkV F Bdeg z = 0 := by
    intro x' z
    by_cases h0 : lvMkV F c'.natDegree x' + c' * lvMkV F Bdeg z = 0
    · exact Or.inr h0
    · left
      have hdeg_lt : (lvMkV F c'.natDegree x' + c' * lvMkV F Bdeg z).degree < (k : WithBot ℕ) := by
        refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
        · have hle : c'.natDegree ≤ k := by omega
          exact (mkV_degree_lt c'.natDegree x').trans_le (WithBot.coe_le_coe.mpr hle)
        · refine (Polynomial.degree_mul_le _ _).trans_lt ?_
          rw [Polynomial.degree_eq_natDegree hc'.ne_zero]
          have h1 := mkV_degree_lt Bdeg z
          have h2 := WithBot.add_lt_add_left (WithBot.coe_ne_bot (a := c'.natDegree)) h1
          have hk_wb : (c'.natDegree : WithBot ℕ) + (Bdeg : WithBot ℕ) = (k : WithBot ℕ) := by
            norm_cast
            omega
          exact h2.trans_eq hk_wb
      exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr hdeg_lt
  have hk_fwd : ∀ x' : Fin c'.natDegree → F, ∀ z : Fin Bdeg → F,
      0 < k ∨ lvMkV F c'.natDegree x' + c' * lvMkV F Bdeg z = 0 := by
    intro x' z
    rcases hdeg_fwd x' z with h | h
    · exact Or.inl (by omega)
    · exact Or.inr h
  rw [← Fintype.sum_prod_type']
  symm
  refine Finset.sum_bij
    (fun p _ => lvRead k (lvMkV F c'.natDegree p.1 + c' * lvMkV F Bdeg p.2))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · rintro ⟨x1, z1⟩ _ ⟨x2, z2⟩ _ heq
    have hpoly := congrArg (lvMkV F k) heq
    rw [mkV_read k _ (hdeg_fwd x1 z1) (hk_fwd x1 z1),
      mkV_read k _ (hdeg_fwd x2 z2) (hk_fwd x2 z2)] at hpoly
    have hdeg1 : (lvMkV F c'.natDegree x1).degree < c'.degree := by
      rw [Polynomial.degree_eq_natDegree hc'.ne_zero]; exact mkV_degree_lt c'.natDegree x1
    have hdeg2 : (lvMkV F c'.natDegree x2).degree < c'.degree := by
      rw [Polynomial.degree_eq_natDegree hc'.ne_zero]; exact mkV_degree_lt c'.natDegree x2
    have hmod1 : (lvMkV F c'.natDegree x1 + c' * lvMkV F Bdeg z1) %ₘ c' =
        lvMkV F c'.natDegree x1 := by
      have hdvd : c' ∣ (lvMkV F c'.natDegree x1 + c' * lvMkV F Bdeg z1) - lvMkV F c'.natDegree x1 :=
        ⟨lvMkV F Bdeg z1, by ring⟩
      rw [Polynomial.modByMonic_eq_of_dvd_sub hc' hdvd]
      exact (Polynomial.modByMonic_eq_self_iff hc').mpr hdeg1
    have hmod2 : (lvMkV F c'.natDegree x2 + c' * lvMkV F Bdeg z2) %ₘ c' =
        lvMkV F c'.natDegree x2 := by
      have hdvd : c' ∣ (lvMkV F c'.natDegree x2 + c' * lvMkV F Bdeg z2) - lvMkV F c'.natDegree x2 :=
        ⟨lvMkV F Bdeg z2, by ring⟩
      rw [Polynomial.modByMonic_eq_of_dvd_sub hc' hdvd]
      exact (Polynomial.modByMonic_eq_self_iff hc').mpr hdeg2
    have hmod := congrArg (fun P => P %ₘ c') hpoly
    rw [hmod1, hmod2] at hmod
    have hx_eq : x1 = x2 := mkV_inj c'.natDegree hmod
    subst hx_eq
    have hmul : c' * lvMkV F Bdeg z1 = c' * lvMkV F Bdeg z2 := add_left_cancel hpoly
    exact Prod.ext rfl (mkV_inj Bdeg (mul_left_cancel₀ hc'.ne_zero hmul))
  · intro x _
    have hdeg_mod : (lvMkV F k x %ₘ c').natDegree < c'.natDegree ∨ lvMkV F k x %ₘ c' = 0 := by
      by_cases hc0 : c' = 1
      · right; rw [hc0, Polynomial.modByMonic_one]
      · left; exact Polynomial.natDegree_modByMonic_lt _ hc' hc0
    have hc_mod : 0 < c'.natDegree ∨ lvMkV F k x %ₘ c' = 0 :=
      hdeg_mod.imp (fun h => by omega) id
    have hdeg_div : (lvMkV F k x /ₘ c').natDegree < Bdeg ∨ lvMkV F k x /ₘ c' = 0 := by
      by_cases hd0 : lvMkV F k x /ₘ c' = 0
      · exact Or.inr hd0
      · left
        have hrem := eq_sub_of_add_eq (Polynomial.modByMonic_add_div (lvMkV F k x) c')
        have hmul_eq : c' * (lvMkV F k x /ₘ c') = lvMkV F k x - lvMkV F k x %ₘ c' := by
          rw [hrem]
          ring
        have hlt_sub : (lvMkV F k x - lvMkV F k x %ₘ c').degree < (k : WithBot ℕ) := by
          refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt (mkV_degree_lt k x) ?_)
          by_cases h0 : lvMkV F k x %ₘ c' = 0
          · rw [h0, Polynomial.degree_zero]
            by_cases hk0 : k = 0
            · exfalso
              have hx0 : lvMkV F k x = 0 := lvMkV_of_deg_zero hk0 x
              rw [hx0, Polynomial.zero_divByMonic] at hd0
              exact hd0 rfl
            · exact WithBot.bot_lt_coe k
          · have hmd : (lvMkV F k x %ₘ c').natDegree < c'.natDegree := hdeg_mod.resolve_right h0
            rw [Polynomial.degree_eq_natDegree h0]
            exact Nat.cast_lt.mpr (lt_of_lt_of_le hmd (by omega))
        have hmul_ne : c' * (lvMkV F k x /ₘ c') ≠ 0 := mul_ne_zero hc'.ne_zero hd0
        have hmul_deg : (c' * (lvMkV F k x /ₘ c')).natDegree < k := by
          rw [hmul_eq]
          exact (Polynomial.natDegree_lt_iff_degree_lt (hmul_eq ▸ hmul_ne)).mpr hlt_sub
        rw [Polynomial.natDegree_mul hc'.ne_zero hd0] at hmul_deg
        omega
    have hB_div : 0 < Bdeg ∨ lvMkV F k x /ₘ c' = 0 :=
      hdeg_div.imp (fun h => by omega) id
    refine ⟨(lvRead c'.natDegree (lvMkV F k x %ₘ c'), lvRead Bdeg (lvMkV F k x /ₘ c')),
      Finset.mem_univ _, ?_⟩
    rw [mkV_read c'.natDegree _ hdeg_mod hc_mod, mkV_read Bdeg _ hdeg_div hB_div,
      Polynomial.modByMonic_add_div]
    apply mkV_inj k
    by_cases hx0 : lvMkV F k x = 0
    · rw [hx0]; dsimp only [lvMkV]; refine Finset.sum_eq_zero fun i _ => ?_; simp [lvRead]
    · have hkpos : 0 < k := by
        by_contra hk0
        exact hx0 (lvMkV_of_deg_zero (by omega) x)
      exact mkV_read k _ (Or.inl (mkV_natDegree_lt k x hkpos)) (Or.inl hkpos)
  · intro _ _; rfl

private lemma divMod_mkV_read_eq {F : Type} [Field F]
    {c' : Polynomial F} (hc' : c'.Monic) (Bdeg k : ℕ) (hk : k = Bdeg + c'.natDegree)
    (x' : Fin c'.natDegree → F) (z : Fin Bdeg → F) :
    lvMkV F k (lvRead k (lvMkV F c'.natDegree x' + c' * lvMkV F Bdeg z)) =
      lvMkV F c'.natDegree x' + c' * lvMkV F Bdeg z := by
  by_cases h0 : lvMkV F c'.natDegree x' + c' * lvMkV F Bdeg z = 0
  · rw [h0]
    dsimp only [lvMkV]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [lvRead]
  · have hdeg_lt : (lvMkV F c'.natDegree x' + c' * lvMkV F Bdeg z).degree < (k : WithBot ℕ) := by
      refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
      · have hle : c'.natDegree ≤ k := by omega
        exact (mkV_degree_lt c'.natDegree x').trans_le (WithBot.coe_le_coe.mpr hle)
      · refine (Polynomial.degree_mul_le _ _).trans_lt ?_
        rw [Polynomial.degree_eq_natDegree hc'.ne_zero]
        have h1 := mkV_degree_lt Bdeg z
        have h2 := WithBot.add_lt_add_left (WithBot.coe_ne_bot (a := c'.natDegree)) h1
        have hk_wb : (c'.natDegree : WithBot ℕ) + (Bdeg : WithBot ℕ) = (k : WithBot ℕ) := by
          norm_cast
          omega
        exact h2.trans_eq hk_wb
    have hnat : (lvMkV F c'.natDegree x' + c' * lvMkV F Bdeg z).natDegree < k :=
      (Polynomial.natDegree_lt_iff_degree_lt h0).mpr hdeg_lt
    exact mkV_read k _ (Or.inl hnat) (Or.inl (by omega))

private lemma unit_sieve {F : Type} [Field F] [Fintype F] (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    (c H m l : Polynomial F) (hc : c.Monic) (hH : H ≠ 0) :
    lvKl F ψ c (H * m) l =
      ∑ B ∈ (lvDivs F H).filter (fun B => B ∣ c ∧ B ∣ m),
        (UniqueFactorizationMonoid.moebius B : ℂ) * (Fintype.card F : ℂ) ^ B.natDegree *
          lvU F ψ (c /ₘ B) (H /ₘ B) (m /ₘ B) l := by
  rw [← primitive_determinant ψ c H m l hc]
  have hstep1 :
      (∑ x : Fin c.natDegree → F, ∑ y : Fin c.natDegree → F,
        if c ∣ lvMkV F _ x * lvMkV F _ y - H ∧ IsCoprime (lvMkV F _ y) c then
          lvResChar F ψ c (m * lvMkV F _ x + l * lvMkV F _ y)
        else 0) =
      ∑ x : Fin c.natDegree → F, ∑ y : Fin c.natDegree → F,
        ∑ B ∈ (lvDivs F c).filter (fun B => B ∣ lvMkV F _ y),
          (UniqueFactorizationMonoid.moebius B : ℂ) *
            (if c ∣ lvMkV F _ x * lvMkV F _ y - H then
              lvResChar F ψ c (m * lvMkV F _ x + l * lvMkV F _ y)
            else 0) := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_mul, mobius_coprime_indicator (lvMkV F _ y) c hc]
    by_cases hc1 : IsCoprime (lvMkV F _ y) c <;> by_cases hc2 : c ∣ lvMkV F _ x * lvMkV F _ y - H <;>
      simp [hc1, hc2]
  rw [hstep1]
  have hswap1 :
      (∑ x : Fin c.natDegree → F, ∑ y : Fin c.natDegree → F,
        ∑ B ∈ (lvDivs F c).filter (fun B => B ∣ lvMkV F _ y),
          (UniqueFactorizationMonoid.moebius B : ℂ) *
            (if c ∣ lvMkV F _ x * lvMkV F _ y - H then
              lvResChar F ψ c (m * lvMkV F _ x + l * lvMkV F _ y)
            else 0)) =
      ∑ B ∈ (lvDivs F H).filter (fun B => B ∣ c),
        (UniqueFactorizationMonoid.moebius B : ℂ) *
          ∑ x : Fin c.natDegree → F, ∑ y ∈ (Finset.univ : Finset (Fin c.natDegree → F)).filter
            (fun y => B ∣ lvMkV F _ y),
            if c ∣ lvMkV F _ x * lvMkV F _ y - H then
              lvResChar F ψ c (m * lvMkV F _ x + l * lvMkV F _ y)
            else 0 := by
    have hsplit_inner : ∀ (x y : Fin c.natDegree → F),
        (∑ B ∈ (lvDivs F c).filter (fun B => B ∣ lvMkV F _ y),
          (UniqueFactorizationMonoid.moebius B : ℂ) *
            (if c ∣ lvMkV F _ x * lvMkV F _ y - H then
              lvResChar F ψ c (m * lvMkV F _ x + l * lvMkV F _ y)
            else 0)) =
        ∑ B ∈ (lvDivs F H).filter (fun B => B ∣ c),
          if B ∣ lvMkV F _ y then
            (UniqueFactorizationMonoid.moebius B : ℂ) *
              (if c ∣ lvMkV F _ x * lvMkV F _ y - H then
                lvResChar F ψ c (m * lvMkV F _ x + l * lvMkV F _ y)
              else 0)
          else 0 := by
      intro x y
      by_cases hdvd : c ∣ lvMkV F _ x * lvMkV F _ y - H
      · simp only [hdvd, ↓reduceIte]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext B
        simp only [Finset.mem_filter, mem_divs_iff hc.ne_zero, mem_divs_iff hH]
        constructor
        · rintro ⟨⟨hBm, hBc⟩, hBy⟩
          have hBH : B ∣ H := by
            have h1 := hBc.trans hdvd
            have h2 := dvd_mul_of_dvd_right hBy (lvMkV F _ x)
            have hsub : H = lvMkV F _ x * lvMkV F _ y - (lvMkV F _ x * lvMkV F _ y - H) := by ring
            rw [hsub]
            exact dvd_sub h2 h1
          exact ⟨⟨⟨hBm, hBH⟩, hBc⟩, hBy⟩
        · rintro ⟨⟨⟨hBm, _⟩, hBc⟩, hBy⟩
          exact ⟨⟨hBm, hBc⟩, hBy⟩
      · simp [hdvd]
    simp_rw [hsplit_inner]
    have hswap_yz : ∀ x : Fin c.natDegree → F,
        (∑ y : Fin c.natDegree → F, ∑ B ∈ (lvDivs F H).filter (fun B => B ∣ c),
          if B ∣ lvMkV F _ y then
            (UniqueFactorizationMonoid.moebius B : ℂ) *
              (if c ∣ lvMkV F _ x * lvMkV F _ y - H then
                lvResChar F ψ c (m * lvMkV F _ x + l * lvMkV F _ y)
              else 0)
          else 0) =
        ∑ B ∈ (lvDivs F H).filter (fun B => B ∣ c), ∑ y : Fin c.natDegree → F,
          if B ∣ lvMkV F _ y then
            (UniqueFactorizationMonoid.moebius B : ℂ) *
              (if c ∣ lvMkV F _ x * lvMkV F _ y - H then
                lvResChar F ψ c (m * lvMkV F _ x + l * lvMkV F _ y)
              else 0)
          else 0 := fun _ => Finset.sum_comm
    simp_rw [hswap_yz]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B _ => ?_
    have hmove : ∀ x : Fin c.natDegree → F,
        (∑ y : Fin c.natDegree → F,
          if B ∣ lvMkV F _ y then
            (UniqueFactorizationMonoid.moebius B : ℂ) *
              (if c ∣ lvMkV F _ x * lvMkV F _ y - H then
                lvResChar F ψ c (m * lvMkV F _ x + l * lvMkV F _ y)
              else 0)
          else 0) =
        (UniqueFactorizationMonoid.moebius B : ℂ) *
          ∑ y ∈ (Finset.univ : Finset (Fin c.natDegree → F)).filter (fun y => B ∣ lvMkV F _ y),
            if c ∣ lvMkV F _ x * lvMkV F _ y - H then
              lvResChar F ψ c (m * lvMkV F _ x + l * lvMkV F _ y)
            else 0 := by
      intro x
      rw [← Finset.sum_filter, Finset.mul_sum]
    simp_rw [hmove]
    rw [← Finset.mul_sum]
  rw [hswap1]
  have htermB : ∀ B ∈ (lvDivs F H).filter (fun B => B ∣ c),
      (UniqueFactorizationMonoid.moebius B : ℂ) *
        (∑ x : Fin c.natDegree → F, ∑ y ∈ (Finset.univ : Finset (Fin c.natDegree → F)).filter
          (fun y => B ∣ lvMkV F _ y),
          if c ∣ lvMkV F _ x * lvMkV F _ y - H then
            lvResChar F ψ c (m * lvMkV F _ x + l * lvMkV F _ y)
          else 0) =
      if B ∣ m then
        (UniqueFactorizationMonoid.moebius B : ℂ) * (Fintype.card F : ℂ) ^ B.natDegree *
          lvU F ψ (c /ₘ B) (H /ₘ B) (m /ₘ B) l
      else 0 := by
    intro B hB
    rw [Finset.mem_filter, mem_divs_iff hH] at hB
    rcases hB with ⟨⟨hBm, hBH⟩, hBc⟩
    let c' := c /ₘ B
    let H' := H /ₘ B
    have hc_eq : B * c' = c := by
      have hdv := Polynomial.modByMonic_add_div c B
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd hBm).mpr hBc, zero_add] at hdv
      exact hdv
    have hH_eq : B * H' = H := by
      have hdv := Polynomial.modByMonic_add_div H B
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd hBm).mpr hBH, zero_add] at hdv
      exact hdv
    have hc'_mon : c'.Monic := hBm.of_mul_monic_left (hc_eq.symm ▸ hc)
    have hdeg_eq : c.natDegree = B.natDegree + c'.natDegree := by
      rw [← hc_eq, Polynomial.natDegree_mul hBm.ne_zero hc'_mon.ne_zero]
    have hy_step : ∀ x : Fin c.natDegree → F,
        (∑ y ∈ (Finset.univ : Finset (Fin c.natDegree → F)).filter (fun y => B ∣ lvMkV F _ y),
          if c ∣ lvMkV F _ x * lvMkV F _ y - H then
            lvResChar F ψ c (m * lvMkV F _ x + l * lvMkV F _ y)
          else 0) =
        ∑ y' : Fin c'.natDegree → F,
          if c' ∣ lvMkV F _ x * lvMkV F c'.natDegree y' - H' then
            lvResChar F ψ c (m * lvMkV F _ x) * lvResChar F ψ c' (l * lvMkV F c'.natDegree y')
          else 0 := by
      intro x
      rw [mul_mkV_sum hBm hc'_mon hdeg_eq]
      refine Finset.sum_congr rfl fun y' _ => ?_
      rw [mul_mkV_read_eq hBm c.natDegree hdeg_eq y']
      have hsub_mul : lvMkV F _ x * (B * lvMkV F c'.natDegree y') - H =
          B * (lvMkV F _ x * lvMkV F c'.natDegree y' - H') := by
        rw [← hH_eq]
        ring
      have hdvd_iff : c ∣ lvMkV F _ x * (B * lvMkV F c'.natDegree y') - H ↔
          c' ∣ lvMkV F _ x * lvMkV F c'.natDegree y' - H' := by
        rw [hsub_mul, show (c ∣ B * (lvMkV F _ x * lvMkV F c'.natDegree y' - H')) =
            (B * c' ∣ B * (lvMkV F _ x * lvMkV F c'.natDegree y' - H')) by rw [hc_eq]]
        exact mul_dvd_mul_iff_left hBm.ne_zero
      split_ifs with h1 h2 h2
      · have hres_y : lvResChar F ψ c (l * (B * lvMkV F c'.natDegree y')) =
            lvResChar F ψ c' (l * lvMkV F c'.natDegree y') := by
          rw [show l * (B * lvMkV F c'.natDegree y') = B * (l * lvMkV F c'.natDegree y') by ring]
          rw [show lvResChar F ψ c (B * (l * lvMkV F c'.natDegree y')) =
              lvResChar F ψ (B * c') (B * (l * lvMkV F c'.natDegree y')) by rw [hc_eq]]
          exact resChar_descent ψ B c' _ hBm hc'_mon
        rw [resChar_add, hres_y]
      · exact absurd (hdvd_iff.mp h1) h2
      · exact absurd (hdvd_iff.mpr h2) h1
      · rfl
    simp_rw [hy_step]
    rw [divMod_mkV_sum hc'_mon B.natDegree c.natDegree hdeg_eq]
    have hx_inner : ∀ x' : Fin c'.natDegree → F,
        (∑ z : Fin B.natDegree → F, ∑ y' : Fin c'.natDegree → F,
          if c' ∣ lvMkV F c.natDegree (lvRead c.natDegree (lvMkV F c'.natDegree x' + c' * lvMkV F B.natDegree z)) *
              lvMkV F c'.natDegree y' - H' then
            lvResChar F ψ c (m * lvMkV F c.natDegree (lvRead c.natDegree (lvMkV F c'.natDegree x' + c' * lvMkV F B.natDegree z))) *
              lvResChar F ψ c' (l * lvMkV F c'.natDegree y')
          else 0) =
        if B ∣ m then
          (Fintype.card F : ℂ) ^ B.natDegree *
            ∑ y' : Fin c'.natDegree → F,
              if c' ∣ lvMkV F c'.natDegree x' * lvMkV F c'.natDegree y' - H' then
                lvResChar F ψ c' ((m /ₘ B) * lvMkV F c'.natDegree x' + l * lvMkV F c'.natDegree y')
              else 0
        else 0 := by
      intro x'
      have hterm_z : ∀ z : Fin B.natDegree → F, ∀ y' : Fin c'.natDegree → F,
          (if c' ∣ lvMkV F c.natDegree (lvRead c.natDegree (lvMkV F c'.natDegree x' + c' * lvMkV F B.natDegree z)) *
              lvMkV F c'.natDegree y' - H' then
            lvResChar F ψ c (m * lvMkV F c.natDegree (lvRead c.natDegree (lvMkV F c'.natDegree x' + c' * lvMkV F B.natDegree z))) *
              lvResChar F ψ c' (l * lvMkV F c'.natDegree y')
          else 0) =
          (if c' ∣ lvMkV F c'.natDegree x' * lvMkV F c'.natDegree y' - H' then
            lvResChar F ψ c' (l * lvMkV F c'.natDegree y') *
              lvResChar F ψ c (m * (lvMkV F c'.natDegree x' + c' * lvMkV F B.natDegree z))
          else 0) := by
        intro z y'
        rw [divMod_mkV_read_eq hc'_mon B.natDegree c.natDegree hdeg_eq x' z]
        have hdvd_eq : c' ∣ (lvMkV F c'.natDegree x' + c' * lvMkV F B.natDegree z) *
            lvMkV F c'.natDegree y' - H' ↔
            c' ∣ lvMkV F c'.natDegree x' * lvMkV F c'.natDegree y' - H' := by
          have hsub : (lvMkV F c'.natDegree x' + c' * lvMkV F B.natDegree z) *
              lvMkV F c'.natDegree y' - H' =
              (lvMkV F c'.natDegree x' * lvMkV F c'.natDegree y' - H') +
                c' * (lvMkV F B.natDegree z * lvMkV F c'.natDegree y') := by ring
          rw [hsub]
          exact dvd_add_left (dvd_mul_right c' _)
        split_ifs with h1 h2 h2
        · ring
        · exact absurd (hdvd_eq.mp h1) h2
        · exact absurd (hdvd_eq.mpr h2) h1
        · rfl
      simp_rw [hterm_z]
      rw [Finset.sum_comm]
      have hfactor : ∀ y' : Fin c'.natDegree → F,
          (∑ z : Fin B.natDegree → F,
            if c' ∣ lvMkV F c'.natDegree x' * lvMkV F c'.natDegree y' - H' then
              lvResChar F ψ c' (l * lvMkV F c'.natDegree y') *
                lvResChar F ψ c (m * (lvMkV F c'.natDegree x' + c' * lvMkV F B.natDegree z))
            else 0) =
          if B ∣ m then
            (Fintype.card F : ℂ) ^ B.natDegree *
              if c' ∣ lvMkV F c'.natDegree x' * lvMkV F c'.natDegree y' - H' then
                lvResChar F ψ c' ((m /ₘ B) * lvMkV F c'.natDegree x' + l * lvMkV F c'.natDegree y')
              else 0
          else 0 := by
        intro y'
        by_cases hcond : c' ∣ lvMkV F c'.natDegree x' * lvMkV F c'.natDegree y' - H'
        · simp only [hcond, ↓reduceIte, ← Finset.mul_sum]
          rw [← hc_eq, lift_orthogonality ψ hψ B c' (lvMkV F c'.natDegree x') m hBm hc'_mon]
          split_ifs with hBm_dvd
          · rw [resChar_add]
            ring
          · simp
        · simp [hcond]
      simp_rw [hfactor]
      split_ifs with hBm_dvd
      · rw [← Finset.mul_sum]
      · simp
    simp_rw [hx_inner]
    split_ifs with hBm_dvd
    · dsimp only [lvU, c', H']
      rw [← Finset.mul_sum, mul_assoc]
    · simp
  rw [Finset.sum_congr rfl htermB, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext B
  simp only [Finset.mem_filter]
  tauto

end

end Conjectures.TwinPrimes.OddspecLevelSieveAux

open Finset Polynomial Classical Conjectures.TwinPrimes.OddspecLevelSieveAux

theorem Conjectures.TwinPrimes.OddspecLevelSieve : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F] (ψ : AddChar F ℂ),
      Odd (Fintype.card F) → ψ ≠ 1 →
      let q : ℝ := (Fintype.card F : ℝ)
      let mkV : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
      let mkM : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        Polynomial.X ^ k + mkV k c
      let resChar : Polynomial F → Polynomial F → ℂ := fun c A =>
        ψ ((A %ₘ c).coeff (c.natDegree - 1))
      let modInv : Polynomial F → Polynomial F → Polynomial F := fun x c =>
        if h : IsCoprime x c then h.choose else 0
      let Kl : Polynomial F → Polynomial F → Polynomial F → ℂ := fun c a b =>
        ∑ x ∈ (Finset.univ : Finset (Fin c.natDegree → F)).filter
          (fun x => IsCoprime (mkV c.natDegree x) c),
          resChar c (a * mkV c.natDegree x + b * modInv (mkV c.natDegree x) c)
      let U : Polynomial F → Polynomial F → Polynomial F → Polynomial F → ℂ := fun c H m l =>
        ∑ x : Fin c.natDegree → F, ∑ y : Fin c.natDegree → F,
          if c ∣ mkV _ x * mkV _ y - H then resChar c (m * mkV _ x + l * mkV _ y) else 0
      let mu : Polynomial F → ℤ := fun f => UniqueFactorizationMonoid.moebius f
      let divs := fun H : Polynomial F =>
        (Finset.range (H.natDegree + 1)).biUnion fun k =>
          ((Finset.univ : Finset (Fin k → F)).image (mkM k)).filter (fun B => B ∣ H)
      let avg := fun (T : Polynomial F → Polynomial F → Polynomial F → Polynomial F → ℂ)
          (Q : Polynomial F) (d : ℕ) (H m l : Polynomial F) =>
        ∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => Q ∣ mkM d c), T (mkM d c) H m l
      ∀ (Q H m l : Polynomial F) (d : ℕ), Q.Monic → H ≠ 0 → IsCoprime Q H →
        avg (fun c h x y => Kl c (h*x) y) Q d H m l =
          ∑ B ∈ (divs H).filter (fun B => B ∣ m ∧ B.natDegree ≤ d),
            (mu B : ℂ) * (q : ℂ)^B.natDegree *
              avg U Q (d-B.natDegree) (H /ₘ B) (m /ₘ B) l) := by
  intro F _ _ ψ _ hψ q mkV mkM _resChar _modInv Kl U mu divs avg Q H m l d hQ hH hQH
  have hmkV_eq : mkV = lvMkV F := rfl
  have hmkM_eq : mkM = lvMkM F := rfl
  have hKl_eq : Kl = lvKl F ψ := rfl
  have hU_eq : U = lvU F ψ := rfl
  have hdivs_eq : divs = lvDivs F := rfl
  have havg_U : ∀ (Q0 : Polynomial F) (d0 : ℕ) (H0 m0 l0 : Polynomial F),
      avg U Q0 d0 H0 m0 l0 =
        ∑ c ∈ (Finset.univ : Finset (Fin d0 → F)).filter (fun c => Q0 ∣ lvMkM F d0 c),
          lvU F ψ (lvMkM F d0 c) H0 m0 l0 := by
    intro Q0 d0 H0 m0 l0
    dsimp only [avg]
    rw [hU_eq, hmkM_eq]
  dsimp only [avg]
  rw [hKl_eq, hmkM_eq, hdivs_eq]
  have hstep1 :
      (∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => Q ∣ lvMkM F d c),
        lvKl F ψ (lvMkM F d c) (H * m) l) =
      ∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => Q ∣ lvMkM F d c),
        ∑ B ∈ (lvDivs F H).filter (fun B => B ∣ lvMkM F d c ∧ B ∣ m),
          (mu B : ℂ) * (q : ℂ) ^ B.natDegree *
            lvU F ψ (lvMkM F d c /ₘ B) (H /ₘ B) (m /ₘ B) l := by
    refine Finset.sum_congr rfl fun c _ => ?_
    exact unit_sieve ψ hψ (lvMkM F d c) H m l (mkM_spec d c).1 hH
  rw [hstep1]
  have hswap :
      (∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => Q ∣ lvMkM F d c),
        ∑ B ∈ (lvDivs F H).filter (fun B => B ∣ lvMkM F d c ∧ B ∣ m),
          (mu B : ℂ) * (q : ℂ) ^ B.natDegree *
            lvU F ψ (lvMkM F d c /ₘ B) (H /ₘ B) (m /ₘ B) l) =
      ∑ B ∈ (lvDivs F H).filter (fun B => B ∣ m ∧ B.natDegree ≤ d),
        (mu B : ℂ) * (q : ℂ) ^ B.natDegree *
          ∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => Q ∣ lvMkM F d c ∧ B ∣ lvMkM F d c),
            lvU F ψ (lvMkM F d c /ₘ B) (H /ₘ B) (m /ₘ B) l := by
    have hsplit_inner : ∀ c : Fin d → F,
        (∑ B ∈ (lvDivs F H).filter (fun B => B ∣ lvMkM F d c ∧ B ∣ m),
          (mu B : ℂ) * (q : ℂ) ^ B.natDegree *
            lvU F ψ (lvMkM F d c /ₘ B) (H /ₘ B) (m /ₘ B) l) =
        ∑ B ∈ (lvDivs F H).filter (fun B => B ∣ m ∧ B.natDegree ≤ d),
          if B ∣ lvMkM F d c then
            (mu B : ℂ) * (q : ℂ) ^ B.natDegree *
              lvU F ψ (lvMkM F d c /ₘ B) (H /ₘ B) (m /ₘ B) l
          else 0 := by
      intro c
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext B
      simp only [Finset.mem_filter, mem_divs_iff hH]
      constructor
      · rintro ⟨⟨hBm, hBH⟩, hBc, hBm_dvd⟩
        have hdeg : B.natDegree ≤ d := by
          have := Polynomial.natDegree_le_of_dvd hBc (mkM_spec d c).1.ne_zero
          rw [(mkM_spec d c).2] at this
          exact this
        exact ⟨⟨⟨hBm, hBH⟩, hBm_dvd, hdeg⟩, hBc⟩
      · rintro ⟨⟨⟨hBm, hBH⟩, hBm_dvd, _⟩, hBc⟩
        exact ⟨⟨hBm, hBH⟩, hBc, hBm_dvd⟩
    simp_rw [hsplit_inner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [Finset.mul_sum]
    have hsplit_c :
        (∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => Q ∣ lvMkM F d c),
          if B ∣ lvMkM F d c then
            (mu B : ℂ) * (q : ℂ) ^ B.natDegree *
              lvU F ψ (lvMkM F d c /ₘ B) (H /ₘ B) (m /ₘ B) l
          else 0) =
        ∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter
            (fun c => Q ∣ lvMkM F d c ∧ B ∣ lvMkM F d c),
          (mu B : ℂ) * (q : ℂ) ^ B.natDegree *
            lvU F ψ (lvMkM F d c /ₘ B) (H /ₘ B) (m /ₘ B) l := by
      rw [← Finset.sum_filter, Finset.filter_filter]
    rw [hsplit_c, ← Finset.mul_sum]
  rw [hswap]
  refine Finset.sum_congr rfl fun B hB => ?_
  rw [hU_eq]
  congr 1
  rw [Finset.mem_filter, mem_divs_iff hH] at hB
  rcases hB with ⟨⟨hBm, hBH⟩, _, hBdeg⟩
  have hcopQB : IsCoprime Q B := by
    obtain ⟨u, v, huv⟩ := hQH
    obtain ⟨w, hw⟩ := hBH
    refine ⟨u, v * w, ?_⟩
    rw [← huv, hw]
    ring
  symm
  refine Finset.sum_bij (fun c' _ => lvRead d (B * lvMkM F (d - B.natDegree) c')) ?_ ?_ ?_ ?_
  · intro c' hc'
    rw [Finset.mem_filter] at hc' ⊢
    obtain ⟨hc'M, hc'deg⟩ := mkM_spec (d - B.natDegree) c'
    have hmul_mon : (B * lvMkM F (d - B.natDegree) c').Monic := hBm.mul hc'M
    have hmul_deg : (B * lvMkM F (d - B.natDegree) c').natDegree = d := by
      rw [Polynomial.natDegree_mul hBm.ne_zero hc'M.ne_zero, hc'deg]
      omega
    have hread : lvMkM F d (lvRead d (B * lvMkM F (d - B.natDegree) c')) =
        B * lvMkM F (d - B.natDegree) c' := mkM_read d _ hmul_mon hmul_deg
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [hread]
      exact dvd_mul_of_dvd_right hc'.2 B
    · rw [hread]
      exact dvd_mul_right B _
  · intro c1 _ c2 _ heq
    obtain ⟨hc1M, hc1deg⟩ := mkM_spec (d - B.natDegree) c1
    obtain ⟨hc2M, hc2deg⟩ := mkM_spec (d - B.natDegree) c2
    have h1 := mkM_read d (B * lvMkM F (d - B.natDegree) c1) (hBm.mul hc1M)
      (by rw [Polynomial.natDegree_mul hBm.ne_zero hc1M.ne_zero, hc1deg]; omega)
    have h2 := mkM_read d (B * lvMkM F (d - B.natDegree) c2) (hBm.mul hc2M)
      (by rw [Polynomial.natDegree_mul hBm.ne_zero hc2M.ne_zero, hc2deg]; omega)
    have hpoly := congrArg (lvMkM F d) heq
    rw [h1, h2] at hpoly
    exact mkM_inj (d - B.natDegree) (mul_left_cancel₀ hBm.ne_zero hpoly)
  · intro c hc
    rw [Finset.mem_filter] at hc
    rcases hc with ⟨_, hQc, hBc⟩
    let c'poly := lvMkM F d c /ₘ B
    have hc'poly_eq : B * c'poly = lvMkM F d c := by
      have hdv := Polynomial.modByMonic_add_div (lvMkM F d c) B
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd hBm).mpr hBc, zero_add] at hdv
      exact hdv
    obtain ⟨hcM, hcdeg⟩ := mkM_spec d c
    have hc'poly_mon : c'poly.Monic := hBm.of_mul_monic_left (hc'poly_eq.symm ▸ hcM)
    have hc'poly_deg : c'poly.natDegree = d - B.natDegree := by
      have hd := congrArg Polynomial.natDegree hc'poly_eq
      rw [Polynomial.natDegree_mul hBm.ne_zero hc'poly_mon.ne_zero, hcdeg] at hd
      omega
    have hQc' : Q ∣ c'poly := hcopQB.dvd_of_dvd_mul_left (hc'poly_eq.symm ▸ hQc)
    let c' := lvRead (d - B.natDegree) c'poly
    have hc'_read : lvMkM F (d - B.natDegree) c' = c'poly :=
      mkM_read (d - B.natDegree) c'poly hc'poly_mon hc'poly_deg
    refine ⟨c', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc'_read ▸ hQc'⟩, ?_⟩
    rw [hc'_read, hc'poly_eq]
    exact mkM_inj d (mkM_read d (lvMkM F d c) hcM hcdeg)
  · intro c' _
    obtain ⟨hc'M, hc'deg⟩ := mkM_spec (d - B.natDegree) c'
    have hmul_mon : (B * lvMkM F (d - B.natDegree) c').Monic := hBm.mul hc'M
    have hmul_deg : (B * lvMkM F (d - B.natDegree) c').natDegree = d := by
      rw [Polynomial.natDegree_mul hBm.ne_zero hc'M.ne_zero, hc'deg]
      omega
    rw [mkM_read d _ hmul_mon hmul_deg, Polynomial.mul_divByMonic_cancel_left _ hBm]

