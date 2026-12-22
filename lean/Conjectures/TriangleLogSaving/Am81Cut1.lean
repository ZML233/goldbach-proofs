import Mathlib

namespace Conjectures.TriangleLogSaving.Am81Cut1Proof

open scoped Classical

private noncomputable def Iset (P : Set ℕ) (n : ℕ) : Finset ℕ :=
  (Finset.Icc 2 n).filter (fun p => p ∈ P)

private noncomputable def Vset (P : Set ℕ) (n : ℕ) : Finset (Fin (n + 1) → Fin (n + 1)) :=
  (Finset.univ : Finset (Fin (n + 1) → Fin (n + 1))).filter
    (fun v => (∀ i, i.val ∉ Iset P n → v i = 0) ∧ (∏ i, i.val ^ (v i).val) = n)

private noncomputable def dFun (P : Set ℕ) (n : ℕ) : ℕ :=
  (Vset P n).card

private noncomputable def ΛFun (P : Set ℕ) (n : ℕ) : ℝ :=
  ∑ p ∈ Iset P n, ∑ j ∈ Finset.Icc 1 n, if p ^ j = n then Real.log p else 0

private lemma nat_le_two_pow (m : ℕ) : m ≤ 2 ^ m :=
  le_of_lt Nat.lt_two_pow_self

private lemma hprod_shift {n k p j : ℕ} (hk : k ≤ n) (hp : p ≤ n)
    (w : Fin (k + 1) → Fin (k + 1))
    (f : Fin (n + 1) → ℕ)
    (hf_p : f ⟨p, by omega⟩ = (if h : p < k + 1 then (w ⟨p, h⟩).val else 0) + j)
    (hf_ne : ∀ i : Fin (n + 1), i.val ≠ p → f i = if h : i.val < k + 1 then (w ⟨i.val, h⟩).val else 0) :
    (∏ i : Fin (n + 1), i.val ^ f i) = p ^ j * (∏ i : Fin (k + 1), i.val ^ (w i).val) := by
  set pIdx : Fin (n + 1) := ⟨p, by omega⟩
  set base := if h : p < k + 1 then (w ⟨p, h⟩).val else 0
  have h1 : (∏ i : Fin (n + 1), i.val ^ f i) =
      p ^ j * ∏ i : Fin (n + 1), i.val ^ (if h : i.val < k + 1 then (w ⟨i.val, h⟩).val else 0) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i => i.val ^ f i) (Finset.mem_univ pIdx)]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun i => i.val ^ (if h : i.val < k + 1 then (w ⟨i.val, h⟩).val else 0)) (Finset.mem_univ pIdx)]
    have hcongr : ∏ x ∈ Finset.univ.erase pIdx, x.val ^ f x =
        ∏ x ∈ Finset.univ.erase pIdx, x.val ^ (if h : x.val < k + 1 then (w ⟨x.val, h⟩).val else 0) := by
      refine Finset.prod_congr rfl fun x hx => ?_
      have hxp : x.val ≠ p := fun h => (Finset.mem_erase.mp hx).1 (by ext; exact h)
      rw [hf_ne x hxp]
    rw [hcongr]
    change p ^ f pIdx * _ = p ^ j * (p ^ base * _)
    rw [hf_p, pow_add, mul_comm (p ^ base) (p ^ j), mul_assoc]
  rw [h1]
  congr 1
  rw [← Finset.prod_subset (s₁ := Finset.univ.image (Fin.castLE (by omega : k + 1 ≤ n + 1))) (Finset.subset_univ _)]
  · rw [Finset.prod_image (fun _ _ _ _ h => Fin.castLE_injective _ h)]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [i.isLt]
  · intro x _ hx_not
    have hxk : ¬ x.val < k + 1 := fun hlt =>
      hx_not (Finset.mem_image.mpr ⟨⟨x.val, hlt⟩, Finset.mem_univ _, by ext; rfl⟩)
    simp [hxk]

private lemma dFun_one (P : Set ℕ) : dFun P 1 = 1 := by
  unfold dFun Vset
  have hI : Iset P 1 = ∅ := by
    ext x
    simp [Iset]
  have hV : (Finset.univ : Finset (Fin 2 → Fin 2)).filter
      (fun v => (∀ i, i.val ∉ Iset P 1 → v i = 0) ∧ (∏ i, i.val ^ (v i).val) = 1) =
      {fun _ => 0} := by
    ext v
    simp [hI]
    constructor
    · intro h
      funext i
      fin_cases i
      · exact h.1.1
      · exact h.1.2
    · intro h
      subst h
      simp
  rw [hV, Finset.card_singleton]

private lemma card_filter_le_eq_dFun (P : Set ℕ) (n p j : ℕ)
    (hn : 1 ≤ n) (hp : p ∈ Iset P n) (hj : j ∈ Finset.Icc 1 n) (hdvd : p ^ j ∣ n) :
    ((Vset P n).filter (fun v => j ≤ (v ⟨p, by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2; omega⟩).val)).card =
    dFun P (n / p ^ j) := by
  set pIdx : Fin (n + 1) := ⟨p, by
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2; omega⟩
  have hp2 : 2 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
  have hpP : p ∈ P := (Finset.mem_filter.mp hp).2
  have hpn : p ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
  set k := n / p ^ j
  have hpk : p ^ j * k = n := Nat.mul_div_cancel' hdvd
  have hpj_pos : 0 < p ^ j := by positivity
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 => by rw [hk0, mul_zero] at hpk; omega
  have hkn : k ≤ n := Nat.div_le_self n (p ^ j)
  let toFun : (Fin (n + 1) → Fin (n + 1)) → (Fin (k + 1) → Fin (k + 1)) := fun v i =>
    if hi : i.val = p then
      let val := (v pIdx).val - j
      if hval : val < k + 1 then ⟨val, hval⟩ else 0
    else
      let val := (v ⟨i.val, by omega⟩).val
      if hval : val < k + 1 then ⟨val, hval⟩ else 0
  let invFun : (Fin (k + 1) → Fin (k + 1)) → (Fin (n + 1) → Fin (n + 1)) := fun w i =>
    if hi : i.val = p then
      let base := if hk : p < k + 1 then (w ⟨p, hk⟩).val else 0
      if hval : base + j < n + 1 then ⟨base + j, hval⟩ else 0
    else
      if hi2 : i.val < k + 1 then ⟨(w ⟨i.val, hi2⟩).val, by omega⟩ else 0
  have hprod_split : ∀ (v : Fin (n + 1) → Fin (n + 1)),
      (∀ i, i.val ∉ Iset P n → v i = 0) →
      (∏ i, i.val ^ (v i).val) = n →
      j ≤ (v pIdx).val →
      (∀ i : Fin (n + 1), i.val ≠ p → i.val ^ (v i).val ∣ k) ∧
      p ^ ((v pIdx).val - j) ∣ k := by
    intro v hsupp hprod hvj
    have hp_factor : p ^ (v pIdx).val = p ^ j * p ^ ((v pIdx).val - j) := by
      rw [← pow_add, Nat.add_sub_cancel' hvj]
    have hrest : (∏ i ∈ Finset.univ.erase pIdx, i.val ^ (v i).val) * p ^ ((v pIdx).val - j) = k := by
      have h1 : p ^ (v pIdx).val * ∏ i ∈ Finset.univ.erase pIdx, i.val ^ (v i).val = n := by
        change pIdx.val ^ (v pIdx).val * _ = n
        rw [Finset.mul_prod_erase Finset.univ (fun i => i.val ^ (v i).val) (Finset.mem_univ pIdx)]
        exact hprod
      rw [hp_factor, mul_assoc] at h1
      have h2 : p ^ ((v pIdx).val - j) * ∏ i ∈ Finset.univ.erase pIdx, i.val ^ (v i).val = k :=
        Nat.eq_of_mul_eq_mul_left hpj_pos (h1.trans hpk.symm)
      rw [mul_comm]
      exact h2
    refine ⟨?_, ?_⟩
    · intro i hip
      have hi_ne : i ≠ pIdx := by intro h; exact hip (congrArg Fin.val h)
      have hdvd_rest : i.val ^ (v i).val ∣ ∏ x ∈ Finset.univ.erase pIdx, x.val ^ (v x).val :=
        Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hi_ne, Finset.mem_univ i⟩)
      exact dvd_trans hdvd_rest ⟨p ^ ((v pIdx).val - j), hrest.symm⟩
    · exact ⟨∏ x ∈ Finset.univ.erase pIdx, x.val ^ (v x).val, by rw [mul_comm]; exact hrest.symm⟩
  have hto_val : ∀ v ∈ (Vset P n).filter (fun v => j ≤ (v pIdx).val),
      ∀ i : Fin (k + 1),
        (toFun v i).val = if i.val = p then (v pIdx).val - j else (v ⟨i.val, by omega⟩).val := by
    intro v hv i
    have hvV := (Finset.mem_filter.mp hv).1
    have hvj : j ≤ (v pIdx).val := (Finset.mem_filter.mp hv).2
    have hsupp := ((Finset.mem_filter.mp hvV).2).1
    have hprod := ((Finset.mem_filter.mp hvV).2).2
    have ⟨hrest_dvd, hp_dvd⟩ := hprod_split v hsupp hprod hvj
    dsimp only [toFun]
    split_ifs with hi hlt hlt2
    · rfl
    · exfalso; apply hlt
      have hle : p ^ ((v pIdx).val - j) ≤ k := Nat.le_of_dvd (by omega) hp_dvd
      have : (v pIdx).val - j ≤ k :=
        le_trans (nat_le_two_pow _) (le_trans (Nat.pow_le_pow_left hp2 _) hle)
      omega
    · rfl
    · exfalso; apply hlt2
      by_cases h0 : (v ⟨i.val, by omega⟩).val = 0
      · omega
      · have hiI : i.val ∈ Iset P n := by
          by_contra hc; have := hsupp ⟨i.val, by omega⟩ hc; simp_all
        have hi2 : 2 ≤ i.val := (Finset.mem_Icc.mp (Finset.mem_filter.mp hiI).1).1
        have hle : i.val ^ (v ⟨i.val, by omega⟩).val ≤ k :=
          Nat.le_of_dvd (by omega) (hrest_dvd ⟨i.val, by omega⟩ hi)
        have : (v ⟨i.val, by omega⟩).val ≤ k :=
          le_trans (nat_le_two_pow _) (le_trans (Nat.pow_le_pow_left hi2 _) hle)
        omega
  have hto_mem : ∀ v ∈ (Vset P n).filter (fun v => j ≤ (v pIdx).val), toFun v ∈ Vset P k := by
    intro v hv
    have hvV := (Finset.mem_filter.mp hv).1
    have hvj : j ≤ (v pIdx).val := (Finset.mem_filter.mp hv).2
    have hsupp := ((Finset.mem_filter.mp hvV).2).1
    have hprod := ((Finset.mem_filter.mp hvV).2).2
    have ⟨hrest_dvd, hp_dvd⟩ := hprod_split v hsupp hprod hvj
    have hval_eq := hto_val v hv
    have hsupp_w : ∀ i : Fin (k + 1), i.val ∉ Iset P k → toFun v i = 0 := by
      intro i hi
      ext
      rw [hval_eq i]
      split_ifs with hip
      · by_cases h0 : (v pIdx).val - j = 0
        · exact h0
        · exfalso; apply hi
          have hle : p ^ ((v pIdx).val - j) ≤ k := Nat.le_of_dvd (by omega) hp_dvd
          have hple : p ≤ k := le_trans (Nat.le_self_pow (by omega) p) hle
          rw [hip]
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp2, hple⟩, hpP⟩
      · by_cases h0 : (v ⟨i.val, by omega⟩).val = 0
        · exact h0
        · exfalso; apply hi
          have hiI : i.val ∈ Iset P n := by
            by_contra hc; have := hsupp ⟨i.val, by omega⟩ hc; simp_all
          have hi2 : 2 ≤ i.val := (Finset.mem_Icc.mp (Finset.mem_filter.mp hiI).1).1
          have hiP : i.val ∈ P := (Finset.mem_filter.mp hiI).2
          have hle : i.val ^ (v ⟨i.val, by omega⟩).val ≤ k :=
            Nat.le_of_dvd (by omega) (hrest_dvd ⟨i.val, by omega⟩ hip)
          have hile : i.val ≤ k := le_trans (Nat.le_self_pow (by omega) i.val) hle
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi2, hile⟩, hiP⟩
    have hprod_w : (∏ i : Fin (k + 1), i.val ^ (toFun v i).val) = k := by
      have hsh := hprod_shift (j := j) hkn hpn (toFun v) (fun i => (v i).val)
        (by
          split_ifs with h
          · rw [hval_eq ⟨p, h⟩]; simp only [↓reduceIte]; exact (Nat.sub_add_cancel hvj).symm
          · rw [Nat.zero_add]
            have h0 : (v pIdx).val - j = 0 := by
              by_contra hne
              have hle : p ^ ((v pIdx).val - j) ≤ k := Nat.le_of_dvd (by omega) hp_dvd
              have hple : p ≤ k := le_trans (Nat.le_self_pow hne p) hle
              omega
            change (v pIdx).val = j
            omega)
        (fun i hip => by
          split_ifs with h
          · rw [hval_eq ⟨i.val, h⟩]; simp [hip]
          · by_cases h0 : (v i).val = 0
            · exact h0
            · exfalso
              have hle : i.val ^ (v i).val ≤ k := Nat.le_of_dvd (by omega) (hrest_dvd i hip)
              have hile : i.val ≤ k := le_trans (Nat.le_self_pow (by omega) i.val) hle
              omega)
      rw [hprod, ← hpk] at hsh
      exact (Nat.eq_of_mul_eq_mul_left hpj_pos hsh).symm
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsupp_w, hprod_w⟩
  have hinv_val : ∀ w ∈ Vset P k,
      ∀ i : Fin (n + 1),
        (invFun w i).val =
          if i.val = p then (if hk : p < k + 1 then (w ⟨p, hk⟩).val else 0) + j
          else if hi2 : i.val < k + 1 then (w ⟨i.val, hi2⟩).val else 0 := by
    intro w hw i
    have hprod := ((Finset.mem_filter.mp hw).2).2
    have hval_p : (if hk : p < k + 1 then (w ⟨p, hk⟩).val else 0) + j < n + 1 := by
      set base := if hk : p < k + 1 then (w ⟨p, hk⟩).val else 0
      have hpbase_dvd : p ^ base ∣ k := by
        dsimp only [base]
        split_ifs with hk
        · have hd := Finset.dvd_prod_of_mem (fun x : Fin (k + 1) => x.val ^ (w x).val) (Finset.mem_univ ⟨p, hk⟩)
          rwa [hprod] at hd
        · simp
      have hpow_dvd : p ^ (base + j) ∣ n := by
        rw [pow_add, ← hpk, mul_comm (p ^ base) (p ^ j)]
        exact mul_dvd_mul_left (p ^ j) hpbase_dvd
      have hpow_le : p ^ (base + j) ≤ n := Nat.le_of_dvd (by omega) hpow_dvd
      have : base + j ≤ n :=
        le_trans (nat_le_two_pow _) (le_trans (Nat.pow_le_pow_left hp2 _) hpow_le)
      omega
    dsimp only [invFun]
    by_cases hi : i.val = p
    · rw [dite_eq_left hi, dite_eq_left hval_p, ite_eq_left hi]
    · rw [dite_eq_right hi, ite_eq_right hi]
      by_cases hi2 : i.val < k + 1
      · rw [dite_eq_left hi2, dite_eq_left hi2]
      · rw [dite_eq_right hi2, dite_eq_right hi2]; rfl
  have hinv_mem : ∀ w ∈ Vset P k, invFun w ∈ (Vset P n).filter (fun v => j ≤ (v pIdx).val) := by
    intro w hw
    have hsupp := ((Finset.mem_filter.mp hw).2).1
    have hprod := ((Finset.mem_filter.mp hw).2).2
    have hval_eq := hinv_val w hw
    have hsupp_v : ∀ i : Fin (n + 1), i.val ∉ Iset P n → invFun w i = 0 := by
      intro i hi
      apply Fin.ext
      rw [hval_eq i, Fin.val_zero]
      by_cases hip : i.val = p
      · exfalso; apply hi; rw [hip]; exact hp
      · rw [ite_eq_right hip]
        by_cases hi2 : i.val < k + 1
        · rw [dite_eq_left hi2]
          have hi_not_k : i.val ∉ Iset P k := fun hk => hi <|
            Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1,
                le_trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2 hkn⟩,
               (Finset.mem_filter.mp hk).2⟩
          exact congrArg Fin.val (hsupp ⟨i.val, hi2⟩ hi_not_k)
        · rw [dite_eq_right hi2]
    have hprod_v : (∏ i : Fin (n + 1), i.val ^ (invFun w i).val) = n := by
      have hsh := hprod_shift (j := j) hkn hpn w (fun i => (invFun w i).val)
        (by rw [hval_eq pIdx]; simp [pIdx])
        (fun i hip => by rw [hval_eq i]; simp [hip])
      rw [hsh, hprod, hpk]
    have hvj : j ≤ (invFun w pIdx).val := by
      rw [hval_eq pIdx]
      simp [pIdx]
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsupp_v, hprod_v⟩, hvj⟩
  have hleft : ∀ v ∈ (Vset P n).filter (fun v => j ≤ (v pIdx).val), invFun (toFun v) = v := by
    intro v hv
    have hvV := (Finset.mem_filter.mp hv).1
    have hvj : j ≤ (v pIdx).val := (Finset.mem_filter.mp hv).2
    have hsupp := ((Finset.mem_filter.mp hvV).2).1
    have hprod := ((Finset.mem_filter.mp hvV).2).2
    have ⟨hrest_dvd, hp_dvd⟩ := hprod_split v hsupp hprod hvj
    have htv := hto_val v hv
    have hiv := hinv_val (toFun v) (hto_mem v hv)
    funext i
    ext
    rw [hiv i]
    split_ifs with hip hk hi2
    · rw [htv ⟨p, hk⟩]
      simp only [↓reduceIte]
      have : i = pIdx := by ext; exact hip
      rw [this]; exact Nat.sub_add_cancel hvj
    · rw [Nat.zero_add]
      have hsub0 : (v pIdx).val - j = 0 := by
        by_contra hne
        have hle : p ^ ((v pIdx).val - j) ≤ k := Nat.le_of_dvd (by omega) hp_dvd
        have hple : p ≤ k := le_trans (Nat.le_self_pow hne p) hle
        omega
      have : i = pIdx := by ext; exact hip
      rw [this]; omega
    · rw [htv ⟨i.val, hi2⟩]
      simp only [hip, ↓reduceIte]
    · by_cases h0 : (v i).val = 0
      · exact h0.symm
      · exfalso
        have hle : i.val ^ (v i).val ≤ k := Nat.le_of_dvd (by omega) (hrest_dvd i hip)
        have hile : i.val ≤ k := le_trans (Nat.le_self_pow (by omega) i.val) hle
        omega
  have hright : ∀ w ∈ Vset P k, toFun (invFun w) = w := by
    intro w hw
    have hiv := hinv_val w hw
    have htv := hto_val (invFun w) (hinv_mem w hw)
    funext i
    ext
    rw [htv i]
    split_ifs with hip
    · rw [hiv pIdx]
      have hi_lt : p < k + 1 := hip ▸ i.isLt
      simp only [pIdx, ↓reduceIte, dite_eq_left hi_lt, Nat.add_sub_cancel]
      have : (⟨p, hi_lt⟩ : Fin (k + 1)) = i := Fin.ext hip.symm
      rw [this]
    · rw [hiv ⟨i.val, by omega⟩]
      simp only [hip, ↓reduceIte, dite_eq_left i.isLt]
  exact Finset.card_bij (fun v _ => toFun v) hto_mem
    (fun v₁ hv₁ v₂ hv₂ h => by rw [← hleft v₁ hv₁, ← hleft v₂ hv₂, h])
    (fun w hw => ⟨invFun w, hinv_mem w hw, hright w hw⟩)

private lemma conv_identity (P : Set ℕ) (n : ℕ) (hn : 1 ≤ n) :
    (dFun P n : ℝ) * Real.log (n : ℝ) =
      ∑ k ∈ n.divisors, (dFun P k : ℝ) * ΛFun P (n / k) := by
  -- Rewrite LHS as double sum over p ∈ Iset P n, j ∈ Icc 1 n
  have hlhs : (dFun P n : ℝ) * Real.log (n : ℝ) =
      ∑ p ∈ Iset P n, ∑ j ∈ Finset.Icc 1 n,
        ((if p ^ j ∣ n then dFun P (n / p ^ j) else 0 : ℕ) : ℝ) * Real.log (p : ℝ) := by
    have h1 : (dFun P n : ℝ) * Real.log (n : ℝ) = ∑ _v ∈ Vset P n, Real.log (n : ℝ) := by
      simp [dFun]
    rw [h1]
    have h2 : ∑ v ∈ Vset P n, Real.log (n : ℝ) =
        ∑ v ∈ Vset P n, ∑ i : Fin (n + 1), ((v i).val : ℝ) * Real.log (i.val : ℝ) := by
      refine Finset.sum_congr rfl fun v hv => ?_
      have hprod := ((Finset.mem_filter.mp hv).2).2
      have hlog : Real.log (n : ℝ) = Real.log (∏ i : Fin (n + 1), (i.val : ℝ) ^ (v i).val) := by
        congr 1; exact_mod_cast hprod.symm
      rw [hlog, Real.log_prod]
      · refine Finset.sum_congr rfl fun i _ => Real.log_pow _ _
      · intro i _
        by_cases h0 : (v i).val = 0
        · simp [h0]
        · have hi_ne : i.val ≠ 0 := by
            intro hi0
            have hsupp := ((Finset.mem_filter.mp hv).2).1
            have : v i = 0 := hsupp i (by simp [Iset, hi0])
            simp [this] at h0
          positivity
    rw [h2, Finset.sum_comm]
    -- Simplify using Finset.sum_attach to avoid dependent proof in index
    have h3' : (∑ i : Fin (n + 1), ∑ v ∈ Vset P n, ((v i).val : ℝ) * Real.log (i.val : ℝ)) =
        ∑ p ∈ Iset P n, ∑ j ∈ Finset.Icc 1 n,
          ((if p ^ j ∣ n then dFun P (n / p ^ j) else 0 : ℕ) : ℝ) * Real.log (p : ℝ) := by
      rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun i : Fin (n + 1) => i.val ∈ Iset P n)) (Finset.subset_univ _)]
      · refine Finset.sum_bij (fun i _ => i.val)
          (fun i hi => (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h => Fin.ext h)
          (fun p hp =>
            have hpn : p ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
            ⟨⟨p, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩)
          ?_
        intro i hi
        have hiI : i.val ∈ Iset P n := (Finset.mem_filter.mp hi).2
        have hstep : ∑ v ∈ Vset P n, ((v i).val : ℝ) * Real.log (i.val : ℝ) =
            ∑ v ∈ Vset P n, ∑ j ∈ Finset.Icc 1 n,
              (if j ≤ (v i).val then Real.log (i.val : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          have hcard : ((Finset.Icc 1 n).filter (fun j => j ≤ (v i).val)).card = (v i).val := by
            have : (Finset.Icc 1 n).filter (fun j => j ≤ (v i).val) = Finset.Icc 1 (v i).val := by
              ext j; simp only [Finset.mem_filter, Finset.mem_Icc]
              have hvle : (v i).val ≤ n := Nat.lt_succ_iff.mp (v i).isLt
              omega
            rw [this, Nat.card_Icc]; omega
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard]
        rw [hstep, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 1; congr 1
        by_cases hdvd : i.val ^ j ∣ n
        · rw [ite_eq_left hdvd]
          exact card_filter_le_eq_dFun P n i.val j hn hiI hj hdvd
        · rw [ite_eq_right hdvd]
          refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun v hv hvj => hdvd ?_)
          have hprod := ((Finset.mem_filter.mp hv).2).2
          have hd1 : i.val ^ j ∣ i.val ^ (v i).val := pow_dvd_pow i.val hvj
          have hd2 : i.val ^ (v i).val ∣ n := by
            have := Finset.dvd_prod_of_mem (fun x : Fin (n + 1) => x.val ^ (v x).val) (Finset.mem_univ i)
            rwa [hprod] at this
          exact dvd_trans hd1 hd2
      · intro i _ hi_not
        have hiI : i.val ∉ Iset P n := fun h => hi_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        refine Finset.sum_eq_zero fun v hv => ?_
        have := ((Finset.mem_filter.mp hv).2).1 i hiI
        simp [this]
    exact h3'
  -- Rewrite RHS to match the exact same double sum
  have hrhs : ∑ k ∈ n.divisors, (dFun P k : ℝ) * ΛFun P (n / k) =
      ∑ p ∈ Iset P n, ∑ j ∈ Finset.Icc 1 n,
        ((if p ^ j ∣ n then dFun P (n / p ^ j) else 0 : ℕ) : ℝ) * Real.log (p : ℝ) := by
    have h1 : ∑ k ∈ n.divisors, (dFun P k : ℝ) * ΛFun P (n / k) =
        ∑ k ∈ n.divisors, ∑ p ∈ Iset P n, ∑ j ∈ Finset.Icc 1 n,
          if p ^ j = n / k then (dFun P k : ℝ) * Real.log (p : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkdvd : k ∣ n := Nat.dvd_of_mem_divisors hk
      have hk_pos : 0 < k := Nat.pos_of_mem_divisors hk
      have hdiv_le : n / k ≤ n := Nat.div_le_self n k
      unfold ΛFun
      rw [Finset.mul_sum]
      have hsubI : Iset P (n / k) ⊆ Iset P n := by
        intro p hp
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1,
            le_trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2 hdiv_le⟩,
           (Finset.mem_filter.mp hp).2⟩
      rw [← Finset.sum_subset hsubI]
      · refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.mul_sum]
        have hsubJ : Finset.Icc 1 (n / k) ⊆ Finset.Icc 1 n :=
          Finset.Icc_subset_Icc_right hdiv_le
        rw [← Finset.sum_subset hsubJ]
        · refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> ring
        · intro j hj hj_not
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          have hjgt : n / k < j := by
            by_contra hle; push Not at hle
            exact hj_not (Finset.mem_Icc.mpr ⟨hj1, hle⟩)
          have hp2 : 2 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
          have hne : p ^ j ≠ n / k := by
            have : j ≤ p ^ j := le_trans (nat_le_two_pow j) (Nat.pow_le_pow_left hp2 j)
            omega
          simp [hne]
      · intro p hp hp_not
        refine Finset.sum_eq_zero fun j hj => ?_
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hp2 : 2 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
        have hpP : p ∈ P := (Finset.mem_filter.mp hp).2
        have hpgt : n / k < p := by
          by_contra hle; push Not at hle
          exact hp_not (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp2, hle⟩, hpP⟩)
        have hne : p ^ j ≠ n / k := by
          have : p ≤ p ^ j := Nat.le_self_pow (by omega) p
          omega
        simp [hne]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hp2 : 2 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    have hpj_pos : 0 < p ^ j := by positivity
    by_cases hdvd : p ^ j ∣ n
    · rw [ite_eq_left hdvd]
      have hk_mem : n / p ^ j ∈ n.divisors :=
        Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, by omega⟩
      rw [Finset.sum_eq_single (n / p ^ j)]
      · have heq : p ^ j = n / (n / p ^ j) := by
          have h1 : p ^ j * (n / p ^ j) = n := Nat.mul_div_cancel' hdvd
          have hk_pos : 0 < n / p ^ j :=
            Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at h1; omega
          exact (Nat.div_eq_of_eq_mul_left hk_pos h1.symm).symm
        rw [ite_eq_left heq]
      · intro k hk hne
        have hkdvd : k ∣ n := Nat.dvd_of_mem_divisors hk
        have hne' : p ^ j ≠ n / k := by
          intro heq
          apply hne
          have h1 : n / k * k = n := Nat.div_mul_cancel hkdvd
          rw [← heq, mul_comm] at h1
          exact (Nat.div_eq_of_eq_mul_left hpj_pos h1.symm).symm
        rw [ite_eq_right hne']
      · intro h; exact absurd hk_mem h
    · rw [ite_eq_right hdvd, Nat.cast_zero, zero_mul]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkdvd : k ∣ n := Nat.dvd_of_mem_divisors hk
      have hne : p ^ j ≠ n / k := by
        intro heq
        apply hdvd
        have h1 : n / k * k = n := Nat.div_mul_cancel hkdvd
        rw [← heq] at h1
        exact ⟨k, h1.symm⟩
      rw [ite_eq_right hne]
  rw [hlhs, hrhs]

end Conjectures.TriangleLogSaving.Am81Cut1Proof

theorem Conjectures.TriangleLogSaving.Am81Cut1 : (open scoped Classical in
∀ P : Set ℕ, (∀ p ∈ P, 2 ≤ p) →
  let I := fun n => (Finset.Icc 2 n).filter (fun p => p ∈ P)
  let d := fun n : ℕ => ((Finset.univ : Finset (Fin (n + 1) → Fin (n + 1))).filter
    (fun v => (∀ i, i.val ∉ I n → v i = 0) ∧ (∏ i, i.val ^ (v i).val) = n)).card
  let ΛP := fun n : ℕ => ∑ p ∈ I n, ∑ j ∈ Finset.Icc 1 n,
    if p ^ j = n then Real.log p else 0
  d 1 = 1 ∧
  ∀ n : ℕ, 1 ≤ n →
    (d n : ℝ) * Real.log (n : ℝ) = ∑ k ∈ n.divisors, (d k : ℝ) * ΛP (n / k)) := by
  intro P _
  exact ⟨Conjectures.TriangleLogSaving.Am81Cut1Proof.dFun_one P,
    fun n hn => Conjectures.TriangleLogSaving.Am81Cut1Proof.conv_identity P n hn⟩
