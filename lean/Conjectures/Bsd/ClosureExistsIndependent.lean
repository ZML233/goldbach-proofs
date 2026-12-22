import Mathlib

theorem Conjectures.Bsd.ClosureExistsIndependent : (by classical exact ∀ {K R : Type*} [Field K] [CommRing R] [Algebra K R] [IsDomain R] (U V : Submodule K R) (c : ℕ), (1 : R) ∈ U → U ≤ V → Module.Finite K V → V ^ (c + 1) ≤ U * V ^ c → ∃ (e : ℕ) (f : Fin e → R), 0 < e ∧ (∀ i : Fin e, f i ∈ V ^ c) ∧ (∀ (n : ℕ) (a : Fin e → R), (∀ i : Fin e, a i ∈ U ^ n) → ∑ i : Fin e, a i * f i = 0 → ∀ i : Fin e, a i = 0) ∧ ∃ d : ℕ, ∀ n : ℕ, Module.finrank K ↥(V ^ n) ≤ e * Module.finrank K ↥(U ^ (n + d))) := by
  classical
  intro K R _ _ _ _ U V c h1U hUV hVfin hstep
  have h1V : (1 : R) ∈ V := hUV h1U
  have h1_pow : ∀ (W : Submodule K R), (1 : R) ∈ W → ∀ n : ℕ, (1 : R) ∈ W ^ n := by
    intro W h1W n
    induction n with
    | zero => exact Submodule.one_le.mp le_rfl
    | succ n ih =>
      rw [pow_succ]
      simpa using Submodule.mul_mem_mul ih h1W
  have hpow_mono : ∀ (W : Submodule K R), (1 : R) ∈ W → ∀ {m n : ℕ}, m ≤ n → W ^ m ≤ W ^ n := by
    intro W h1W m n hmn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    intro x hx
    rw [pow_add]
    simpa using Submodule.mul_mem_mul hx (h1_pow W h1W k)
  have hVpow_fin : ∀ n : ℕ, Module.Finite K ↥(V ^ n) := by
    intro n
    rw [Module.Finite.iff_fg] at hVfin ⊢
    exact Submodule.FG.pow hVfin n
  have hU_le_Vpow : ∀ n : ℕ, U ^ n ≤ V ^ n := fun n => by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [pow_succ, pow_succ]
      exact Submodule.mul_le.mpr fun a ha b hb => Submodule.mul_mem_mul (ih ha) (hUV hb)
  have hUpow_fin : ∀ n : ℕ, Module.Finite K ↥(U ^ n) := fun n => by
    haveI : Module.Finite K ↥(V ^ n) := hVpow_fin n
    let incl : ↥(U ^ n) →ₗ[K] ↥(V ^ n) := Submodule.inclusion (hU_le_Vpow n)
    have hinj : Function.Injective incl := Submodule.inclusion_injective _
    exact Module.Finite.of_injective incl hinj
  have hiter : ∀ n : ℕ, V ^ (n + c) ≤ U ^ n * V ^ c := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc V ^ (n + 1 + c) = V * V ^ (n + c) := by rw [add_right_comm, pow_succ']
        _ ≤ V * (U ^ n * V ^ c) := Submodule.mul_le.mpr fun a ha b hb => Submodule.mul_mem_mul ha (ih hb)
        _ = U ^ n * (V * V ^ c) := by rw [mul_left_comm]
        _ = U ^ n * V ^ (c + 1) := by rw [pow_succ']
        _ ≤ U ^ n * (U * V ^ c) := Submodule.mul_le.mpr fun a ha b hb => Submodule.mul_mem_mul ha (hstep hb)
        _ = (U ^ n * U) * V ^ c := by rw [mul_assoc]
        _ = U ^ (n + 1) * V ^ c := by rw [pow_succ]
  let Indep (e : ℕ) (f : Fin e → R) : Prop :=
    (∀ i : Fin e, f i ∈ V ^ c) ∧
    ∀ (n : ℕ) (a : Fin e → R), (∀ i : Fin e, a i ∈ U ^ n) → ∑ i : Fin e, a i * f i = 0 → ∀ i : Fin e, a i = 0
  let S : Set ℕ := {e : ℕ | ∃ f : Fin e → R, Indep e f}
  have h1S : 1 ∈ S := by
    refine ⟨fun _ => 1, fun _ => h1_pow V h1V c, fun n a _ hsum i => ?_⟩
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simpa using hsum
  have hS_bdd : BddAbove S := by
    refine ⟨Module.finrank K ↥(V ^ c), ?_⟩
    rintro e ⟨f, hfV, hfind⟩
    haveI : Module.Finite K ↥(V ^ c) := hVpow_fin c
    let g : Fin e → ↥(V ^ c) := fun i => ⟨f i, hfV i⟩
    have hli : LinearIndependent K g := by
      rw [Fintype.linearIndependent_iff]
      intro k hk i
      have hsum : ∑ j : Fin e, algebraMap K R (k j) * f j = 0 := by
        have hval := congrArg Subtype.val hk
        simpa [g, Algebra.smul_def] using hval
      have hmem : ∀ j : Fin e, algebraMap K R (k j) ∈ U ^ 0 := fun j => by
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ (k j) (h1_pow U h1U 0)
      have h0 := hfind 0 (fun j => algebraMap K R (k j)) hmem hsum i
      exact (RingHom.injective (algebraMap K R)) (by simpa using h0)
    simpa using hli.fintype_card_le_finrank
  let e : ℕ := sSup S
  have heS : e ∈ S := Nat.sSup_mem ⟨1, h1S⟩ hS_bdd
  have he_pos : 0 < e := lt_of_lt_of_le Nat.zero_lt_one (le_csSup hS_bdd h1S)
  obtain ⟨f, hfV, hfind⟩ := heS
  have he_max : ∀ e' : ℕ, e < e' → e' ∉ S := fun e' hlt hmem =>
    not_le_of_gt hlt (le_csSup hS_bdd hmem)
  have hclear_one : ∀ x ∈ V ^ c, ∃ (k : ℕ) (D : R) (a : Fin e → R),
      D ∈ U ^ k ∧ D ≠ 0 ∧ (∀ i : Fin e, a i ∈ U ^ k) ∧ D * x = ∑ i : Fin e, a i * f i := by
    intro x hx
    let f' : Fin (e + 1) → R := Fin.snoc (α := fun _ => R) f x
    have hnot : ¬ Indep (e + 1) f' := fun h => he_max (e + 1) (Nat.lt_succ_self e) ⟨_, h⟩
    have hmem' : ∀ i : Fin (e + 1), f' i ∈ V ^ c := by
      intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa [f'] using hx
      · intro j; simpa [f'] using hfV j
    have hex : ∃ (k : ℕ) (b : Fin (e + 1) → R),
        (∀ i, b i ∈ U ^ k) ∧ ∑ i, b i * f' i = 0 ∧ ∃ j, b j ≠ 0 := by
      by_contra hno
      apply hnot
      refine ⟨hmem', fun k b hb hsum j => ?_⟩
      by_contra hbj
      exact hno ⟨k, b, hb, hsum, j, hbj⟩
    obtain ⟨k, b, hb, hsum, j₀, hj₀⟩ := hex
    rw [Fin.sum_univ_castSucc] at hsum
    simp only [f', Fin.snoc_castSucc, Fin.snoc_last] at hsum
    have hD0 : b (Fin.last e) ≠ 0 := by
      intro h0
      rw [h0, zero_mul, add_zero] at hsum
      have hall : ∀ i : Fin e, b i.castSucc = 0 :=
        hfind k (fun i => b i.castSucc) (fun i => hb i.castSucc) hsum
      refine Fin.lastCases ?_ ?_ j₀ hj₀
      · exact fun hn => hn h0
      · exact fun j hn => hn (hall j)
    refine ⟨k, b (Fin.last e), fun i => -(b i.castSucc), hb (Fin.last e), hD0,
      fun i => Submodule.neg_mem _ (hb i.castSucc), ?_⟩
    have heq : b (Fin.last e) * x = -(∑ i : Fin e, b i.castSucc * f i) :=
      eq_neg_of_add_eq_zero_right hsum
    rw [heq, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hfg : (V ^ c).FG := (Module.Finite.iff_fg).mp (hVpow_fin c)
  obtain ⟨s, hs⟩ := hfg
  have hclear_many : ∀ t : Finset R, (∀ x ∈ t, x ∈ V ^ c) →
      ∃ (d : ℕ) (D : R), D ∈ U ^ d ∧ D ≠ 0 ∧
        ∀ x ∈ t, ∃ a : Fin e → R, (∀ i : Fin e, a i ∈ U ^ d) ∧ D * x = ∑ i : Fin e, a i * f i := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨0, 1, h1_pow U h1U 0, one_ne_zero, fun _ hx => False.elim (Finset.notMem_empty _ hx)⟩
    | insert x t hxt ih =>
      intro hmem
      obtain ⟨d₁, D₁, hD₁, hD₁0, ht⟩ := ih (fun y hy => hmem y (Finset.mem_insert_of_mem hy))
      obtain ⟨d₂, D₂, a₂, hD₂, hD₂0, ha₂, hx₂⟩ := hclear_one x (hmem x (Finset.mem_insert_self x t))
      refine ⟨d₁ + d₂, D₁ * D₂, ?_, mul_ne_zero hD₁0 hD₂0, ?_⟩
      · rw [pow_add]; exact Submodule.mul_mem_mul hD₁ hD₂
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hyt
        · refine ⟨fun i => D₁ * a₂ i, fun i => ?_, ?_⟩
          · rw [pow_add]; exact Submodule.mul_mem_mul hD₁ (ha₂ i)
          · rw [mul_assoc, hx₂, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
        · obtain ⟨a₁, ha₁, hy₁⟩ := ht y hyt
          refine ⟨fun i => D₂ * a₁ i, fun i => ?_, ?_⟩
          · rw [pow_add, mul_comm]; exact Submodule.mul_mem_mul hD₂ (ha₁ i)
          · rw [mul_comm D₁ D₂, mul_assoc, hy₁, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
  have hs_sub : ∀ x ∈ s, x ∈ V ^ c := fun x hx => by
    rw [← hs]; exact Submodule.subset_span hx
  obtain ⟨d, D, hD, hD0, hclear_s⟩ := hclear_many s hs_sub
  refine ⟨e, f, he_pos, hfV, hfind, d, fun n => ?_⟩
  let comb : (Fin e → ↥(U ^ (n + d))) →ₗ[K] R :=
    { toFun := fun a => ∑ i : Fin e, (a i : R) * f i
      map_add' := fun a b => by
        simp only [Pi.add_apply, Submodule.coe_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r a => by
        simp only [Pi.smul_apply, SetLike.val_smul, RingHom.id_apply, smul_mul_assoc,
          Finset.smul_sum] }
  have hclear_Vc : ∀ x ∈ V ^ c, ∃ a : Fin e → R, (∀ i, a i ∈ U ^ d) ∧ D * x = ∑ i, a i * f i := by
    intro x hx
    rw [← hs] at hx
    refine Submodule.span_induction (p := fun x _ => ∃ a : Fin e → R, (∀ i, a i ∈ U ^ d) ∧ D * x = ∑ i, a i * f i)
      (fun y hy => hclear_s y hy)
      ⟨fun _ => 0, fun _ => Submodule.zero_mem _, by simp⟩
      (fun y z _ _ ⟨ay, hay, hDy⟩ ⟨az, haz, hDz⟩ =>
        ⟨fun i => ay i + az i, fun i => ((⟨ay i, hay i⟩ : ↥(U ^ d)) + ⟨az i, haz i⟩).2, by
          rw [mul_add, hDy, hDz, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring⟩)
      (fun r y _ ⟨ay, hay, hDy⟩ =>
        ⟨fun i => r • ay i, fun i => Submodule.smul_mem _ r (hay i), by
          rw [mul_smul_comm, hDy, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => by rw [smul_mul_assoc]⟩)
      hx
  have hclear_Vn : ∀ y ∈ V ^ n, D * y ∈ LinearMap.range comb := by
    intro y hy
    have hy' : y ∈ U ^ n * V ^ c :=
      hiter n (hpow_mono V h1V (Nat.le_add_right n c) hy)
    have hmul_sub : U ^ n * V ^ c ≤ (LinearMap.range comb).comap (LinearMap.mulLeft K D) := by
      rw [Submodule.mul_le]
      intro u hu x hx
      obtain ⟨a, ha, hDx⟩ := hclear_Vc x hx
      refine ⟨fun i => ⟨u * a i, ?_⟩, ?_⟩
      · rw [pow_add]; exact Submodule.mul_mem_mul hu (ha i)
      · change ∑ i, (u * a i) * f i = D * (u * x)
        rw [mul_left_comm, hDx, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
    exact hmul_sub hy'
  let ψ : ↥(V ^ n) →ₗ[K] LinearMap.range comb :=
    { toFun := fun y => ⟨D * y.val, hclear_Vn y.val y.property⟩
      map_add' := fun y z => Subtype.ext (by simp [mul_add])
      map_smul' := fun r y => Subtype.ext (by simp [mul_smul_comm]) }
  have hψ_inj : Function.Injective ψ := by
    intro y z hyz
    have hval : D * y.val = D * z.val := congrArg Subtype.val hyz
    exact Subtype.ext (mul_left_cancel₀ hD0 hval)
  haveI : Module.Finite K ↥(U ^ (n + d)) := hUpow_fin (n + d)
  haveI : Module.Finite K (Fin e → ↥(U ^ (n + d))) := Module.Finite.pi
  haveI : Module.Finite K (LinearMap.range comb) := Module.Finite.range comb
  calc Module.finrank K ↥(V ^ n)
      ≤ Module.finrank K (LinearMap.range comb) := LinearMap.finrank_le_finrank_of_injective hψ_inj
    _ ≤ Module.finrank K (Fin e → ↥(U ^ (n + d))) := LinearMap.finrank_range_le comb
    _ = e * Module.finrank K ↥(U ^ (n + d)) := by
        rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]
