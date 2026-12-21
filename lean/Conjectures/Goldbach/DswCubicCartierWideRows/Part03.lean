import Conjectures.Goldbach.DswCubicCartierWideRows.Part02

section
/- WeightedHigh -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical
variable {K ι : Type*} [Field K] [Fintype K] [CharP K 3] [Fintype ι]
  {m w s r ℓ n b u e : ℕ} {d : ι → ℕ}
  {E : K[X]} {c : K} {ψ : AddChar K ℂ}


theorem weighted_high (hψ : ψ.IsPrimitive)
    (U : ι → Finset K[X]) (T S : Finset K[X])
    (hu : ∀ i, ∀ p ∈ U i, p.Monic ∧ Irreducible p ∧ p.natDegree = d i)
    (hmin : ∀ i, (Fintype.card ι+1)*Fintype.card K^b ≤ (U i).card)
    (hN : (Fintype.card ι+1)*Fintype.card K^b ≤ T.card)
    (hm : ∀ i, 6*d i ≤ 2*n+s) (hℓ : ∑ i, d i = ℓ) (hl : 0 < ℓ)
    (hT : ∀ p ∈ T, p.Monic ∧ Irreducible p ∧ p.natDegree = s)
    (hs : s ≤ 2*n) (hr : r = 3*ℓ+n) (hS : S ⊆ M K r)
    (hd : divCap K (2*n) (Fintype.card K^u)) (hn : 4*b+1 ≤ n)
    (hw : s+2*r+3*w ≤ m+2) (hlm : 3*ℓ < m)
    (hc : c ≠ 0) (C₀ : K[X])
    (hp : ∀ v ∈ Fintype.piFinset U, ∀ D ∈ T, ∀ P ∈ S, IsCoprime (E*D*P) (∏ i, v i))
    (hcount : Fintype.card K^r ≤ Fintype.card K^e*S.card) (a : ℕ) :
    let Z := Fintype.piFinset U ×ˢ T
    (∑ f ∈ highModes (modeSet K m) w r s b u (Fintype.card ι),
      ‖ft (V K m) (tone ψ) (meanPool Z.card S.card (kept c C₀ E a Z S)) f‖^2) *
      (Fintype.card K:ℝ)^b ≤ 4*(Fintype.card K:ℝ)^e := by
  intro Z
  have hz : 0 < Z.card := by
    unfold Z
    rw [card_product,Fintype.card_piFinset]
    have hpos : 0 < (Fintype.card ι+1)*Fintype.card K^b :=
      Nat.mul_pos (by omega) (pow_pos Fintype.card_pos _)
    exact Nat.mul_pos (Finset.prod_pos fun i _ => hpos.trans_le (hmin i)) (hpos.trans_le hN)
  refine mean_bound _ _ _ _ Fintype.card_pos hz hcount ?_
  rw [kept_aggregate]
  refine high_energy hψ (real_transform hψ m) U T S hu hmin hN hm hℓ hl hT hs hr hS hd hn hw hlm
    hc C₀ hp (keyValue E a) ?_
  intro D Q P Y
  unfold keyValue
  split <;> simp
end
end CubicRows
end

section
/- TailWave -/
namespace CubicRows
noncomputable section
open Finset
open scoped Classical
variable {α β : Type*} {X : Finset α} {F T : Finset β} {p : β → α → ℂ}
  {q e b j : ℕ}

def partialWave (X : Finset α) (p : β → α → ℂ) (T : Finset β) (g : α → ℂ) :=
  synth T p (ft X p g)

theorem wave_tail (H : Transform X F p) (ht : T ⊆ F)
    (g : α → ℂ) (x : α) (hx : x ∈ X) :
    g x - partialWave X p (F \ T) g x = partialWave X p T g x := by
  rw [sub_eq_iff_eq_add',←H.inverse g x hx]
  unfold partialWave synth
  rw [sum_sdiff ht]

theorem l1_energy (H : Transform X F p) (ht : T ⊆ F)
    {g : α → ℂ}
    (hq : 0 < q) (hb : e+2*j ≤ b)
    (he : (∑ f ∈ T, ‖ft X p g f‖^2) * (q:ℝ)^b ≤ 4*(q:ℝ)^e) :
    (∑ x ∈ X, ‖g x - partialWave X p (F \ T) g x‖) * (q:ℝ)^j ≤ 2*X.card := by
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hw : (∑ f ∈ T, ‖ft X p g f‖^2)*((q:ℝ)^j)^2 ≤ 4 := by
    apply (mul_le_mul_iff_left₀ (by positivity : 0 < (q:ℝ)^e)).mp
    rw [mul_assoc,←pow_mul,←pow_add]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq' (by omega : j*2+e ≤ b))
      (sum_nonneg fun _ _ => sq_nonneg _)).trans he
  rw [sum_congr rfl (fun x hx => congrArg norm (wave_tail H ht g x hx))]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_right sq_sum_le_card_mul_sum_sq (sq_nonneg _)).trans ?_
  unfold partialWave
  rw [H.energy T ht,mul_assoc,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg X.card))
    (Nat.cast_nonneg X.card)).trans_eq (by ring)
end
end CubicRows
end

section
/- TailCost -/
namespace CubicRows
noncomputable section
open Finset
open scoped Classical
variable {α : Type*} {q b j M N J : ℕ}

theorem mean_cost (X : Finset α) (g h : α → ℕ) (hgh : ∀ x, h x ≤ g x)
    (hm : 0 < M) (hn : 0 < N) (hq : 0 < q) (hb : j ≤ b)
    (hcost : (∑ x ∈ X, (g x - h x)) * q^b ≤ M*(N*(J*X.card))) :
    (∑ x ∈ X, ‖meanPool M N g x - meanPool M N h x‖) * (q:ℝ)^j ≤ (J:ℝ)*X.card := by
  have he (x) : ‖meanPool M N g x - meanPool M N h x‖ =
      ((g x-h x : ℕ):ℝ)/(M*N:ℝ) := by
    rw [meanPool,meanPool,←sub_div,←Nat.cast_sub (hgh x),norm_div,norm_mul,
      Complex.norm_natCast,Complex.norm_natCast,Complex.norm_natCast]
  simp_rw [he]
  rw [←sum_div,←Nat.cast_sum,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  norm_cast
  exact ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq hb)).trans hcost).trans_eq (by ring)

theorem mean_tail (X : Finset α) (g h k : α → ℂ)
    (h₁ : (∑ x ∈ X, ‖g x-h x‖)*(q:ℝ)^j ≤ (J:ℝ)*X.card)
    (h₂ : (∑ x ∈ X, ‖h x-k x‖)*(q:ℝ)^j ≤ 2*X.card) :
    (∑ x ∈ X, ‖g x-k x‖)*(q:ℝ)^j ≤ (J+2:ℝ)*X.card := by
  refine (mul_le_mul_of_nonneg_right (sum_le_sum fun x _ =>
    norm_sub_le_norm_sub_add_norm_sub (g x) (h x) (k x)) (by positivity)).trans ?_
  rw [sum_add_distrib,add_mul,add_mul]
  exact add_le_add h₁ h₂
end
end CubicRows
end

section
/- WeightedTail -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical
variable {K ι : Type*} [Field K] [Fintype K] [CharP K 3] [Fintype ι]
  {m w s r ℓ n b u e j : ℕ} {d : ι → ℕ}
  {E : K[X]} {c : K} {ψ : AddChar K ℂ}


theorem weighted_tail (hψ : ψ.IsPrimitive)
    (U : ι → Finset K[X]) (T S : Finset K[X])
    (hu : ∀ i, ∀ p ∈ U i, p.Monic ∧ Irreducible p ∧ p.natDegree = d i)
    (hmin : ∀ i, (Fintype.card ι+1)*Fintype.card K^b ≤ (U i).card)
    (hN : (Fintype.card ι+1)*Fintype.card K^b ≤ T.card)
    (hm : ∀ i, 6*d i ≤ 2*n+s) (hℓ : ∑ i, d i = ℓ) (hl : 0 < ℓ)
    (hT : ∀ p ∈ T, p.Monic ∧ Irreducible p ∧ p.natDegree = s)
    (hs : s ≤ 2*n) (hr : r = 3*ℓ+n) (hS : S ⊆ M K r)
    (hd : divCap K (2*n) (Fintype.card K^u)) (hn : 4*b+1 ≤ n)
    (hw : s+2*r+3*w ≤ m+2) (hlm : 3*ℓ < m)
    (hc : c ≠ 0) (C₀ : K[X])
    (hp : ∀ v ∈ Fintype.piFinset U, ∀ D ∈ T, ∀ P ∈ S, IsCoprime (E*D*P) (∏ i, v i))
    (hcount : Fintype.card K^r ≤ Fintype.card K^e*S.card) (a : ℕ)
    (hb : e+2*j ≤ b) (hj : j ≤ w) (hj' : ∀ i, j ≤ d i) :
    let Z := Fintype.piFinset U ×ˢ T
    let X := V K m
    let L := modeSet K m \ highModes (modeSet K m) w r s b u (Fintype.card ι)
    let g := meanPool Z.card S.card (total c C₀ E a Z S)
    let h := meanPool Z.card S.card (kept c C₀ E a Z S)
    (∑ x ∈ X, ‖g x - partialWave X (tone ψ) L h x‖) *
      (Fintype.card K:ℝ)^j ≤ (Fintype.card ι+2:ℝ)*X.card := by
  intro Z X L g h
  have hz : 0 < Z.card := by
    unfold Z
    rw [card_product,Fintype.card_piFinset]
    have hpos : 0 < (Fintype.card ι+1)*Fintype.card K^b :=
      Nat.mul_pos (by omega) (pow_pos Fintype.card_pos _)
    exact Nat.mul_pos (Finset.prod_pos fun i _ => hpos.trans_le (hmin i)) (hpos.trans_le hN)
  have hsp : 0 < S.card := by
    by_contra! h'
    rw [Nat.eq_zero_of_le_zero h',mul_zero] at hcount
    exact (not_lt_of_ge hcount) (pow_pos Fintype.card_pos _)
  refine mean_tail X g h _ ?_ ?_
  · refine mean_cost X _ _ (kept_le c C₀ E a Z S) hz hsp Fintype.card_pos le_rfl ?_
    unfold X
    rw [V_card]
    exact pool_loss U T S hu hj' hℓ hl hT hS (by omega) hlm hc C₀ a hp
  · exact l1_energy (real_transform hψ m) (filter_subset _ _) Fintype.card_pos hb
      (weighted_high hψ U T S hu hmin hN hm hℓ hl hT hs hr hS hd hn hw hlm hc C₀ hp hcount a)
end
end CubicRows
end

section
/- ShortRelation -/
namespace CubicRows
noncomputable section
open Finset Polynomial Module
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] {k w m : ℕ} {f t : Test K}

omit [Fintype K] in
def relationMap (U : Submodule K (Fin w → K)) (hk : k ≤ w) :
    (Fin k → K) →ₗ[K] Module.Dual K U where
  toFun a := ∑ i : Fin k, a i • ((LinearMap.proj (Fin.castLE hk i)).comp U.subtype)
  map_add' a b := by simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' c a := by simp only [Pi.smul_apply,RingHom.id_apply,Finset.smul_sum,smul_smul,smul_eq_mul]

omit [Fintype K] in
theorem short_relation (U : Submodule K (Fin w → K)) (hk : k ≤ w) (h : finrank K U < k) :
    ∃ a : Fin k → K, a ≠ 0 ∧ ∀ z ∈ U, ∑ i, a i*z (Fin.castLE hk i) = 0 := by
  have he : finrank K (Module.Dual K U) < finrank K (Fin k → K) := by
    rw [Subspace.dual_finrank_eq,Module.finrank_pi,Fintype.card_fin]
    exact h
  obtain ⟨a,ha,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := relationMap U hk) he)
  refine ⟨a,hn,fun z hz => ?_⟩
  have e := congrArg (fun g : Module.Dual K U => g ⟨z,hz⟩) (LinearMap.mem_ker.mp ha)
  simpa only [relationMap,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.sum_apply,
    LinearMap.smul_apply,LinearMap.comp_apply,Submodule.subtype_apply,LinearMap.proj_apply,
    smul_eq_mul,LinearMap.zero_apply] using e

omit [Fintype K] in
theorem relation_poly {a : Fin k → K} (ha : a ≠ 0) :
    let R := ∑ i : Fin k, C (a i)*X^(3*i.val)
    R ≠ 0 ∧ R.natDegree < 3*k := by
  intro R
  let B := (degreeLTEquiv K k).symm a
  have hB : B.val ≠ 0 := fun h => ha ((degreeLTEquiv K k).symm.injective
    (Subtype.ext (show B.val = ((degreeLTEquiv K k).symm 0).val by rw [map_zero,h];rfl)))
  have he : R = expand K 3 B.val := by
    have hh : B.val = ∑ i : Fin k, C (a i)*X^i.val := by
      simp only [C_mul_X_pow_eq_monomial];rfl
    rw [hh,map_sum]
    simp only [map_mul,map_pow,expand_C,expand_X,←pow_mul,R]
  rw [he,natDegree_expand,Nat.mul_comm _ 3]
  exact ⟨(expand_ne_zero (by decide : 0 < 3)).mpr hB,
    Nat.mul_lt_mul_of_pos_left ((natDegree_lt_iff_degree_lt hB).mpr
      (mem_degreeLT.mp B.property)) (by decide : 0 < 3)⟩

theorem low_pair (hk : k ≤ w)
    (h : probe (scan w f) 1 m + probe (scan w t) 1 m < k) :
    ∃ R : K[X], R ≠ 0 ∧ R.natDegree < 3*k ∧
      ∀ z ∈ V K m, f (R*z) = 0 ∧ t (R*z) = 0 := by
  let : Fintype (degreeLT K m) := Fintype.ofEquiv _ (degreeLTEquiv K m).symm.toEquiv
  let U := (onBox (scan w f) 1 m).range
  let W := (onBox (scan w t) 1 m).range
  have hh : finrank K ↥(U ⊔ W) < k := by
    have he := Submodule.finrank_sup_add_finrank_inf_eq U W
    change finrank K U + finrank K W < k at h
    omega
  obtain ⟨a,ha,hs⟩ := short_relation (U ⊔ W) hk hh
  let R := ∑ i : Fin k, C (a i)*X^(3*i.val)
  refine ⟨R,(relation_poly ha).1,(relation_poly ha).2,?_⟩
  intro z hz
  have hel (g : Test K) (hg : (onBox (scan w g) 1 m).range ≤ U ⊔ W) : g (R*z) = 0 := by
    have hv : scan w g z ∈ (onBox (scan w g) 1 m).range := by
      refine ⟨⟨z,mem_degreeLT.mpr (V_small hz)⟩,?_⟩
      change scan w g (1*z) = _
      rw [one_mul]
    refine Eq.trans ?_ (hs _ (hg hv))
    rw [show R = ∑ i : Fin k, C (a i)*X^(3*i.val) from rfl,sum_mul,map_sum]
    refine sum_congr rfl fun i _ => ?_
    change g _ = a i*g (z*X^(3*i.val))
    rw [mul_assoc,mul_comm _ z,Polynomial.C_mul',map_smul,smul_eq_mul]
  exact ⟨hel f le_sup_left,hel t le_sup_right⟩
end
end CubicRows
end

section
/- LowSeparate -/
namespace CubicRows
noncomputable section
open Finset Polynomial AdjoinRoot
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] {k w m l : ℕ} {Q R : K[X]} {f t : Test K}

theorem split_mode (hQ : Q.Monic) (hR : R ≠ 0) (hc : IsCoprime R Q)
    (hl : 3*Q.natDegree ≤ l) (hm : R.natDegree+3*Q.natDegree ≤ m)
    (hr : ∀ y ∈ V K l, f (R*y) = 0 ∧ t (R*y) = 0)
    (hx : ∀ x ∈ V K m, Q^3 ∣ x → f x = t x) :
    ∀ z ∈ V K m, f z = t z := by
  intro z hz
  let u := (unit_mk hc).unit.mulLeft.symm (mk (Q^3) z)
  let y := rep (hQ.pow 3) u
  have hy : y.degree < ↑(3*Q.natDegree) := by
    obtain ⟨p,hp⟩ := mk_surjective u
    unfold y
    rw [←hp]
    exact (degree_modByMonic_lt p (hQ.pow 3)).trans_eq (by
      rw [degree_eq_natDegree (hQ.pow 3).ne_zero,natDegree_pow])
  have hdeg : (R*y).degree < ↑m := by
    rw [degree_mul,degree_eq_natDegree hR]
    refine (WithBot.add_lt_add_left (by simp : (↑R.natDegree : WithBot ℕ) ≠ ⊥) hy).trans_le ?_
    rw [←Nat.cast_add];exact WithBot.coe_le_coe.mpr hm
  have hd : Q^3 ∣ z-R*y := by
    rw [←mk_eq_mk,map_mul,show mk (Q^3) y = u from mk_leftInverse (hQ.pow 3) u]
    exact (unit_mk hc).unit.mulLeft.apply_symm_apply (mk (Q^3) z) |>.symm
  have he := hx _ (memV.mpr ((degree_sub_le _ _).trans_lt (max_lt (V_small hz) hdeg))) hd
  obtain ⟨hf,ht⟩ := hr y (memV.mpr (hy.trans_le (WithBot.coe_le_coe.mpr hl)))
  rwa [map_sub,map_sub,hf,ht,sub_zero,sub_zero] at he

theorem separate_low (hQ : Q.Monic)
    (rough : ∀ R : K[X], R ≠ 0 → R.natDegree < 3*k → IsCoprime R Q)
    (hl : 3*Q.natDegree ≤ l) (hm : 3*k+3*Q.natDegree ≤ m)
    (hk : k ≤ w) (hf : f ∈ modeSet K m) (ht : t ∈ modeSet K m)
    (h : probe (scan w f) 1 l + probe (scan w t) 1 l < k)
    (hn : f ≠ t) :
    ¬ ∀ x ∈ V K m, Q^3 ∣ x → f x = t x := by
  intro hx
  obtain ⟨R,hR,hdeg,hr⟩ := low_pair hk h
  obtain ⟨z,hz,hne⟩ := mode_sep hf ht hn
  exact hne (split_mode hQ hR (rough R hR hdeg) hl (by omega) hr hx z hz)

omit [Fintype K] in
theorem products_rough {ι : Type*} [Fintype ι] {v : ι → K[X]}
    (hi : ∀ i, Irreducible (v i)) (hd : ∀ i, 3*k ≤ (v i).natDegree) :
    ∀ R : K[X], R ≠ 0 → R.natDegree < 3*k → IsCoprime R (∏ i, v i) := by
  intro R hR hr
  apply IsCoprime.prod_right
  intro i _
  apply IsCoprime.symm
  apply (hi i).coprime_iff_not_dvd.mpr
  exact fun h => (not_lt_of_ge (hd i |>.trans (natDegree_le_of_dvd h hR))) hr
end
end CubicRows
end

section
/- OrthMask -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical ComplexConjugate
variable {K : Type*} [Field K] [Fintype K] {k w m l : ℕ} {Q : K[X]}
  {ψ : AddChar K ℂ} {f t : Test K}

theorem orth_weight (hψ : ψ.IsPrimitive)
    (h : ¬ ∀ z ∈ V K m, Q^3 ∣ z → f z = t z)
    (a : K[X] → ℝ) (ha : ∀ x z, Q^3 ∣ z → a (x+z) = a x) :
    ∑ x ∈ V K m, (a x:ℂ)*tone ψ t x*conj (tone ψ f x) = 0 := by
  have he := mask_vanish hψ h (fun x => (a x:ℂ)) (fun x z hd => by rw [ha x z hd])
  exact (div_eq_zero_iff.mp he).resolve_right (by
    rw [V_card,Nat.cast_pow];exact pow_ne_zero _ (by exact_mod_cast Fintype.card_pos.ne'))

theorem orth_main (ψ : AddChar K ℂ) (f : Test K) (a : K[X] → ℝ) (m : ℕ) :
    ∑ x ∈ V K m, (a x:ℂ)*tone ψ f x*conj (tone ψ f x) = ∑ x ∈ V K m, (a x:ℂ) := by
  simp only [mul_assoc,Complex.mul_conj',tone,AddChar.norm_apply,Complex.ofReal_one,one_pow,mul_one]

theorem low_orth (hψ : ψ.IsPrimitive) (hQ : Q.Monic)
    (rough : ∀ R : K[X], R ≠ 0 → R.natDegree < 3*k → IsCoprime R Q)
    (hl : 3*Q.natDegree ≤ l) (hm : 3*k+3*Q.natDegree ≤ m) (hk : k ≤ w)
    (T : Finset (Test K)) (ht : T ⊆ modeSet K m)
    (h : ∀ f ∈ T, ∀ t ∈ T, probe (scan w f) 1 l + probe (scan w t) 1 l < k)
    (a : K[X] → ℝ) (ha : ∀ x z, Q^3 ∣ z → a (x+z) = a x)
    (c : Test K → ℂ) (f : Test K) (hf : f ∈ T) :
    ∑ x ∈ V K m, (a x:ℂ)*synth T (tone ψ) c x*conj (tone ψ f x) =
      c f * ∑ x ∈ V K m, (a x:ℂ) := by
  calc
    _ = ∑ t ∈ T, c t * ∑ x ∈ V K m, (a x:ℂ)*tone ψ t x*conj (tone ψ f x) := by
      simp only [synth,mul_sum,sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [sum_eq_single f]
      · rw [orth_main]
      · intro t ht' hn
        rw [orth_weight hψ (separate_low hQ rough hl hm hk (ht hf) (ht ht') (h f hf t ht') hn.symm) a ha,mul_zero]
      exact fun hn => (hn hf).elim
end
end CubicRows
end

section
/- WeightedGram -/
namespace CubicRows
noncomputable section
open Finset
open scoped ComplexConjugate Classical
variable {α β : Type*} {X : Finset α} {T : Finset β} {p : β → α → ℂ} {a : α → ℝ}

def isGram (X : Finset α) (T : Finset β) (p : β → α → ℂ) (a : α → ℝ) :=
  ∀ c : β → ℂ, ∀ f ∈ T, ∑ x ∈ X, (a x:ℂ)*synth T p c x*conj (p f x) =
      c f * ∑ x ∈ X, (a x:ℂ)

theorem expand_synth (X : Finset α) (T : Finset β) (p : β → α → ℂ)
    (g : α → ℂ) (c : β → ℂ) :
    ∑ x ∈ X, g x * conj (synth T p c x) =
    ∑ f ∈ T, conj (c f) * ∑ x ∈ X, g x * conj (p f x) := by
  simp only [synth,map_sum,map_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem gram_energy (h : isGram X T p a) (c : β → ℂ) :
    ∑ x ∈ X, a x*‖synth T p c x‖^2 = (∑ x ∈ X, a x) * ∑ f ∈ T, ‖c f‖^2 := by
  have hh := expand_synth X T p (fun x => (a x:ℂ)*synth T p c x) c
  rw [sum_congr rfl (fun f hf => congrArg (conj (c f) * ·) (h c f hf))] at hh
  simp only [mul_assoc,Complex.mul_conj'] at hh
  have hr : (∑ f ∈ T, conj (c f)*(c f * ∑ x ∈ X, (a x:ℂ))) =
      (∑ x ∈ X, (a x:ℂ)) * ∑ f ∈ T, (‖c f‖:ℂ)^2 := by
    rw [mul_sum]
    exact sum_congr rfl fun f _ => by rw [←Complex.mul_conj'];ring
  exact_mod_cast hh.trans hr

theorem inner_coeff (hX : 0 < X.card) (T : Finset β) (p : β → α → ℂ) (g : α → ℂ) :
    ∑ x ∈ X, g x * conj (partialWave X p T g x) =
    ((X.card:ℝ) * ∑ f ∈ T, ‖ft X p g f‖^2 : ℝ) := by
  rw [partialWave,expand_synth]
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun f _ => ?_
  have he : (∑ x ∈ X, g x * conj (p f x)) = ft X p g f * X.card := by
    rw [ft,div_mul_cancel₀ _ (by exact_mod_cast hX.ne')]
  rw [he,←Complex.mul_conj']
  ring

theorem gram_bessel (h : isGram X T p a) (hX : 0 < X.card)
    (ha : ∀ x ∈ X, 0 ≤ a x) (g : α → ℂ) (hg : ∀ x ∈ X, ‖g x‖ ≤ a x) :
    (X.card:ℝ)^2 * ∑ f ∈ T, ‖ft X p g f‖^2 ≤ (∑ x ∈ X, a x)^2 := by
  let b := ∑ f ∈ T, ‖ft X p g f‖^2
  let y := partialWave X p T g
  have hb : 0 ≤ b := sum_nonneg fun _ _ => sq_nonneg _
  rcases hb.eq_or_lt with hz|hp
  · change (X.card:ℝ)^2*b ≤ _
    rw [←hz,mul_zero];exact sq_nonneg _
  have hi : (X.card:ℝ)*b ≤ ∑ x ∈ X, a x*‖y x‖ := by
    have h₀ : (X.card:ℝ)*b = ‖∑ x ∈ X, g x*conj (y x)‖ := by
      rw [inner_coeff hX T p g,Complex.norm_real,Real.norm_of_nonneg
        (mul_nonneg (Nat.cast_nonneg _) hb)]
    rw [h₀]
    refine (norm_sum_le _ _).trans (sum_le_sum fun x hx => ?_)
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right (hg x hx) (norm_nonneg _)
  have hh := sum_sq_le_sum_mul_sum_of_sq_le_mul X (r := fun x => a x*‖y x‖)
    (g := fun x => a x*‖y x‖^2) ha (fun x hx => mul_nonneg (ha x hx) (sq_nonneg _))
    (fun _ _ => le_of_eq (by ring))
  have hs := (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hb) hi 2).trans hh
  rw [show (∑ x ∈ X, a x*‖y x‖^2) = (∑ x ∈ X, a x)*b from gram_energy h _] at hs
  apply (mul_le_mul_iff_left₀ hp).mp
  change (X.card:ℝ)^2*b*b ≤ _
  linarith only [hs]
end
end CubicRows
end

section
/- LowWeights -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 3] {k w m l : ℕ}
  {Q E D P : K[X]} {ψ : AddChar K ℂ} {T : Finset (Test K)} {c : K}

structure Low (m w l k : ℕ) (Q : K[X]) (T : Finset (Test K)) : Prop where
  monic : Q.Monic
  rough : ∀ R : K[X], R ≠ 0 → R.natDegree < 3*k → IsCoprime R Q
  width : 3*Q.natDegree ≤ l
  room : 3*k+3*Q.natDegree ≤ m
  length : k ≤ w
  modes : T ⊆ modeSet K m
  small : ∀ f ∈ T, ∀ t ∈ T, probe (scan w f) 1 l + probe (scan w t) 1 l < k

omit [CharP K 3] in
theorem low_gram (hψ : ψ.IsPrimitive) (H : Low m w l k Q T)
    (a : K[X] → ℝ) (ha : ∀ x z, Q^3 ∣ z → a (x+z) = a x) :
    isGram (V K m) T (tone ψ) a :=
  low_orth hψ H.monic H.rough H.width H.room H.length T H.modes H.small a ha

omit [Fintype K] in
theorem weight_period (c : K) (C₀ E D P Q x z : K[X]) (hz : Q^3 ∣ z) :
    weight c C₀ E D P Q (x+z) = weight c C₀ E D P Q x := by
  obtain ⟨t,rfl⟩ := hz
  have h : Q^3 ∣ critical c C₀ E D P (x+Q^3*t) - critical c C₀ E D P x := by
    rw [critical_diff,add_sub_cancel_left,
      show C c*E*(Q^3*t)*P = Q^3*(C c*E*t*P) by ring,wr,derivative_mul,deriv_cube,zero_mul,zero_add]
    exact dvd_sub (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  exact if_congr (dvd_iff_dvd_of_dvd_sub h) rfl rfl

theorem low_sample (hψ : ψ.IsPrimitive) (H : Low m w l k Q T)
    (hl : 0 < Q.natDegree) (hm : 3*Q.natDegree < m)
    (hc : c ≠ 0) (hcop : IsCoprime (E*D*P) Q) (C₀ : K[X]) (a : ℕ) :
    ∑ f ∈ T, ‖ft (V K m) (tone ψ) (fun x => (sample c C₀ E D Q P a x:ℂ)) f‖^2 ≤ 1 := by
  have he := V_mass H.monic hl hm hcop.of_mul_left_left.of_mul_left_left
    hcop.of_mul_left_left.of_mul_left_right hcop.of_mul_left_right hc C₀
  have hx : 0 < (V K m).card := by rw [V_card];exact pow_pos Fintype.card_pos _
  have hb := gram_bessel (low_gram hψ H (fun x => (weight c C₀ E D P Q x:ℝ))
    (fun x z hz => by rw [weight_period _ _ _ _ _ _ _ _ hz])) hx (fun _ _ => Nat.cast_nonneg _)
    (fun x => (sample c C₀ E D Q P a x:ℂ)) (fun x _ => by
      rw [Complex.norm_natCast]
      apply Nat.cast_le.mpr
      unfold sample
      split <;> omega)
  rw [←Nat.cast_sum,he,←V_card] at hb
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < ((V K m).card:ℝ)^2)).mp
    (hb.trans_eq (mul_one _).symm)
end
end CubicRows
end

section
/- GramTransfer -/
namespace CubicRows
noncomputable section
open Finset
open scoped Classical ComplexConjugate
variable {α β ι : Type*} {X : Finset α} {T F : Finset β} {p : β → α → ℂ} {a : α → ℝ}

theorem gram_sum (S : Finset ι) (g : ι → α → ℝ) (h : ∀ i ∈ S, isGram X T p (g i)) :
    isGram X T p (fun x => ∑ i ∈ S, g i x) := by
  intro c f hf
  simp only [Complex.ofReal_sum,sum_mul]
  rw [sum_comm,sum_comm (s := X),mul_sum]
  exact sum_congr rfl fun i hi => h i hi c f hf

theorem gram_l1 (H : Transform X F p) (ht : T ⊆ F) (h : isGram X T p a)
    (ha : ∀ x ∈ X, 0 ≤ a x) (g : α → ℂ) (hg : ∀ x ∈ X, ‖g x‖ ≤ a x) :
    ∑ x ∈ X, ‖partialWave X p T g x‖ ≤ ∑ x ∈ X, a x := by
  apply le_of_sq_le_sq _ (sum_nonneg ha)
  refine sq_sum_le_card_mul_sum_sq.trans ?_
  rw [partialWave,H.energy T ht,←mul_assoc,←sq]
  exact gram_bessel h H.positive ha g hg

theorem wave_cost (H : Transform X F p) (ht : T ⊆ F)
    (a g h : α → ℕ) (ha : isGram X T p (fun x => (a x:ℝ)))
    (hg : ∀ x, h x ≤ g x) (he : ∀ x, g x - h x ≤ a x)
    {M N J q j : ℕ} (hm : 0 < M) (hn : 0 < N)
    (hc : (∑ x ∈ X, a x) * q^j ≤ M*(N*(J*X.card))) :
    (∑ x ∈ X, ‖partialWave X p T (meanPool M N g) x -
      partialWave X p T (meanPool M N h) x‖) * (q:ℝ)^j ≤ (J:ℝ)*X.card := by
  let d := fun x => (g x:ℂ) - h x
  have hd : ∑ x ∈ X, ‖partialWave X p T d x‖ ≤ ((∑ x ∈ X, a x : ℕ):ℝ) := by
    rw [Nat.cast_sum]
    refine gram_l1 H ht ha (fun _ _ => Nat.cast_nonneg _) d ?_
    intro x _
    unfold d
    rw [←Nat.cast_sub (hg x),Complex.norm_natCast]
    exact Nat.cast_le.mpr (he x)
  have hx (x) : partialWave X p T (meanPool M N g) x - partialWave X p T (meanPool M N h) x =
      partialWave X p T d x / (M*N:ℂ) := by
    unfold partialWave synth
    rw [←sum_sub_distrib,Finset.sum_div]
    refine sum_congr rfl fun f _ => ?_
    rw [mean_coefficient,mean_coefficient,←sub_mul,←sub_div,div_mul_eq_mul_div]
    simp only [ft,d,sub_mul,sum_sub_distrib,sub_div]
  simp_rw [hx,norm_div,norm_mul,Complex.norm_natCast,←Finset.sum_div]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right hd (by positivity)).trans ?_
  norm_cast
  exact hc.trans_eq (by ring)
end
end CubicRows
end

section
/- RawCost -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical
variable {K ι : Type*} [Field K] [Fintype K] [CharP K 3] [Fintype ι]
  {m w s r ℓ n b u k l : ℕ} {d : ι → ℕ}
  {E : K[X]} {c : K} {ψ : AddChar K ℂ}

def spill (c : K) (C₀ E D Q P x : K[X]) :=
    if ¬ IsCoprime (C₀+C c*E*x) Q then weight c C₀ E D P Q x else 0

omit [Fintype K] in
theorem spill_period (c : K) (C₀ E D Q P x z : K[X]) (hz : Q^3 ∣ z) :
    spill c C₀ E D Q P (x+z) = spill c C₀ E D Q P x := by
  rw [spill,spill,weight_period _ _ _ _ _ _ _ _ hz,mul_add,←add_assoc]
  obtain ⟨v,hv⟩ := (dvd_pow_self Q (by decide : 3 ≠ 0)).trans hz
  rw [hv,mul_left_comm (C c*E) Q,IsCoprime.add_mul_left_left_iff]

def wasted (c : K) (C₀ E : K[X]) := pool (ι := ι) (spill c C₀ E)

omit [Fintype K] [CharP K 3] in
theorem pool_major (c : K) (C₀ E : K[X]) (Z : Finset ((ι → K[X]) × K[X])) (S : Finset K[X])
    (a : ℕ) (x : K[X]) :
    total c C₀ E a Z S x - kept c C₀ E a Z S x ≤ wasted c C₀ E Z S x := by
  apply Nat.sub_le_iff_le_add.mpr
  unfold kept total wasted pool
  rw [←sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  rw [←sum_add_distrib]
  refine sum_le_sum fun P _ => ?_
  dsimp only [spill,retain,sample]
  split_ifs <;> omega

theorem gram_waste (hψ : ψ.IsPrimitive) (c : K) (C₀ E : K[X]) (Z : Finset ((ι → K[X]) × K[X]))
    (S : Finset K[X]) (L : Finset (Test K))
    (hlow : ∀ z ∈ Z, Low m w l k (∏ i, z.1 i) L) :
    isGram (V K m) L (tone ψ) (fun x => (wasted c C₀ E Z S x:ℝ)) := by
  simp only [wasted,pool,Nat.cast_sum]
  refine gram_sum Z (fun z x => ∑ P ∈ S, (spill c C₀ E z.2 (∏ i, z.1 i) P x:ℝ)) fun z hz => ?_
  refine gram_sum S (fun P x => (spill c C₀ E z.2 (∏ i, z.1 i) P x:ℝ)) fun P _ => ?_
  exact low_gram hψ (hlow z hz) _ (fun x y h => by rw [spill_period _ _ _ _ _ _ _ _ h])

theorem waste_bound (U : ι → Finset K[X]) (T S : Finset K[X])
    (hu : ∀ i, ∀ p ∈ U i, p.Monic ∧ Irreducible p ∧ p.natDegree = d i)
    (hd : ∀ i, b ≤ d i) (hℓ : ∑ i, d i = ℓ) (hl : 0 < ℓ)
    (hT : ∀ p ∈ T, p.Monic ∧ Irreducible p ∧ p.natDegree = s)
    (hS : S ⊆ M K r) (hw : s+2*r+3*b ≤ m+2) (hlm : 3*ℓ < m)
    (hc : c ≠ 0) (C₀ : K[X])
    (hp : ∀ v ∈ Fintype.piFinset U, ∀ D ∈ T, ∀ P ∈ S, IsCoprime (E*D*P) (∏ i, v i)) :
    let Z := Fintype.piFinset U ×ˢ T
    (∑ x ∈ V K m, wasted c C₀ E Z S x) * Fintype.card K^b ≤
      Z.card * (S.card * (Fintype.card ι * Fintype.card K^m)) := by
  intro Z
  unfold wasted pool
  rw [sum_comm,sum_mul]
  refine le_trans (sum_le_card_nsmul _ _ (S.card*(Fintype.card ι*Fintype.card K^m)) ?_)
    (by rw [smul_eq_mul])
  intro z hz
  obtain ⟨hv,hD⟩ := mem_product.mp hz
  have h (i) := hu i _ (Fintype.mem_piFinset.mp hv i)
  have hq := monic_prod_of_monic univ z.1 (fun i _ => (h i).1)
  have he : (∏ i, z.1 i).natDegree = ℓ := by
    rw [natDegree_prod _ _ (fun i _ => (h i).1.ne_zero)]
    exact (sum_congr rfl fun i _ => (h i).2.2).trans hℓ
  rw [sum_comm,sum_mul]
  refine le_trans (sum_le_card_nsmul _ _ (Fintype.card ι*Fintype.card K^m) ?_)
    (by rw [smul_eq_mul])
  intro P hP
  exact cutoff_all hq (by omega) (by omega) hc (hp _ hv _ hD P hP)
    (by rwa [(hT _ hD).2.2,(memM.mp (hS hP)).2]) z.1 rfl
    (fun i => (h i).2.1) (fun i => (hd i).trans_eq (h i).2.2.symm) C₀
end
end CubicRows
end

section
/- Uncut -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical
variable {K ι : Type*} [Field K] [Fintype K] [CharP K 3] [Fintype ι]
  {m w s r ℓ n b u e j k : ℕ} {d : ι → ℕ}
  {E : K[X]} {c : K} {ψ : AddChar K ℂ}


theorem uncut_tail (hψ : ψ.IsPrimitive)
    (U : ι → Finset K[X]) (T S : Finset K[X])
    (hu : ∀ i, ∀ p ∈ U i, p.Monic ∧ Irreducible p ∧ p.natDegree = d i)
    (hmin : ∀ i, (Fintype.card ι+1)*Fintype.card K^b ≤ (U i).card)
    (hN : (Fintype.card ι+1)*Fintype.card K^b ≤ T.card)
    (hm : ∀ i, 6*d i ≤ 2*n+s) (hℓ : ∑ i, d i = ℓ) (hl : 0 < ℓ)
    (hT : ∀ p ∈ T, p.Monic ∧ Irreducible p ∧ p.natDegree = s)
    (hs : s ≤ 2*n) (hr : r = 3*ℓ+n) (hS : S ⊆ M K r)
    (hd : divCap K (2*n) (Fintype.card K^u)) (hn : 4*b+1 ≤ n)
    (hw : s+2*r+3*w ≤ m+2) (hlm : 3*ℓ < m)
    (hc : c ≠ 0) (C₀ : K[X])
    (hp : ∀ v ∈ Fintype.piFinset U, ∀ D ∈ T, ∀ P ∈ S, IsCoprime (E*D*P) (∏ i, v i))
    (hcount : Fintype.card K^r ≤ Fintype.card K^e*S.card) (a : ℕ)
    (hb : e+2*j ≤ b) (hj : j ≤ w) (hj' : ∀ i, j ≤ d i)
    (hk : 2*(2^Fintype.card ι*(2*(4*b+u+2))) ≤ k)
    (hkw : k ≤ w) (hkq : ∀ i, 3*k ≤ d i) (hkm : 3*k+3*ℓ ≤ m) :
    let Z := Fintype.piFinset U ×ˢ T
    let X := V K m
    let L := modeSet K m \ highModes (modeSet K m) w r s b u (Fintype.card ι)
    let g := meanPool Z.card S.card (total c C₀ E a Z S)
    (∑ x ∈ X, ‖g x - partialWave X (tone ψ) L g x‖) *
      (Fintype.card K:ℝ)^j ≤ (2*Fintype.card ι+2:ℝ)*X.card := by
  intro Z X L g
  let h := meanPool Z.card S.card (kept c C₀ E a Z S)
  have hz : 0 < Z.card := by
    unfold Z
    rw [card_product,Fintype.card_piFinset]
    have hpos : 0 < (Fintype.card ι+1)*Fintype.card K^b :=
      Nat.mul_pos (by omega) (pow_pos Fintype.card_pos _)
    exact Nat.mul_pos (Finset.prod_pos fun i _ => hpos.trans_le (hmin i)) (hpos.trans_le hN)
  have hsp : 0 < S.card := by
    by_contra! h'
    rw [Nat.eq_zero_of_le_zero h',mul_zero] at hcount
    exact (not_lt_of_ge hcount) (pow_pos Fintype.card_pos _)
  have ht : L ⊆ modeSet K m := sdiff_subset
  have hlow (z : (ι → K[X]) × K[X]) (hz : z ∈ Z) : Low m w (2*r+s) k (∏ i, z.1 i) L := by
    obtain ⟨hv,_⟩ := mem_product.mp hz
    have h' (i) := hu i _ (Fintype.mem_piFinset.mp hv i)
    have he : (∏ i, z.1 i).natDegree = ℓ := by
      rw [natDegree_prod _ _ (fun i _ => (h' i).1.ne_zero)]
      exact (sum_congr rfl fun i _ => (h' i).2.2).trans hℓ
    refine ⟨monic_prod_of_monic _ _ (fun i _ => (h' i).1),
      products_rough (fun i => (h' i).2.1) (fun i => (hkq i).trans_eq (h' i).2.2.symm),
      by omega,by omega,hkw,ht,?_⟩
    have small (f) (hf : f ∈ L) :
        probe (scan w f) 1 (2*r+s) < 2^Fintype.card ι*(2*(4*b+u+2)) := by
      obtain ⟨hf,hn⟩ := mem_sdiff.mp hf
      exact lt_of_not_ge fun hge => hn (mem_filter.mpr ⟨hf,hge⟩)
    intro f hf t ht'
    have := small f hf
    have := small t ht'
    omega
  have h₁ : (∑ x ∈ X, ‖g x - partialWave X (tone ψ) L h x‖) *
      (Fintype.card K:ℝ)^j ≤ (Fintype.card ι+2:ℝ)*X.card :=
    weighted_tail hψ U T S hu hmin hN hm hℓ hl hT hs hr hS hd hn hw hlm hc C₀ hp hcount a hb hj hj'
  have h₂ : (∑ x ∈ X, ‖partialWave X (tone ψ) L g x - partialWave X (tone ψ) L h x‖) *
      (Fintype.card K:ℝ)^j ≤ (Fintype.card ι:ℝ)*X.card := by
    refine wave_cost (real_transform hψ m) ht _ _ _ (gram_waste hψ c C₀ E Z S L hlow)
      (kept_le c C₀ E a Z S) (pool_major c C₀ E Z S a) hz hsp ?_
    rw [V_card]
    exact waste_bound U T S hu hj' hℓ hl hT hS (by omega) hlm hc C₀ hp
  refine (mul_le_mul_of_nonneg_right (sum_le_sum fun x _ =>
    norm_sub_le_norm_sub_add_norm_sub (g x) (partialWave X (tone ψ) L h x)
      (partialWave X (tone ψ) L g x)) (by positivity)).trans ?_
  simp_rw [norm_sub_rev (partialWave X (tone ψ) L h _) (partialWave X (tone ψ) L g _)]
  rw [sum_add_distrib,add_mul]
  exact (add_le_add h₁ h₂).trans_eq (by ring)
end
end CubicRows
end

section
/- Many -/
namespace CubicRows
noncomputable section
open Finset
open scoped Classical
variable {α β ι τ : Type*}

theorem pool_pair (A : Finset ι) (B : Finset τ) (g : ι → τ → ℕ) :
    (∑ i ∈ A, ∑ j ∈ B, g i j) = ∑ z ∈ A ×ˢ B, g z.1 z.2 := by
  rw [sum_product]

theorem mean_energy (X : Finset α) (p : β → α → ℂ) (T : Finset β)
    (S : Finset ι) (G : ι → α → ℕ) (hs : 0 < S.card)
    {L : ℝ} (hl : ∀ f ∈ T, ((S.filter fun i =>
      ft X p (fun x => (G i x:ℂ)) f ≠ 0).card:ℝ) ≤ L*S.card)
    (he : ∀ i ∈ S, ∑ f ∈ T, ‖ft X p (fun x => (G i x:ℂ)) f‖^2 ≤ 1)
    (hL : 0 ≤ L) :
    ∑ f ∈ T, ‖ft X p (meanPool S.card 1 (fun x => ∑ i ∈ S, G i x)) f‖^2 ≤ L := by
  let a := fun i => ft X p (fun x => (G i x:ℂ))
  have h₁ := array_bound (B := 1) S T a zero_le_one
    (mul_nonneg hL (Nat.cast_nonneg S.card)) hl (fun i hi => by rw [mul_one];exact he i hi)
  simp only [mul_one] at h₁
  have hc : (0:ℝ) < S.card := by exact_mod_cast hs
  simp only [mean_coefficient,Nat.cast_one,mul_one,Nat.cast_sum,
    ft_sum X p S (fun i x => (G i x:ℂ)),norm_div,Complex.norm_natCast,div_pow,
    ←Finset.sum_div]
  rw [div_le_iff₀ (by positivity)]
  exact h₁.trans_eq (by ring)
end
end CubicRows
end

section
/- BandLow -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical
variable {K ι : Type*} [Field K] [Fintype K] [CharP K 3] [Fintype ι]
  {m w s r k : ℕ} {E : K[X]} {c : K} {ψ : AddChar K ℂ}

def directionsAt (w : ℕ) (T S : Finset K[X]) (f : Test K) :=
  (T ×ˢ S).filter fun z => scan w f (z.1*z.2^2) = 0

theorem low_energy (hψ : ψ.IsPrimitive)
    (U : Finset (ι → K[X])) (T S : Finset K[X]) (L : Finset (Test K))
    (hU : 0 < U.card) (hT : 0 < T.card) (hS : 0 < S.card)
    (hD : T ⊆ M K s) (hr : S ⊆ M K r) (hw : s+2*r+3*w ≤ m+2)
    (hc : c ≠ 0) (C₀ : K[X]) (a : ℕ)
    (hp : ∀ v ∈ U, ∀ D ∈ T, ∀ P ∈ S, IsCoprime (E*D*P) (∏ i, v i))
    (hq : ∀ v ∈ U, 0 < (∏ i, v i).natDegree ∧ 3*(∏ i, v i).natDegree < m ∧
      Low m w (2*r+s) k (∏ i, v i) L)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hdir : ∀ f ∈ L, ((directionsAt w T S f).card:ℝ) ≤ ρ*(T ×ˢ S).card) :
    let Z := U ×ˢ T
    ∑ f ∈ L, ‖ft (V K m) (tone ψ) (meanPool Z.card S.card (total c C₀ E a Z S)) f‖^2 ≤ ρ := by
  intro Z
  let G := fun z : ((ι → K[X]) × K[X]) × K[X] =>
    sample c C₀ E z.1.2 (∏ i, z.1.1 i) z.2 a
  have hmean : meanPool Z.card S.card (total c C₀ E a Z S) =
      meanPool (Z ×ˢ S).card 1 (fun x => ∑ z ∈ Z ×ˢ S, G z x) := by
    funext x
    simp only [meanPool,total,pool,card_product,Nat.cast_mul,Nat.cast_one,mul_one,sum_product,G]
  rw [hmean]
  refine mean_energy _ _ _ _ G (by unfold Z;rw [card_product,card_product];positivity) ?_ ?_ hρ
  · intro f hf
    let σ := fun z : ((ι → K[X]) × K[X]) × K[X] => (z.1.1,z.1.2,z.2)
    have hσ : Function.Injective σ := by
      rintro ⟨⟨x,y⟩,z⟩ ⟨⟨x',y'⟩,z'⟩ h
      simpa only [σ,Prod.mk.injEq,and_assoc] using h
    refine (Nat.cast_le.mpr (card_le_card_of_injOn (t := U ×ˢ directionsAt w T S f)
      σ ?_ hσ.injOn)).trans ?_
    · intro z hz
      obtain ⟨hz,hne⟩ := mem_filter.mp hz
      obtain ⟨hv,hP⟩ := mem_product.mp hz
      obtain ⟨hu,hd⟩ := mem_product.mp hv
      refine mem_product.mpr ⟨hu,mem_filter.mpr ⟨mem_product.mpr ⟨hd,hP⟩,?_⟩⟩
      let Q := ∏ i, z.1.1 i
      exact coefficient_support hψ (memM.mp (hD hd)).2 (memM.mp (hr hP)).2 hw c C₀ E
        (fun Y => ((if ∃ B, Y = Q^3*B ∧ B ≠ 0 ∧ IsCoprime (E*z.1.2*z.2) B ∧
          ∀ p : K[X], p.Monic → Irreducible p → p ∣ B → p.natDegree ≤ 100*a
          then (if Q^3 ∣ Y then Nat.card K^(2*Q.natDegree) else 0) else 0 : ℕ):ℂ)) hne
    · unfold Z
      rw [card_product,Nat.cast_mul]
      exact (mul_le_mul_of_nonneg_left (hdir f hf) (Nat.cast_nonneg _)).trans_eq
        (by simp only [card_product,Nat.cast_mul];ring)
  · intro z hz
    obtain ⟨hv,hP⟩ := mem_product.mp hz
    obtain ⟨hu,hd⟩ := mem_product.mp hv
    obtain ⟨hl,hm,h⟩ := hq _ hu
    exact low_sample hψ h hl hm hc (hp _ hu _ hd _ hP) C₀ a
end
end CubicRows
end

section
/- Sifted -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical
variable {α β : Type*} {X R : Finset α} {T : Finset β} {p : β → α → ℂ}
  {C D A ρ : ℝ}

theorem sieve_cost (g : α → ℂ)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (hcard : R.card ≤ X.card*C*A)
    (hband : ∀ z : β → ℂ, ∑ x ∈ R, ‖synth T p z x‖^2 ≤
      (X.card*∑ f ∈ T, ‖z f‖^2) * (A*D))
    (hE : ∑ f ∈ T, ‖ft X p g f‖^2 ≤ ρ^2) :
    ∑ x ∈ R, ‖partialWave X p T g x‖ ≤ X.card*A*(Real.sqrt (C*D)*ρ) := by
  apply le_of_sq_le_sq _ (by positivity)
  refine sq_sum_le_card_mul_sum_sq.trans ?_
  have h₀ := (hband (ft X p g)).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg _)) (mul_nonneg hA hD))
  refine (mul_le_mul hcard h₀ (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_pow,mul_pow (Real.sqrt _),Real.sq_sqrt (mul_nonneg hC hD)]
  ring

theorem sieve_bands (X : Finset α) (p : β → α → ℂ) (g : α → ℂ)
    (r : β → ℕ) (I : Finset ℕ) (hr : ∀ f ∈ T, r f ∈ I)
    (D ρ : ℕ → ℝ) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hD : ∀ t ∈ I, 0 ≤ D t) (hρ : ∀ t ∈ I, 0 ≤ ρ t)
    (hc : R.card ≤ X.card*C*A)
    (hs : ∀ t ∈ I, ∀ z : β → ℂ, ∑ x ∈ R, ‖synth (T.filter fun f => r f = t) p z x‖^2 ≤
      (X.card*∑ f ∈ T.filter (fun f => r f = t), ‖z f‖^2) * (A*D t))
    (he : ∀ t ∈ I, ∑ f ∈ T.filter (fun f => r f = t), ‖ft X p g f‖^2 ≤ (ρ t)^2) :
    ∑ x ∈ R, ‖partialWave X p T g x‖ ≤ X.card*A*∑ t ∈ I, Real.sqrt (C*D t)*ρ t := by
  calc
    _ ≤ ∑ x ∈ R, ∑ t ∈ I, ‖partialWave X p (T.filter fun f => r f = t) g x‖ := by
      refine sum_le_sum fun x _ => ?_
      unfold partialWave synth
      rw [←sum_fiberwise_of_maps_to hr]
      exact norm_sum_le _ _
    _ ≤ _ := by
      rw [sum_comm,mul_sum]
      exact sum_le_sum fun t ht => sieve_cost g hC (hD t ht) hA (hρ t ht) hc (hs t ht) (he t ht)

theorem restrict_tail (X : Finset α) (p : β → α → ℂ) (g : α → ℂ)
    {Y Z : Finset β} (hy : Y ⊆ Z) (hr : R ⊆ X)
    {η δ : ℝ} (hu : (∑ x ∈ X, ‖g x - partialWave X p Z g x‖) ≤ η)
    (hm : (∑ x ∈ R, ‖partialWave X p (Z \ Y) g x‖) ≤ δ) :
    (∑ x ∈ R, ‖g x - partialWave X p Y g x‖) ≤ η+δ := by
  have hx (x) : partialWave X p Z g x - partialWave X p Y g x = partialWave X p (Z \ Y) g x :=
    (sum_sdiff_eq_sub hy).symm
  refine (sum_le_sum fun x (_ : x ∈ R) => norm_sub_le_norm_sub_add_norm_sub (g x)
    (partialWave X p Z g x) (partialWave X p Y g x)).trans ?_
  simp_rw [hx]
  rw [sum_add_distrib]
  exact add_le_add ((sum_le_sum_of_subset_of_nonneg hr (fun _ _ _ => norm_nonneg _)).trans hu) hm
end
end CubicRows
end

section
/- Coarse -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical
variable {K ι : Type*} [Field K] [Fintype K] [CharP K 3] [Fintype ι]
  {m w s r ℓ n b u e j k : ℕ} {d : ι → ℕ}
  {E : K[X]} {c : K} {ψ : AddChar K ℂ}



def coarseSet (K : Type*) [Field K] [Fintype K] (m w r s b u t : ℕ) :=
  modeSet K m \ highModes (modeSet K m) w r s b u t

def tier (w l : ℕ) (f : Test K) := probe (scan w f) 1 l

omit [CharP K 3] in
theorem coarse_low (U : ι → Finset K[X])
    (hu : ∀ i, ∀ p ∈ U i, p.Monic ∧ Irreducible p ∧ p.natDegree = d i)
    (hℓ : ∑ i, d i = ℓ) (hr : r = 3*ℓ+n)
    (hk : 2*(2^Fintype.card ι*(2*(4*b+u+2))) ≤ k)
    (hkw : k ≤ w) (hkq : ∀ i, 3*k ≤ d i) (hkm : 3*k+3*ℓ ≤ m)
    {L : Finset (Test K)} (ht : L ⊆ coarseSet K m w r s b u (Fintype.card ι))
    (v : ι → K[X]) (hv : v ∈ Fintype.piFinset U) :
    (∏ i, v i).natDegree = ℓ ∧ Low m w (2*r+s) k (∏ i, v i) L := by
  have h' (i) := hu i _ (Fintype.mem_piFinset.mp hv i)
  have he : (∏ i, v i).natDegree = ℓ := by
    rw [natDegree_prod _ _ (fun i _ => (h' i).1.ne_zero)]
    exact (sum_congr rfl fun i _ => (h' i).2.2).trans hℓ
  refine ⟨he,monic_prod_of_monic _ _ (fun i _ => (h' i).1),
    products_rough (fun i => (h' i).2.1) (fun i => (hkq i).trans_eq (h' i).2.2.symm),
    by omega,by omega,hkw,ht.trans sdiff_subset,?_⟩
  have small (f) (hf : f ∈ L) : tier w (2*r+s) f < 2^Fintype.card ι*(2*(4*b+u+2)) := by
    obtain ⟨hf,hn⟩ := mem_sdiff.mp (ht hf)
    exact lt_of_not_ge fun hge => hn (mem_filter.mpr ⟨hf,hge⟩)
  intro f hf t ht'
  change tier w (2*r+s) _ + tier w (2*r+s) _ < _
  have := small f hf
  have := small t ht'
  omega

theorem coarse_bound (hψ : ψ.IsPrimitive)
    (U : ι → Finset K[X]) (T S : Finset K[X])
    (hu : ∀ i, ∀ p ∈ U i, p.Monic ∧ Irreducible p ∧ p.natDegree = d i)
    (hmin : ∀ i, (Fintype.card ι+1)*Fintype.card K^b ≤ (U i).card)
    (hN : (Fintype.card ι+1)*Fintype.card K^b ≤ T.card)
    (hm : ∀ i, 6*d i ≤ 2*n+s) (hℓ : ∑ i, d i = ℓ) (hl : 0 < ℓ)
    (hT : ∀ p ∈ T, p.Monic ∧ Irreducible p ∧ p.natDegree = s)
    (hs : s ≤ 2*n) (hr : r = 3*ℓ+n) (hS : S ⊆ M K r)
    (hd : divCap K (2*n) (Fintype.card K^u)) (hn : 4*b+1 ≤ n)
    (hw : s+2*r+3*w ≤ m+2) (hlm : 3*ℓ < m)
    (hc : c ≠ 0) (C₀ : K[X])
    (hp : ∀ v ∈ Fintype.piFinset U, ∀ D ∈ T, ∀ P ∈ S, IsCoprime (E*D*P) (∏ i, v i))
    (hcount : Fintype.card K^r ≤ Fintype.card K^e*S.card) (a : ℕ)
    (hb : e+2*j ≤ b) (hj : j ≤ w) (hj' : ∀ i, j ≤ d i)
    (hk : 2*(2^Fintype.card ι*(2*(4*b+u+2))) ≤ k)
    (hkw : k ≤ w) (hkq : ∀ i, 3*k ≤ d i) (hkm : 3*k+3*ℓ ≤ m)
    (R : Finset K[X]) (hR : R ⊆ V K m)
    (Y : Finset (Test K)) (hY : Y ⊆ coarseSet K m w r s b u (Fintype.card ι))
    (I : Finset ℕ) (hI : ∀ f ∈ coarseSet K m w r s b u (Fintype.card ι) \ Y, tier w (2*r+s) f ∈ I)
    (A C : ℝ) (D ρ : ℕ → ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hD : ∀ t ∈ I, 0 ≤ D t) (hρ : ∀ t ∈ I, 0 ≤ ρ t)
    (hcard : (R.card:ℝ) ≤ (Fintype.card K:ℝ)^m*C*A)
    (hsieve : ∀ t ∈ I, ∀ W ⊆ modeSet K m, (∀ f ∈ W, tier w (2*r+s) f ≤ t) →
      ∀ z : Test K → ℂ, ∑ x ∈ R, ‖synth W (tone ψ) z x‖^2 ≤
        ((Fintype.card K:ℝ)^m*∑ f ∈ W, ‖z f‖^2)*(A*D t))
    (hdir : ∀ f ∈ modeSet K m, tier w (2*r+s) f ∈ I →
      ((directionsAt w T S f).card:ℝ) ≤ (ρ (tier w (2*r+s) f))^2*(T ×ˢ S).card) :
    let Z := Fintype.piFinset U ×ˢ T
    let g := meanPool Z.card S.card (total c C₀ E a Z S)
    (∑ x ∈ R, ‖g x - partialWave (V K m) (tone ψ) Y g x‖) ≤
      (Fintype.card K:ℝ)^m*((2*Fintype.card ι+2:ℝ)/(Fintype.card K:ℝ)^j +
        A*∑ t ∈ I, Real.sqrt (C*D t)*ρ t) := by
  intro Z g
  let L := coarseSet K m w r s b u (Fintype.card ι)
  have hpos : 0 < (Fintype.card ι+1)*Fintype.card K^b :=
    Nat.mul_pos (by omega) (pow_pos Fintype.card_pos _)
  have hU : 0 < (Fintype.piFinset U).card := by
    rw [Fintype.card_piFinset]
    exact Finset.prod_pos fun i _ => hpos.trans_le (hmin i)
  have hsp : 0 < S.card := by
    by_contra! h'
    rw [Nat.eq_zero_of_le_zero h',mul_zero] at hcount
    exact (not_lt_of_ge hcount) (pow_pos Fintype.card_pos _)
  rw [mul_add,←mul_assoc _ A]
  refine restrict_tail (V K m) (tone ψ) g hY hR ?_ ?_
  · have h := uncut_tail hψ U T S hu hmin hN hm hℓ hl hT hs hr hS hd hn hw hlm hc C₀ hp
      hcount a hb hj hj' hk hkw hkq hkm
    dsimp only at h
    rw [V_card,Nat.cast_pow] at h
    have hq : (0:ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
    rw [←mul_div_assoc,mul_comm ((Fintype.card K:ℝ)^m)]
    exact (le_div_iff₀ (by positivity)).mpr h
  have hmode : L ⊆ modeSet K m := sdiff_subset
  rw [←Nat.cast_pow,←V_card]
  refine sieve_bands (V K m) (tone ψ) g (tier w (2*r+s)) I hI D ρ hC hA hD hρ
    (by rwa [V_card,Nat.cast_pow]) ?_ ?_
  · intro t ht z
    rw [V_card,Nat.cast_pow]
    exact hsieve t ht _ (((filter_subset _ _).trans sdiff_subset).trans hmode)
      (fun _ h => (mem_filter.mp h).2.le) z
  intro t ht
  refine low_energy (k := k) hψ (Fintype.piFinset U) T S _ hU (hpos.trans_le hN) hsp
    (fun _ h => memM.mpr ⟨(hT _ h).1,(hT _ h).2.2⟩) hS hw hc C₀ a hp ?_ (sq_nonneg _) ?_
  · intro v hv
    obtain ⟨he,hlo⟩ := coarse_low (L := (L \ Y).filter fun f => tier w (2*r+s) f = t) U hu hℓ hr hk hkw hkq hkm
      ((filter_subset _ _).trans sdiff_subset) v hv
    exact ⟨by omega,by omega,hlo⟩
  intro f hf
  obtain ⟨hf,hft⟩ := mem_filter.mp hf
  exact (hdir f (hmode (mem_sdiff.mp hf).1) (hI f hf)).trans_eq (by rw [hft])
end
end CubicRows
end

section
/- Spatial -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical ComplexConjugate
variable {K : Type*} [Field K] [Fintype K] {m h : ℕ} {I : K[X]} {ψ : AddChar K ℂ}

def retained (I : K[X]) (m h : ℕ) :=
  (modeSet K m).filter fun f => ∀ z ∈ V K h, f (I*z) = 0

theorem plane_inside (hh : I.natDegree+h ≤ m) {z : K[X]} (hz : z ∈ V K h) :
    I*z ∈ V K m := by
  apply memV.mpr
  by_cases h₀ : z = 0
  · simp [h₀]
  have := (natDegree_lt_iff_degree_lt h₀).mpr (V_small hz)
  exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr
    (natDegree_mul_le.trans_lt (by omega : I.natDegree+z.natDegree < m)))

theorem plane_sum (hψ : ψ.IsPrimitive) (f : Test K) :
    ∑ z ∈ V K h, tone ψ f (I*z) =
      if ∀ z ∈ V K h, f (I*z) = 0 then ((V K h).card:ℂ) else 0 := by
  split
  · next h =>
    rw [sum_congr rfl (g := fun _ => (1:ℂ)) (fun z hz => by
      rw [tone,h z hz,AddChar.map_zero_eq_one]),sum_const,nsmul_eq_mul,mul_one]
  · next h =>
    push Not at h
    obtain ⟨z,hz,hn⟩ := h
    obtain ⟨b,hb⟩ := tone_sep hψ hn
    let F := fun z => tone ψ f (I*z)
    have he : (∑ x ∈ V K h, F x) * ψ (b*f (I*z)) = ∑ x ∈ V K h, F x := by
      rw [sum_mul]
      refine Eq.trans ?_ (translate_sum hz b F)
      refine sum_congr rfl fun x _ => ?_
      unfold F
      rw [mul_add,tone_add,mul_smul_comm]
      simp only [tone,map_smul,smul_eq_mul]
    exact (mul_eq_zero.mp (show (∑ x ∈ V K h, F x)*(ψ (b*f (I*z))-1) = 0 by
      rw [mul_sub,he,mul_one,sub_self])).resolve_right (sub_ne_zero.mpr hb)

theorem plane_average (hψ : ψ.IsPrimitive) (hh : I.natDegree+h ≤ m)
    (g : K[X] → ℂ) {x : K[X]} (hx : x ∈ V K m) :
    partialWave (V K m) (tone ψ) (retained I m h) g x * (Fintype.card K:ℂ)^h =
      ∑ z ∈ V K h, g (x+I*z) := by
  have hi (z) (hz : z ∈ V K h) : x+I*z ∈ V K m :=
    memV.mpr ((degree_add_le _ _).trans_lt (max_lt (V_small hx) (V_small (plane_inside hh hz))))
  rw [←sum_congr rfl (fun z hz => mode_inverse hψ g (hi z hz))]
  unfold partialWave retained synth
  rw [sum_comm,sum_filter,sum_mul]
  refine sum_congr rfl fun f _ => ?_
  simp_rw [tone_add,←mul_assoc,←mul_sum,plane_sum hψ,V_card,Nat.cast_pow]
  split <;> simp_all
end
end CubicRows
end

section
/- PlaneRanks -/
namespace CubicRows
noncomputable section
open Finset Polynomial Module
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] {m h w l j : ℕ} {I : K[X]} {f : Test K}

theorem retained_rank (hi : I ≠ 0) (hm : I.natDegree+h+j = m)
    (hl : I.natDegree+j ≤ l) (hw : l+3*w ≤ m+2) (hf : f ∈ retained I m h) :
    tier w l f ≤ I.natDegree+j := by
  let n := l-(I.natDegree+j)
  have h₀ : I.natDegree+n ≤ l := by unfold n;omega
  have hin (z) (hz : z ∈ V K n) : scan w f (1*(I*z)) = 0 := by
    rw [one_mul]
    ext k
    change f (I*z*X^(3*k.val)) = 0
    rw [mul_assoc]
    apply (mem_filter.mp hf).2
    rw [mul_comm]
    exact plane_inside (by rw [natDegree_X_pow];unfold n;omega) hz
  let S := @Finset.filter _ (fun z : K[X] => scan w f (1*z) = 0) (fun _ => Classical.propDecidable _) (V K l)
  have hs : (V K n).card ≤ S.card := by
    refine card_le_card_of_injOn (fun z => I*z) ?_ (fun _ _ _ _ h => mul_left_cancel₀ hi h)
    intro z hz
    exact (@Finset.mem_filter _ (fun t => scan w f (1*t) = 0) (fun _ => Classical.propDecidable _) (V K l) (I*z)).mpr ⟨plane_inside h₀ hz,hin z hz⟩
  have hh := hs.trans (kernel_bound (scan w f) 1 l)
  rw [V_card] at hh
  have hn := (Nat.pow_le_pow_iff_right (Fintype.one_lt_card (α := K))).mp hh
  let : Fintype (degreeLT K l) := Fintype.ofEquiv _ (degreeLTEquiv K l).symm.toEquiv
  have hd := (onBox (scan w f) 1 l).finrank_range_le
  rw [(degreeLTEquiv K l).finrank_eq,Module.finrank_pi,Fintype.card_fin] at hd
  change probe (scan w f) 1 l ≤ l at hd
  unfold n at hn
  unfold tier
  omega

theorem kept_subset {r s b u t : ℕ} (hi : I ≠ 0) (hm : I.natDegree+h+j = m)
    (hl : I.natDegree+j ≤ 2*r+s) (hw : s+2*r+3*w ≤ m+2)
    (hcut : I.natDegree+j < 2^t*(2*(4*b+u+2))) :
    retained I m h ⊆ coarseSet K m w r s b u t := by
  intro f hf
  have hr := retained_rank hi hm hl (by omega : 2*r+s+3*w ≤ m+2) hf
  exact mem_sdiff.mpr ⟨(mem_filter.mp hf).1,fun hh => (not_lt_of_ge (mem_filter.mp hh).2)
    (hr.trans_lt hcut)⟩
end
end CubicRows
end

section
/- ShiftRelation -/
namespace CubicRows
noncomputable section
open Finset Polynomial Module
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] {m h w l j b : ℕ} {I : K[X]} {f : Test K}

theorem shifted_relation (hb : b+j+1 ≤ w) (hf : tier w l f ≤ j) :
    ∃ R : K[X], R ≠ 0 ∧ R.natDegree < 3*(j+1) ∧
      ∀ z ∈ V K l, f (R*(X^(3*b)*z)) = 0 := by
  let : Fintype (degreeLT K l) := Fintype.ofEquiv _ (degreeLTEquiv K l).symm.toEquiv
  let U := (onBox (scan w f) 1 l).range
  let T : (Fin w → K) →ₗ[K] (Fin (j+1) → K) :=
    LinearMap.pi fun i => LinearMap.proj (⟨b+i.val,by omega⟩ : Fin w)
  have hh : finrank K (T.comp U.subtype).range < j+1 :=
    (T.comp U.subtype).finrank_range_le.trans_lt (Nat.lt_succ_of_le hf)
  obtain ⟨a,ha,hs⟩ := short_relation (T.comp U.subtype).range (le_refl (j+1)) hh
  let R := ∑ i : Fin (j+1), C (a i)*X^(3*i.val)
  refine ⟨R,(relation_poly ha).1,(relation_poly ha).2,?_⟩
  intro z hz
  have hv : scan w f z ∈ U := by
    refine ⟨⟨z,mem_degreeLT.mpr (V_small hz)⟩,?_⟩
    change scan w f (1*z) = _
    rw [one_mul]
  have ht : T (scan w f z) ∈ (T.comp U.subtype).range := ⟨⟨_,hv⟩,rfl⟩
  refine Eq.trans ?_ (hs _ ht)
  unfold R
  rw [sum_mul,map_sum]
  refine sum_congr rfl fun i _ => ?_
  change f (C (a i)*X^(3*i.val)*(X^(3*b)*z)) = a i*f (z*X^(3*(b+i.val)))
  rw [show C (a i)*X^(3*i.val)*(X^(3*b)*z) = C (a i)*(z*X^(3*(b+i.val))) by
    rw [Nat.mul_add,pow_add];ring,Polynomial.C_mul',map_smul,smul_eq_mul]
end
end CubicRows
end

section
/- UniversalWindow -/
namespace CubicRows
noncomputable section
open Finset Polynomial Module
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] {m h w l j b : ℕ} {I : K[X]} {f : Test K}

theorem low_retained (hi : I ≠ 0)
    (hU : ∀ R : K[X], R ≠ 0 → R.natDegree < 3*(j+1) → R ∣ I)
    (hw : j < w) (hl : I.natDegree+3 ≤ l)
    (hh : h+I.natDegree+3*(j+1) ≤ l+3*w)
    (hf : f ∈ modeSet K m) (hr : tier w l f ≤ j) :
    f ∈ retained I m h := by
  have hmono (t : ℕ) (ht : t < h) : f (I*X^t) = 0 := by
    let b := min (t/3) (w-(j+1))
    let a := t-3*b
    have ht' : t = 3*b+a := by unfold a b;omega
    have ha : I.natDegree+a < l := by unfold a b;omega
    obtain ⟨R,hn,hd,hR⟩ := shifted_relation (by unfold b;omega : b+j+1 ≤ w) hr
    obtain ⟨W,hW⟩ := hU R hn hd
    have hdeg := natDegree_le_of_dvd (show W ∣ I by rw [hW];exact dvd_mul_left _ _) hi
    have hv : W*X^a ∈ V K l := by
      apply memV.mpr
      exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr
        (natDegree_mul_le.trans_lt (by rw [natDegree_X_pow];omega : W.natDegree+(X^a : K[X]).natDegree < l)))
    rw [show I*X^t = R*(X^(3*b)*(W*X^a)) by rw [hW,ht',pow_add];ring]
    exact hR _ hv
  refine mem_filter.mpr ⟨hf,fun z hz => ?_⟩
  obtain ⟨v,_,rfl⟩ := mem_image.mp hz
  rw [mul_sum,map_sum]
  refine sum_eq_zero fun i _ => ?_
  rw [mul_left_comm I,Polynomial.C_mul',map_smul,hmono _ i.isLt,smul_zero]

theorem remaining_tiers {r s t u : ℕ} (hi : I ≠ 0)
    (hU : ∀ R : K[X], R ≠ 0 → R.natDegree < 3*(j+1) → R ∣ I)
    (hw : j < w) (hl : I.natDegree+3 ≤ 2*r+s)
    (hh : h+I.natDegree+3*(j+1) ≤ 2*r+s+3*w)
    (f : Test K) (hf : f ∈ coarseSet K m w r s b u t \ retained I m h) :
    tier w (2*r+s) f ∈ Ioc j w := by
  obtain ⟨hf,hn⟩ := mem_sdiff.mp hf
  refine mem_Ioc.mpr ⟨lt_of_not_ge (fun h => hn (low_retained hi hU hw hl hh
    (mem_sdiff.mp hf).1 h)),?_⟩
  have hh' := Submodule.finrank_le (onBox (scan w f) 1 (2*r+s)).range
  rw [Module.finrank_pi,Fintype.card_fin] at hh'
  exact hh'
end
end CubicRows
end

section
/- SpatialCoarse -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical
variable {K ι : Type*} [Field K] [Fintype K] [CharP K 3] [Fintype ι]
  {m w s r ℓ n b u e j k : ℕ} {d : ι → ℕ}
  {E : K[X]} {c : K} {ψ : AddChar K ℂ}



theorem spatial_coarse (hψ : ψ.IsPrimitive)
    (U : ι → Finset K[X]) (T S : Finset K[X])
    (hu : ∀ i, ∀ p ∈ U i, p.Monic ∧ Irreducible p ∧ p.natDegree = d i)
    (hmin : ∀ i, (Fintype.card ι+1)*Fintype.card K^b ≤ (U i).card)
    (hN : (Fintype.card ι+1)*Fintype.card K^b ≤ T.card)
    (hm : ∀ i, 6*d i ≤ 2*n+s) (hℓ : ∑ i, d i = ℓ) (hl : 0 < ℓ)
    (hT : ∀ p ∈ T, p.Monic ∧ Irreducible p ∧ p.natDegree = s)
    (hs : s ≤ 2*n) (hr : r = 3*ℓ+n) (hS : S ⊆ M K r)
    (hd : divCap K (2*n) (Fintype.card K^u)) (hn : 4*b+1 ≤ n)
    (hw : s+2*r+3*w ≤ m+2) (hlm : 3*ℓ < m)
    (hc : c ≠ 0) (C₀ : K[X])
    (hp : ∀ v ∈ Fintype.piFinset U, ∀ D ∈ T, ∀ P ∈ S, IsCoprime (E*D*P) (∏ i, v i))
    (hcount : Fintype.card K^r ≤ Fintype.card K^e*S.card) (a : ℕ)
    (hb : e+2*j ≤ b) (hj : j ≤ w) (hj' : ∀ i, j ≤ d i)
    (hk : 2*(2^Fintype.card ι*(2*(4*b+u+2))) ≤ k)
    (hkw : k ≤ w) (hkq : ∀ i, 3*k ≤ d i) (hkm : 3*k+3*ℓ ≤ m)
    (R : Finset K[X]) (hR : R ⊆ V K m)
    (H : K[X]) (J h : ℕ) (hi : H ≠ 0)
    (hU : ∀ R : K[X], R ≠ 0 → R.natDegree < 3*(J+1) → R ∣ H)
    (hJ : J < w) (hsm : H.natDegree+h+3*(J+1) = m)
    (hdeg : H.natDegree+3*(J+1) ≤ 2*r+s) (hsize : m ≤ 2*r+s+3*w)
    (hcut : H.natDegree+3*(J+1) < 2^Fintype.card ι*(2*(4*b+u+2)))
    (A C : ℝ) (D ρ : ℕ → ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hD : ∀ t ∈ Ioc J w, 0 ≤ D t) (hρ : ∀ t ∈ Ioc J w, 0 ≤ ρ t)
    (hcard : (R.card:ℝ) ≤ (Fintype.card K:ℝ)^m*C*A)
    (hsieve : ∀ t ∈ Ioc J w, ∀ W ⊆ modeSet K m, (∀ f ∈ W, tier w (2*r+s) f ≤ t) →
      ∀ z : Test K → ℂ, ∑ x ∈ R, ‖synth W (tone ψ) z x‖^2 ≤
        ((Fintype.card K:ℝ)^m*∑ f ∈ W, ‖z f‖^2)*(A*D t))
    (hdir : ∀ f ∈ modeSet K m, tier w (2*r+s) f ∈ Ioc J w →
      ((directionsAt w T S f).card:ℝ) ≤ (ρ (tier w (2*r+s) f))^2*(T ×ˢ S).card) :
    let Z := Fintype.piFinset U ×ˢ T
    let g := meanPool Z.card S.card (total c C₀ E a Z S)
    (∑ x ∈ R, ‖g x - (∑ z ∈ V K h, g (x+H*z))/(Fintype.card K:ℂ)^h‖) ≤
      (Fintype.card K:ℝ)^m*((2*Fintype.card ι+2:ℝ)/(Fintype.card K:ℝ)^j +
        A*∑ t ∈ Ioc J w, Real.sqrt (C*D t)*ρ t) := by
  intro Z g
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (coarse_bound hψ U T S hu hmin hN hm hℓ hl
    hT hs hr hS hd hn hw hlm hc C₀ hp hcount a hb hj hj' hk hkw hkq hkm R hR
    (retained H m h) (kept_subset hi hsm hdeg hw hcut) (Ioc J w)
    (fun f hf => remaining_tiers hi hU hJ (by omega) (by omega) f hf)
    A C D ρ hA hC hD hρ hcard hsieve hdir)
  intro x hx
  have hq : (Fintype.card K:ℂ)^h ≠ 0 := pow_ne_zero _ (by exact_mod_cast Fintype.card_pos.ne')
  have eq := (eq_div_iff hq).mpr (plane_average (I := H) hψ (by omega) g (hR hx))
  change ‖g x - _‖ = ‖g x - partialWave (V K m) (tone ψ) (retained H m h) g x‖
  rw [eq]
end
end CubicRows
end

section
/- SmallModulus -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] {j y : ℕ} {E : K[X]}

def smallMonics (K : Type*) [Field K] [Fintype K] (j : ℕ) :=
  (range (3*(j+1))).biUnion (M K)

def smallCube (K : Type*) [Field K] [Fintype K] (j : ℕ) :=
  (∏ p ∈ smallMonics K j, p)^3

theorem small_spec {P : K[X]} (hp : P ∈ smallMonics K j) :
    P.Monic ∧ P.natDegree < 3*(j+1) := by
  obtain ⟨d,hd,h⟩ := mem_biUnion.mp hp
  obtain ⟨hm,he⟩ := memM.mp h
  exact ⟨hm,he.trans_lt (mem_range.mp hd)⟩

theorem small_monic (K : Type*) [Field K] [Fintype K] (j : ℕ) :
    (smallCube K j).Monic :=
  (monic_prod_of_monic _ _ (fun _ hp => (small_spec hp).1)).pow _

theorem small_divides (R : K[X]) (hR : R ≠ 0) (hr : R.natDegree < 3*(j+1)) :
    R ∣ smallCube K j := by
  have hn : normalize R ∈ smallMonics K j :=
    mem_biUnion.mpr ⟨_,mem_range.mpr (by rwa [natDegree_normalize] :
      (normalize R).natDegree < 3*(j+1)),M_mem (monic_normalize hR)⟩
  exact (normalize_dvd_iff.mp (dvd_prod_of_mem id hn)).trans
    (dvd_pow_self _ (by decide : 3 ≠ 0))

theorem small_coprime (hy : 3*(j+1) ≤ y+1)
    (he : ∀ P ∈ (range (y+1)).biUnion (M K), Irreducible P → ¬ P ∣ E) :
    IsCoprime E (smallCube K j) := by
  apply IsCoprime.pow_right
  apply IsCoprime.prod_right
  intro R hR
  obtain ⟨hm,hd⟩ := small_spec hR
  apply IsCoprime.symm
  apply IsRelPrime.isCoprime
  apply (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors hm.ne_zero).mpr
  intro p hp h' h
  have hl := (natDegree_le_of_dvd hp hm.ne_zero).trans_lt (hd.trans_le hy)
  have hd' : (normalize p).natDegree < y+1 := by rwa [natDegree_normalize]
  exact he _ (mem_biUnion.mpr ⟨_,mem_range.mpr hd',M_mem (monic_normalize h.ne_zero)⟩)
    (irreducible_normalize_iff.mpr h.irreducible) (normalize_dvd_iff.mpr h')
end
end CubicRows
end

section
/- Products -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical
variable {K ι τ : Type*} [Field K] [Fintype K] [Fintype ι] [Fintype τ]
  {E I : K[X]} {d : ι → ℕ} {e : τ → ℕ}

def products (E I : K[X]) (d : ι → ℕ) :=
  (draws E I d).image fun v => ∏ i, v i

theorem draws_inj (hd : Function.Injective d) :
    Set.InjOn (fun v : ι → K[X] => ∏ i, v i) ↑(draws E I d) := by
  intro v hv w hw he
  funext i
  obtain ⟨hm,hi,hv',_⟩ := info hv i
  change (∏ j, v j) = ∏ j, w j at he
  have hh : v i ∣ ∏ j, w j := he ▸ dvd_prod_of_mem v (mem_univ i)
  obtain ⟨j,_,hj⟩ := (hi.prime.dvd_finsetProd_iff w).mp hh
  obtain ⟨hm',hi',hw',_⟩ := info hw j
  have eq := eq_of_monic_of_associated hm hm' (hi.associated_of_dvd hi' hj)
  have : i = j := hd (hv'.symm.trans ((congrArg natDegree eq).trans hw'))
  exact eq.trans (congrArg w this.symm)

theorem products_size (E I : K[X]) (hd : Function.Injective d) :
    (products E I d).card = (draws E I d).card :=
  card_image_of_injOn (draws_inj hd)

theorem products_monic (E I : K[X]) (d : ι → ℕ) :
    products E I d ⊆ M K (∑ i, d i) := by
  intro P hP
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hP
  refine memM.mpr ⟨monic_prod_of_monic _ _ (fun i _ => (info hv i).1),?_⟩
  rw [natDegree_prod _ _ (fun i _ => (info hv i).1.ne_zero)]
  exact sum_congr rfl fun i _ => (info hv i).2.2.1

theorem products_coprime (hd : ∀ i t, d i ≠ e t)
    {D : K[X]} (hD : D.Monic) (hD' : Irreducible D) (he : ∀ t, e t < D.natDegree)
    {v : τ → K[X]} (hv : v ∈ draws E I e) {P : K[X]} (hp : P ∈ products E I d) :
    IsCoprime (E*D*P) (∏ t, v t) := by
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hp
  have h := (draw_spec hD hD' he hv).2.2
  exact (h.of_mul_left_left.of_mul_left_left.mul_left h.of_mul_left_right).mul_left
    (draws_separated hw hv hd)
end
end CubicRows
end

section
/- MeanMass -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical
variable {K ι τ : Type*} [Field K] [Fintype K] [Fintype ι] [Fintype τ]
  {E I : K[X]} {d : ι → ℕ} {e : τ → ℕ}

theorem class_mass (hd : Function.Injective d)
    (c : K) (C₀ E I x : K[X]) (T : Finset K[X]) (h a : ℕ) (e : τ → ℕ) :
    (∑ z ∈ V K h, (total c C₀ E a (draws E I e ×ˢ T) (products E I d) (x+I*z):ℝ)) /
      (Fintype.card K:ℝ)^h =
    ∑ D ∈ T, pickedMass c C₀ E D x I h a d e := by
  simp only [total,pool,sum_product,products,sum_image (draws_inj hd),Nat.cast_sum,
    pickedMass,picked,←sum_div]
  congr 1
  rw [sum_comm]
  simp_rw [sum_comm (s := V K h) (t := T),sum_comm (s := V K h) (t := draws E I d),
    sum_comm (s := draws E I e) (t := T),sum_comm (s := draws E I e) (t := draws E I d)]
  rfl

def rowMean (c : K) (C₀ E I : K[X]) (T : Finset K[X]) (a : ℕ)
    (d : ι → ℕ) (e : τ → ℕ) :=
  let Z := draws E I e ×ˢ T
  let S := products E I d
  meanPool Z.card S.card (total c C₀ E a Z S)

theorem rowMean_eq (hd : Function.Injective d)
    (c : K) (C₀ E I x : K[X]) (T : Finset K[X]) (h a : ℕ) (e : τ → ℕ) :
    (∑ z ∈ V K h, rowMean c C₀ E I T a d e (x+I*z))/(Fintype.card K:ℂ)^h =
      ((↑((∑ D ∈ T, pickedMass c C₀ E D x I h a d e) /
        ((draws E I e).card*T.card*(draws E I d).card:ℝ))):ℂ) := by
  rw [←class_mass hd]
  simp only [rowMean,meanPool,products_size E I hd,card_product,←sum_div,Complex.ofReal_div,
    Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_pow,Complex.ofReal_sum,Nat.cast_mul]
  rw [div_right_comm]
end
end CubicRows
end

section
/- Majority -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical

theorem majority {α β : Type*} (R : Finset α) (T : Finset β) (bad : β → α → Prop)
    {k n : ℕ} (ht : 0 < T.card)
    (h : ∀ b ∈ T, (R.filter (bad b)).card * k ≤ n) :
    ∃ A ⊆ R, A.card*k ≤ 2*n ∧ ∀ x ∈ R, x ∉ A →
      ∃ S ⊆ T, T.card ≤ 2*S.card ∧ ∀ b ∈ S, ¬bad b x := by
  let B (x : α) := T.filter fun b => bad b x
  let A := R.filter fun x => T.card < 2*(B x).card
  have ha : A ⊆ R := filter_subset _ _
  refine ⟨A,ha,?_,?_⟩
  · have he : (∑ x ∈ R, (B x).card) = ∑ b ∈ T, (R.filter (bad b)).card := by
      simp only [B,card_filter]
      exact sum_comm
    apply (Nat.mul_le_mul_left_iff ht).mp
    calc
      _ = (∑ _x ∈ A, T.card)*k := by rw [sum_const,smul_eq_mul];ring
      _ ≤ (∑ x ∈ A, 2*(B x).card)*k := Nat.mul_le_mul_right _
        (sum_le_sum fun x hx => (mem_filter.mp hx).2.le)
      _ ≤ (∑ x ∈ R, 2*(B x).card)*k := Nat.mul_le_mul_right _
        (sum_le_sum_of_subset_of_nonneg ha fun _ _ _ => Nat.zero_le _)
      _ = 2*∑ b ∈ T, (R.filter (bad b)).card*k := by rw [←mul_sum,he,mul_assoc,sum_mul]
      _ ≤ 2*∑ _b ∈ T, n := Nat.mul_le_mul_left _ (sum_le_sum h)
      _ = _ := by rw [sum_const,smul_eq_mul];ring
  intro x hx hn
  have h' : 2*(B x).card ≤ T.card := le_of_not_gt fun hgt => hn (mem_filter.mpr ⟨hx,hgt⟩)
  refine ⟨T \ B x,sdiff_subset,?_,?_⟩
  · rw [card_sdiff_of_subset (show B x ⊆ T from filter_subset _ _)]
    omega
  intro b hb hh
  exact (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨(mem_sdiff.mp hb).1,hh⟩)
end
end CubicRows
end

section
/- MeanFloor -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical
variable {K ι τ : Type*} [Field K] [Fintype K] [Fintype ι] [Fintype τ]
  {E I : K[X]} {d : ι → ℕ} {e : τ → ℕ}

def localAvg (I : K[X]) (h : ℕ) (g : K[X] → ℂ) (x : K[X]) :=
  (∑ z ∈ V K h, g (x+I*z))/(Fintype.card K:ℂ)^h

theorem half_avg {α : Type*} (T S : Finset α) (hs : S ⊆ T) (ht : 0 < T.card)
    (hhalf : T.card ≤ 2*S.card) (g : α → ℝ) (hg : ∀ x ∈ T, 0 ≤ g x)
    {M N : ℕ} (hm : 0 < M) (hn : 0 < N) {μ : ℝ} (hu : 0 ≤ μ)
    (h : ∀ x ∈ S, μ * M * N ≤ 4*g x) :
    μ/8 ≤ (∑ x ∈ T, g x)/((N:ℝ)*T.card*M) := by
  have hh : (T.card:ℝ) ≤ 2*S.card := by exact_mod_cast hhalf
  apply (div_le_div_iff₀ (by norm_num) (by positivity)).mpr
  calc
    _ = μ*M*N*T.card := by ring
    _ ≤ μ*M*N*(2*S.card) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = 2*∑ _x ∈ S, μ*M*N := by rw [sum_const,nsmul_eq_mul];ring
    _ ≤ 2*∑ x ∈ S, 4*g x := mul_le_mul_of_nonneg_left (sum_le_sum h) (by norm_num)
    _ ≤ 2*∑ x ∈ T, 4*g x := by
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hs
        (fun x hx _ => mul_nonneg (by norm_num) (hg x hx))) (by norm_num)
    _ = _ := by rw [←mul_sum];ring

theorem mean_floor (hd : Function.Injective d)
    (c : K) (C₀ E I x : K[X]) (T S : Finset K[X]) (h a : ℕ)
    (hs : S ⊆ T) (ht : 0 < T.card) (hhalf : T.card ≤ 2*S.card)
    (hm : 0 < (draws E I d).card) (hn : 0 < (draws E I e).card)
    {μ : ℝ} (hu : 0 ≤ μ)
    (hh : ∀ D ∈ S, μ*(draws E I d).card*(draws E I e).card ≤
      4*pickedMass c C₀ E D x I h a d e) :
    μ/8 ≤ (localAvg I h (rowMean c C₀ E I T a d e) x).re := by
  rw [localAvg,rowMean_eq hd,Complex.ofReal_re]
  refine half_avg T S hs ht hhalf _ ?_ hm hn hu hh
  intro D _
  unfold pickedMass picked
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity
end
end CubicRows
end

section
/- Averaged -/
namespace CubicRows
noncomputable section
open Polynomial AdjoinRoot Finset
open scoped Classical

variable {K S ι τ : Type*} [Field K] [Fintype K] [CharP K 3] [CommGroup S] [Fintype S]
  {j k m h d s a r ℓ : ℕ} {E I D F : K[X]} {c : K}
  [Fintype (AdjoinRoot E)ˣ] [Fintype (AdjoinRoot I)ˣ]
  (u : Upper K S j)
  [Fintype ι] [Fintype τ] {dP : ι → ℕ} {dQ : τ → ℕ}

/-- A single exceptional set works for every admissible affine short class.
The threshold here uses the full selected predicate, including coprimality with P. -/
theorem averaged_density (hi : I ≠ 0) (hI : derivative I = 0) (hei : IsCoprime E I)
    (T : Finset K[X]) (ht : 0 < T.card)
    (hT : ∀ D ∈ T, D.Monic ∧ Irreducible D)
    (hnP : 0 < (draws E I dP).card) (hnQ : 0 < (draws E I dQ).card)
    (hdP : ∀ D ∈ T, ∀ i, dP i < D.natDegree) (hdQ : ∀ D ∈ T, ∀ t, dQ t < D.natDegree)
    (hrP : ∑ i, dP i = r) (hrQ : ∑ t, dQ t = ℓ)
    (hcP : ∏ i, price E I j (dP i) ≤ Fintype.card K ^ a)
    (hcQ : ∏ t, price E I j (dQ t) ≤ Fintype.card K ^ a)
    (hpi : ∀ i, PrimeInput u E I (dP i)) (hqi : ∀ t, PrimeInput u E I (dQ t))
    (hdist : Function.Injective dP) (hsep : ∀ i t, dP i ≠ dQ t)
    (hl : 0 < ℓ) (hlr : ℓ < r) (he : E.Monic) (hes : Squarefree E)
    (hc : c ≠ 0) (hf : IsCoprime F E)
    (hm : ∀ D ∈ T, 2*r+D.natDegree < m) (hm' : 3*ℓ < m)
    (hk : k+3*ℓ = m+r) (hh : h = E.natDegree+I.natDegree+k+j)
    (ha : 1 ≤ a) (hg : E.natDegree+100*a ≤ d+(r+ℓ))
    (hgap : ∀ D ∈ T, 3*ℓ+D.natDegree ≤ m)
    (hmin : ∀ i, s ≤ dP i) (hbudget : 4*Fintype.card ι*Fintype.card K^a ≤ Fintype.card K^s)
    {μ : ℝ} (hμ : 0 ≤ μ) (hcost : 1 ≤ (Fintype.card K:ℝ)^a * μ)
    (hbox : ∀ D ∈ T, ∀ w, μ * (Fintype.card K:ℝ)^(E.natDegree+k) ≤ boxMass u (E*D) I h w (smoothUnit E D a))
    (hord : d ≤ E.natDegree) (R : Finset K[X])
    (hr : ∀ J ∈ R, J.Monic ∧ J.natDegree = d ∧ IsCoprime J E)
    (hclass : I.natDegree ≤ a) (hsize : Fintype.card S ≤ Fintype.card K ^ (a-I.natDegree)) :
    ∃ A ⊆ R, A.card * Fintype.card K ^ (88*a) ≤ 2 * Fintype.card K ^ d ∧
    ∀ J ∈ R, J ∉ A → ∀ C₀ A₀ x : K[X], J*C₀ = C c*E*A₀+F →
      (C₀+C c*E*x).Monic → (C₀+C c*E*x).natDegree = E.natDegree+I.natDegree+m+j →
      μ/8 ≤ (localAvg I m (rowMean c C₀ E I T a dP dQ) x).re := by
  let bad (D J : K[X]) := ∃ C₀ A₀ X₀ : K[X], J*C₀ = C c*E*A₀+F ∧
      (C₀+C c*E*X₀).Monic ∧ (C₀+C c*E*X₀).natDegree = E.natDegree+I.natDegree+m+j ∧
      4*pickedMass c C₀ E D X₀ I m a dP dQ < μ*(draws E I dP).card*(draws E I dQ).card
  have hbad (D) (hD : D ∈ T) :
      (R.filter (bad D)).card * Fintype.card K ^ (88*a) ≤ Fintype.card K ^ d :=
    selected_density u hi hI hei (hT D hD).1 (hT D hD).2 (hdP D hD) (hdQ D hD)
      hrP hrQ hcP hcQ hpi hqi hdist hsep hl hlr he hes hc hf (hm D hD) hm' hk hh ha hg
      (hgap D hD) hmin hbudget hμ hcost (hbox D hD) hord R hr hclass hsize
  obtain ⟨A,ha,hh',hgood⟩ := majority R T bad ht hbad
  refine ⟨A,ha,hh',?_⟩
  intro J hJ hn C₀ A₀ x hj hx hx'
  obtain ⟨U,hu,hhalf,hd⟩ := hgood J hJ hn
  refine mean_floor hdist c C₀ E I x T U m a hu ht hhalf hnP hnQ hμ ?_
  exact fun D hD => le_of_not_gt fun hlt => hd D hD ⟨C₀,A₀,x,hj,hx,hx',hlt⟩
end
end CubicRows
end

section
/- PlaneSize -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] {m h : ℕ} {I : K[X]} {ψ : AddChar K ℂ}

theorem retained_size (hψ : ψ.IsPrimitive) (hi : I ≠ 0) (hh : I.natDegree+h ≤ m) :
    (retained I m h).card = Fintype.card K^(m-h) := by
  have he : ((retained I m h).card:ℂ)*(V K h).card = (V K m).card := by
    calc
      _ = ∑ _f ∈ retained I m h, ((V K h).card:ℂ) := by rw [sum_const,nsmul_eq_mul]
      _ = ∑ f ∈ modeSet K m, ∑ z ∈ V K h, tone ψ f (I*z) := by
        simp only [retained,sum_filter,plane_sum hψ]
      _ = _ := by
        rw [sum_comm,sum_eq_single (0:K[X])]
        · simp [tone,mode_size]
        · exact fun z hz hn => mode_point hψ (plane_inside hh hz) (mul_ne_zero hi hn)
        · exact fun hn => (hn (memV.mpr (by simp))).elim
  have ht : (retained I m h).card*(V K h).card = (V K m).card := by exact_mod_cast he
  rw [V_card,V_card] at ht
  apply Nat.eq_of_mul_eq_mul_right (pow_pos (Fintype.card_pos (α := K)) h)
  rw [ht,←pow_add,Nat.sub_add_cancel (by omega : h ≤ m)]

def correction (I : K[X]) (h : ℕ) (g : K[X] → ℂ) (x : K[X]) :=
  (localAvg I h g x)⁻¹

theorem correction_shift (g : K[X] → ℂ) (x : K[X]) {z : K[X]} (hz : z ∈ V K h) :
    correction I h g (x+I*z) = correction I h g x := by
  have he := translate_sum hz (1:K) (fun u => g (x+I*u))
  simp only [one_smul,mul_add,add_comm _ (I*z),←add_assoc] at he
  unfold correction localAvg
  rw [add_comm x (I*z),he]

theorem correction_expansion (hψ : ψ.IsPrimitive) (hh : I.natDegree+h ≤ m)
    (g : K[X] → ℂ) {x : K[X]} (hx : x ∈ V K m) :
    partialWave (V K m) (tone ψ) (retained I m h) (correction I h g) x = correction I h g x := by
  have he := plane_average hψ hh (correction I h g) hx
  rw [sum_congr rfl (fun _ hz => correction_shift g x hz),sum_const,nsmul_eq_mul,
    V_card,Nat.cast_pow,mul_comm _ (correction I h g x)] at he
  exact mul_right_cancel₀ (pow_ne_zero _ (by exact_mod_cast Fintype.card_pos.ne')) he
end
end CubicRows
end

section
/- InverseBound -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] {m h : ℕ} {I : K[X]} {ψ : AddChar K ℂ}
variable {μ : ℝ} {g : K[X] → ℂ}

theorem correct_bound (hu : 0 < μ) {x : K[X]} (hx : μ/8 ≤ (localAvg I h g x).re) :
    ‖correction I h g x‖ ≤ 8/μ ∧ correction I h g x * localAvg I h g x = 1 := by
  have hb := hx.trans (Complex.re_le_norm _)
  have hp : 0 < ‖localAvg I h g x‖ := lt_of_lt_of_le (by positivity) hb
  unfold correction
  refine ⟨?_,inv_mul_cancel₀ (norm_pos_iff.mp hp)⟩
  rw [norm_inv,←one_div,div_le_div_iff₀ hp hu]
  linarith

theorem correct_l1 (hψ : ψ.IsPrimitive) (hi : I ≠ 0) (hh : I.natDegree+h ≤ m)
    (hu : 0 < μ) (hl : ∀ x ∈ V K m, μ/8 ≤ (localAvg I h g x).re) :
    ∑ f ∈ retained I m h, ‖ft (V K m) (tone ψ) (correction I h g) f‖ ≤
      (Fintype.card K:ℝ)^(m-h)*(8/μ) := by
  have hp : 0 < ((V K m).card:ℝ) := by
    rw [V_card];exact_mod_cast pow_pos Fintype.card_pos _
  have hb (f : Test K) : ‖ft (V K m) (tone ψ) (correction I h g) f‖ ≤ 8/μ := by
    rw [ft,norm_div,Complex.norm_natCast,div_le_iff₀ hp,mul_comm (8/μ)]
    refine (norm_sum_le _ _).trans ?_
    apply (sum_le_sum (g := fun _ => 8/μ) ?_).trans_eq
    · rw [sum_const,nsmul_eq_mul]
    intro x hx
    rw [norm_mul,Complex.norm_conj,tone,AddChar.norm_apply,mul_one]
    exact (correct_bound hu (hl x hx)).1
  exact (sum_le_sum fun f (_ : f ∈ retained I m h) => hb f).trans_eq
    (by rw [sum_const,nsmul_eq_mul,retained_size hψ hi hh,Nat.cast_pow])
end
end CubicRows
end

section
/- Deweight -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] {m h : ℕ} {I : K[X]} {ψ : AddChar K ℂ}
variable {μ : ℝ} {g : K[X] → ℂ}

theorem deweight (R : Finset K[X]) (F : K[X] → ℂ) (hf : ∀ x ∈ R, ‖F x‖ ≤ 1)
    (hu : 0 < μ) (hl : ∀ x ∈ R, μ/8 ≤ (localAvg I h g x).re)
    {δ : ℝ} (hd : (∑ x ∈ R, ‖g x - localAvg I h g x‖) ≤ δ) :
    ‖∑ x ∈ R, F x‖ ≤ ‖∑ x ∈ R, correction I h g x * (g x * F x)‖ + 8/μ*δ := by
  let a := correction I h g
  let A := ∑ x ∈ R, a x * (g x * F x)
  refine le_trans (b := ‖A‖ + ‖A - ∑ x ∈ R, F x‖) ?_ (add_le_add le_rfl ?_)
  · conv_lhs => rw [←sub_sub_cancel A (∑ x ∈ R, F x)]
    exact norm_sub_le _ _
  unfold A
  rw [←sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hd (by positivity)))
  rw [mul_sum]
  refine sum_le_sum fun x hx => ?_
  obtain ⟨hb,he⟩ := correct_bound hu (hl x hx)
  change a x * localAvg I h g x = 1 at he
  rw [show a x * (g x * F x) - F x = a x * (g x - localAvg I h g x) * F x by
    rw [mul_sub,sub_mul,he,one_mul,mul_assoc],norm_mul,norm_mul]
  exact (mul_le_of_le_one_right (by positivity) (hf x hx)).trans
    (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

theorem reduce_modes (hψ : ψ.IsPrimitive) (hi : I ≠ 0) (hh : I.natDegree+h ≤ m)
    (hu : 0 < μ) (hl : ∀ x ∈ V K m, μ/8 ≤ (localAvg I h g x).re)
    (W : K[X] → ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (hw : ∀ f ∈ retained I m h, ‖∑ x ∈ V K m, tone ψ f x * W x‖ ≤ ε) :
    ‖∑ x ∈ V K m, correction I h g x * W x‖ ≤
      (Fintype.card K:ℝ)^(m-h)*(8/μ)*ε := by
  let z := ft (V K m) (tone ψ) (correction I h g)
  have he : (∑ x ∈ V K m, correction I h g x * W x) =
      ∑ f ∈ retained I m h, z f * ∑ x ∈ V K m, tone ψ f x * W x := by
    simp_rw [mul_sum,←mul_assoc]
    rw [sum_comm (s := retained I m h)]
    refine sum_congr rfl fun x hx => ?_
    rw [←sum_mul,←correction_expansion hψ hh g hx]
    rfl
  rw [he]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (correct_l1 hψ hi hh hu hl) hε))
  rw [sum_mul]
  refine sum_le_sum fun f hf => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hw f hf) (norm_nonneg _)
end
end CubicRows
end

section
/- BoundRow -/
namespace CubicRows
noncomputable section
open Finset Polynomial
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] {m h : ℕ} {I : K[X]} {ψ : AddChar K ℂ}
variable {μ : ℝ} {g : K[X] → ℂ}

theorem replace_weight {α : Type*} [DecidableEq α] (X : Finset α) (R : Finset α) (hr : R ⊆ X)
    (a U W : α → ℂ) {B τ : ℝ} (hb : 0 ≤ B) (ha : ∀ x ∈ X, ‖a x‖ ≤ B)
    (ht : (∑ x ∈ X, ‖(if x ∈ R then U x else 0) - W x‖) ≤ τ) :
    ‖∑ x ∈ R, a x * U x‖ ≤ ‖∑ x ∈ X, a x * W x‖ + B*τ := by
  let A := ∑ x ∈ X, a x * W x
  have he : (∑ x ∈ R, a x * U x) = ∑ x ∈ X, a x * (if x ∈ R then U x else 0) := by
    simp only [mul_ite,mul_zero,←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hr]
  rw [he]
  refine (norm_le_norm_sub_add _ A).trans ?_
  rw [add_comm _ ‖A‖]
  refine add_le_add le_rfl ?_
  unfold A
  rw [←sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left ht hb))
  rw [mul_sum]
  refine sum_le_sum fun x hx => ?_
  rw [←mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_right (ha x hx) (norm_nonneg _)

theorem reduce_row (hψ : ψ.IsPrimitive) (hi : I ≠ 0) (hh : I.natDegree+h ≤ m)
    (hu : 0 < μ) (hl : ∀ x ∈ V K m, μ/8 ≤ (localAvg I h g x).re)
    (R : Finset K[X]) (hr : R ⊆ V K m) (F : K[X] → ℂ) (hf : ∀ x ∈ R, ‖F x‖ ≤ 1)
    (W : K[X] → ℂ) {δ τ ε : ℝ} (hε : 0 ≤ ε)
    (hd : (∑ x ∈ R, ‖g x - localAvg I h g x‖) ≤ δ)
    (ht : (∑ x ∈ V K m, ‖(if x ∈ R then g x * F x else 0) - W x‖) ≤ τ)
    (hw : ∀ f ∈ retained I m h, ‖∑ x ∈ V K m, tone ψ f x * W x‖ ≤ ε) :
    ‖∑ x ∈ R, F x‖ ≤ 8/μ*(δ+τ+(Fintype.card K:ℝ)^(m-h)*ε) := by
  have h₁ := deweight (I := I) (h := h) (g := g) R F hf hu (fun _ hx => hl _ (hr hx)) hd
  have h₂ := replace_weight (τ := τ) (B := 8/μ) (V K m) R hr (correction I h g) (fun x => g x * F x) W
    (by positivity : 0 ≤ 8/μ) (fun _ hx => (correct_bound hu (hl _ hx)).1) ht
  have h₃ := reduce_modes (g := g) hψ hi hh hu hl W hε hw
  calc
    _ ≤ ‖∑ x ∈ V K m, correction I h g x * W x‖ + 8/μ*τ + 8/μ*δ :=
      h₁.trans (add_le_add h₂ le_rfl)
    _ ≤ (Fintype.card K:ℝ)^(m-h)*(8/μ)*ε + 8/μ*τ + 8/μ*δ :=
      by linarith only [h₃]
    _ = _ := by ring
end
end CubicRows
end
