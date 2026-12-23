import Conjectures.Goldbach.Ogp15Cyclic.CycBase

namespace Cyc
open Matrix

namespace Annihilator
variable {I : Type} [Fintype I] [DecidableEq I]

def ScalarMod (n : ℕ) (v : I → ℤ) (a : Matrix I I ℤ) : Prop :=
  ∃ k : ℤ, ∃ y : I → ℤ, a *ᵥ v = k • v + n • y

def Separated (S : Set (Matrix I I ℤ)) : Prop :=
  ∀ x : I → ℚ, (∀ a ∈ Subring.closure S, ∀ b ∈ Subring.closure S,
    (a * b - b * a).map (Int.cast : ℤ → ℚ) *ᵥ x = 0) → x = 0

def Kills (S : Set (Matrix I I ℤ)) (m : ℕ) : Prop :=
  ∀ (n : ℕ) (v : I → ℤ), (∀ a ∈ S, ScalarMod n v a) → ∃ w : I → ℤ, m • v = n • w

variable {S : Set (Matrix I I ℤ)} {n : ℕ} {v : I → ℤ}

theorem extend (h : ∀ a ∈ S, ScalarMod n v a) (a : Matrix I I ℤ) (ha : a ∈ Subring.closure S) :
    ScalarMod n v a := by
  induction ha using Subring.closure_induction with
  | mem x hx => exact h x hx
  | zero => exact ⟨0, 0, by simp⟩
  | one => exact ⟨1, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨r, u, hu⟩ := hx
    obtain ⟨s, w, hw⟩ := hy
    refine ⟨r + s, u + w, ?_⟩
    rw [add_mulVec, hu, hw, add_smul, smul_add]
    abel
  | neg x _ hx =>
    obtain ⟨r, u, hu⟩ := hx
    exact ⟨-r, -u, by rw [neg_mulVec, hu, neg_smul, smul_neg, neg_add]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨r, u, hu⟩ := hx
    obtain ⟨s, w, hw⟩ := hy
    refine ⟨s * r, s • u + x *ᵥ w, ?_⟩
    rw [← mulVec_mulVec, hw, mulVec_add, mulVec_smul, mulVec_smul, hu, smul_add,
      smul_comm s n, mul_smul, smul_add, add_assoc]

theorem commutator (h : ∀ a ∈ S, ScalarMod n v a)
    {a b : Matrix I I ℤ} (ha : a ∈ Subring.closure S) (hb : b ∈ Subring.closure S) :
    ∃ w : I → ℤ, (a * b - b * a) *ᵥ v = n • w := by
  obtain ⟨r, u, hu⟩ := extend h a ha
  obtain ⟨s, w, hw⟩ := extend h b hb
  refine ⟨(s • u + a *ᵥ w) - (r • w + b *ᵥ u), ?_⟩
  rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hw, hu, mulVec_add, mulVec_add,
    mulVec_smul, mulVec_smul, mulVec_smul, mulVec_smul, hu, hw, smul_add, smul_add,
    smul_comm s r, smul_comm s n, smul_comm r n, smul_sub, smul_add, smul_add]
  abel

def rows (S : Set (Matrix I I ℤ)) : Set (I → ℚ) :=
  {w | ∃ a ∈ Subring.closure S, ∃ b ∈ Subring.closure S, ∃ i,
    w = (a * b - b * a).map (Int.cast : ℤ → ℚ) i}

theorem span_rows (h : Separated S) : Submodule.span ℚ (rows S) = ⊤ := by
  by_contra bad
  obtain ⟨f, hf, hker⟩ :=
    (Submodule.span ℚ (rows S)).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr bad)
  let x : I → ℚ := fun i ↦ f (Pi.single i 1)
  have eval (w : I → ℚ) : f w = w ⬝ᵥ x := by
    conv_lhs => rw [pi_eq_sum_univ' w]
    simp only [map_sum, map_smul, smul_eq_mul, dotProduct, x]
  have hx : x = 0 := by
    apply h
    intro a ha b hb
    funext i
    change (a * b - b * a).map (Int.cast : ℤ → ℚ) i ⬝ᵥ x = 0
    rw [← eval]
    exact hker (Submodule.subset_span ⟨a, ha, b, hb, i, rfl⟩)
  exact hf (LinearMap.ext fun w ↦ by rw [eval, hx, dotProduct_zero]; rfl)

-- A single denominator works for all moduli and all common scalar vectors.
def IntegralAfter (S : Set (Matrix I I ℤ)) (w : I → ℚ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ (n : ℕ) (v : I → ℤ), (∀ a ∈ S, ScalarMod n v a) →
    ∃ z : ℤ, (m : ℚ) * (w ⬝ᵥ (fun i ↦ (v i : ℚ))) = (n : ℚ) * z

theorem clear_rows (h : Separated S) (w : I → ℚ) : IntegralAfter S w := by
  have hw : w ∈ Submodule.span ℚ (rows S) := by rw [span_rows h]; trivial
  induction hw using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨a, ha, b, hb, i, rfl⟩ := hu
    refine ⟨1, by decide, fun n v hv ↦ ?_⟩
    obtain ⟨z, hz⟩ := commutator hv ha hb
    refine ⟨z i, ?_⟩
    rw [Nat.cast_one, one_mul]
    have q := (Int.castRingHom ℚ).map_mulVec (a * b - b * a) v i
    rw [hz] at q
    exact q.symm.trans (by simp)
  | zero => exact ⟨1, by decide, fun _ _ _ ↦ ⟨0, by simp⟩⟩
  | add u w _ _ hu hw =>
    obtain ⟨a, ha, fa⟩ := hu
    obtain ⟨b, hb, fb⟩ := hw
    refine ⟨a * b, Nat.mul_pos ha hb, fun n v hv ↦ ?_⟩
    obtain ⟨z, hz⟩ := fa n v hv
    obtain ⟨y, hy⟩ := fb n v hv
    refine ⟨b * z + a * y, ?_⟩
    rw [add_dotProduct]
    push_cast
    linear_combination (b : ℚ) * hz + (a : ℚ) * hy
  | smul c u _ hu =>
    obtain ⟨a, ha, fa⟩ := hu
    refine ⟨c.den * a, Nat.mul_pos c.den_pos ha, fun n v hv ↦ ?_⟩
    obtain ⟨z, hz⟩ := fa n v hv
    refine ⟨c.num * z, ?_⟩
    rw [smul_dotProduct, smul_eq_mul, Nat.cast_mul, Int.cast_mul, mul_mul_mul_comm,
      Rat.den_mul_eq_num, hz, mul_left_comm]

theorem fixed (h : Separated S) : ∃ m : ℕ, 0 < m ∧ Kills S m := by
  classical
  choose c hc step using fun i : I ↦ (show IntegralAfter S (Pi.single i 1) from
    clear_rows h (Pi.single i 1))
  refine ⟨∏ i, c i, Finset.prod_pos fun i _ ↦ hc i, fun n v hv ↦ ?_⟩
  have each (i : I) : ∃ z : ℤ, (∏ j, c j) • v i = n • z := by
    obtain ⟨z, hz⟩ := step i n v hv
    rw [single_dotProduct, one_mul] at hz
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem c (Finset.mem_univ i)
    refine ⟨k • z, ?_⟩
    have hzi : c i • v i = n • z := by
      apply Int.cast_injective (α := ℚ)
      simpa only [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast] using hz
    rw [hk, Nat.mul_comm, mul_smul, hzi, smul_comm k n]
  choose z hz using each
  exact ⟨z, funext hz⟩


-- A positive common multiple keeps every annihilation identity valid.
omit [DecidableEq I] in
theorem enlarge {k m : ℕ} (h : Kills S k) (hkm : k ∣ m) : Kills S m := by
  obtain ⟨c, rfl⟩ := hkm
  intro n v hv
  obtain ⟨w, hw⟩ := h n v hv
  exact ⟨c • w, by rw [Nat.mul_comm, mul_smul, hw, smul_comm c n]⟩

theorem combine {α : Type} {s : Set α} (hs : s.Finite) (P : α → ℕ → Prop)
    (hex : ∀ a, ∃ m : ℕ, 0 < m ∧ P a m)
    (hup : ∀ a k m, k ∣ m → P a k → P a m) :
    ∃ m : ℕ, 0 < m ∧ ∀ a ∈ s, P a m := by
  classical
  choose c hc hp using hex
  refine ⟨∏ a ∈ hs.toFinset, c a, Finset.prod_pos fun a _ ↦ hc a, fun a ha ↦ ?_⟩
  exact hup a _ _ (Finset.dvd_prod_of_mem c (hs.mem_toFinset.mpr ha)) (hp a)

def box (J : Type) (H : ℕ) : Set (Matrix J J ℤ) :=
  {a | ∀ i j, (a i j).natAbs ≤ H}

theorem finite_box (J : Type) [Fintype J] (H : ℕ) : (box J H).Finite := by
  let r := (Set.univ : Set J).pi fun _ ↦ Set.Icc (-(H : ℤ)) (H : ℤ)
  have hr : r.Finite := Set.Finite.pi fun _ ↦ Set.finite_Icc _ _
  have hf : ((Set.univ : Set J).pi fun _ ↦ r).Finite := Set.Finite.pi fun _ ↦ hr
  refine (hf.image (Matrix.of : (J → J → ℤ) → Matrix J J ℤ)).subset ?_
  intro a ha
  refine ⟨fun i j ↦ a i j, ?_, rfl⟩
  intro i _ j _
  have h := ha i j
  change -(H : ℤ) ≤ a i j ∧ a i j ≤ (H : ℤ)
  constructor <;> omega

theorem bounded (J : Type) [Fintype J] [DecidableEq J] (H : ℕ) :
    ∃ m : ℕ, 0 < m ∧ ∀ T ⊆ box J H, Separated T → Kills T m := by
  refine combine (finite_box J H).powerset (fun T k ↦ Separated T → Kills T k) ?_
    (fun _ _ _ hkm hk ht ↦ enlarge (hk ht) hkm)
  intro T
  by_cases ht : Separated T
  · obtain ⟨m, hm, good⟩ := fixed ht
    exact ⟨m, hm, fun _ ↦ good⟩
  · exact ⟨1, by decide, fun h ↦ (ht h).elim⟩

variable {J : Type} [Fintype J] [DecidableEq J]

-- Rectangular inverse matrices handle a lattice basis change and a relabelling at once.
theorem pull (U : Matrix J I ℤ) (V : Matrix I J ℤ) (hu : U * V = 1) (hv : V * U = 1)
    {H m : ℕ} (hb : ∀ a ∈ S, U * a * V ∈ box J H)
    (good : ∀ T ⊆ box J H, Separated T → Kills T m)
    (hs : Separated S) : Kills S m := by
  let φ : Matrix I I ℤ →+* Matrix J J ℤ :=
    { toFun := fun a ↦ U * a * V
      map_zero' := by simp
      map_one' := by simp [hu]
      map_add' := fun a b ↦ by simp only [Matrix.mul_add, Matrix.add_mul]
      map_mul' := fun a b ↦ by
        rw [Matrix.mul_assoc (U * a) V _, ← Matrix.mul_assoc V (U * b) V,
          ← Matrix.mul_assoc V U b, hv, Matrix.one_mul, ← Matrix.mul_assoc (U * a) b V,
          Matrix.mul_assoc U a b] }
  let T := φ '' S
  have hT : T ⊆ box J H := Set.image_subset_iff.mpr hb
  have incl : Subring.closure S ≤ (Subring.closure T).comap φ :=
    Subring.closure_le.mpr fun a ha ↦ Subring.subset_closure ⟨a, ha, rfl⟩
  have intertwine (a) : V * φ a = a * V := by
    change V * (U * a * V) = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hv, Matrix.one_mul]
  have sep : Separated T := by
    intro x hx
    let f := Int.castRingHom ℚ
    have ker : V.map f *ᵥ x = 0 := by
      apply hs
      intro a ha b hb'
      have h := hx (φ a) (incl ha) (φ b) (incl hb')
      rw [← map_mul, ← map_mul, ← map_sub] at h
      let c := a * b - b * a
      change (φ c).map f *ᵥ x = 0 at h
      change c.map f *ᵥ (V.map f *ᵥ x) = 0
      rw [mulVec_mulVec, ← Matrix.map_mul, ← intertwine, Matrix.map_mul, ← mulVec_mulVec,
        h, mulVec_zero]
    calc
      x = U.map f *ᵥ (V.map f *ᵥ x) := by
        rw [mulVec_mulVec, ← Matrix.map_mul, hu, Matrix.map_one _ (map_zero f) (map_one f),
          one_mulVec]
      _ = 0 := by rw [ker, mulVec_zero]
  intro n v hn
  have eig : ∀ a ∈ T, ScalarMod n (U *ᵥ v) a := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨k, y, hy⟩ := hn a ha
    refine ⟨k, U *ᵥ y, ?_⟩
    change (U * a * V) *ᵥ (U *ᵥ v) = _
    rw [mulVec_mulVec, Matrix.mul_assoc (U * a) V U, hv, Matrix.mul_one,
      ← mulVec_mulVec, hy, mulVec_add, mulVec_smul, mulVec_smul]
  obtain ⟨w, hw⟩ := good T hT sep n _ eig
  refine ⟨V *ᵥ w, ?_⟩
  rw [← mulVec_smul, ← hw, mulVec_smul, mulVec_mulVec, hv, one_mulVec]

end Annihilator

open Annihilator

theorem uniform_annihilator (d H : ℕ) : ∃ M : ℕ, 0 < M ∧
    ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I ≤ d →
      ∀ (S : Set (Matrix I I ℤ)) (u : (Matrix I I ℤ)ˣ),
      (∀ z ∈ S, ∀ i j, ((u.1 * z * (u⁻¹).1) i j).natAbs ≤ H) →
      (∀ x : I → ℚ, (∀ a ∈ Subring.closure S, ∀ b ∈ Subring.closure S,
        (a * b - b * a).map (Int.cast : ℤ → ℚ) *ᵥ x = 0) → x = 0) →
      ∀ (n : ℕ) (v : I → ℤ), (∀ a ∈ S, ∃ k : ℤ, ∃ y : I → ℤ, a *ᵥ v = k • v + n • y) →
        ∃ w : I → ℤ, M • v = n • w := by
  obtain ⟨M, hM, all⟩ := combine (Set.finite_Iic d)
    (fun r m ↦ ∀ T ⊆ box (Fin r) H, Separated T → Kills T m)
    (fun r ↦ bounded (Fin r) H)
    (fun _ _ _ hkm h T ht hs ↦ enlarge (h T ht hs) hkm)
  refine ⟨M, hM, ?_⟩
  intro I _ _ hI S u hb hs
  let e := (Fintype.equivFin I).symm
  let U := u.val.submatrix e id
  let V := (u⁻¹).val.submatrix id e
  have hu : U * V = 1 := by
    exact (submatrix_mul_equiv u.val (u⁻¹).val e (Equiv.refl I) e).trans
      (by rw [Units.mul_inv, submatrix_one_equiv])
  have hv : V * U = 1 := by
    exact (submatrix_mul_equiv (u⁻¹).val u.val id e id).trans
      (by rw [Units.inv_mul, submatrix_id_id])
  refine pull U V hu hv ?_ (all _ hI) hs
  intro z hz
  have hz' : U * z * V = (u.val * z * (u⁻¹).val).submatrix e e := by
    rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_id_id]
  rw [hz']
  exact fun i j ↦ hb z hz (e i) (e j)

end Cyc
