import Conjectures.Goldbach.DswStepPerturbedSawinSum.Saturation
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Faces
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Charges
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Tensor
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Dictionary

/- SilentProjection -/
section
noncomputable section
namespace Fruit.Silent.Tate

open Dwork Finset Equiv
open scoped Classical BigOperators

variable {p : ℕ} [Fact p.Prime] {A E J G : Type}
variable [Fintype A] [LinearOrder A] [Fintype E] [Fintype J]
variable {σ ρ : Perm A} {τ π : Perm J} {q r : ℂ_[p]} {a b : J → ℂ_[p]}
variable {U V X Y : Operator p E J}

abbrev CubeOp (p : ℕ) [Fact p.Prime] (A E J : Type) :=
  Operator p (Finset A × (A → E)) J

def action (σ : Perm A) : CubeOp p A E J :=
  signed σ (fun _ => reorder σ)

omit [Fintype E] [Fintype J] in
theorem action_mul (ρ σ : Perm A) :
    (action ρ : CubeOp p A E J).comp (action σ) = action (ρ * σ) := by
  unfold action
  rw [signed_comp]
  simp only [reorder_comp]

omit [Fintype E] [Fintype J] in
theorem action_one : (action 1 : CubeOp p A E J) = 1 := by
  apply ext_put
  intro s x
  rw [action,signed_one]
  have h : (reorder 1 : Operator p (A → E) J) = 1 := by
    apply ext_basis
    intro e m
    rw [reorder_basis]
    rfl
  rw [h]
  rfl

omit [Fintype A] [LinearOrder A] [Fintype E] [Fintype J] in
theorem onRows_var (hU : Semilinear U τ q a) (hV : Semilinear V τ q a)
    (s : Finset A) (i : A) : Semilinear (onRows U V s i) τ q a := by
  unfold onRows
  split <;> assumption

theorem action_assembled (ρ σ : Perm A) (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1)
    (hU : Semilinear U τ q a) (hV : Semilinear V τ q a) :
    (action ρ).comp (assembled σ τ hq ha U V) = assembled (ρ * σ) τ hq ha U V := by
  unfold action assembled
  rw [signed_comp]
  exact congrArg (signed (ρ * σ)) (funext fun s =>
    reorder_common ρ σ hq ha (onRows_var hU hV s))

theorem assembled_action (ρ σ : Perm A) (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1)
    (hU : Semilinear U τ q a) (hV : Semilinear V τ q a) :
    (assembled ρ τ hq ha U V).comp (action σ) = assembled (ρ * σ) τ hq ha U V := by
  unfold action assembled
  rw [signed_comp]
  apply congrArg (signed (ρ * σ))
  funext s
  rw [common_reorder ρ σ hq ha (onRows_var hU hV (Digits.send σ s))]
  have he : (fun i => onRows U V (Digits.send σ s) (σ i)) = onRows U V s := by
    funext i
    by_cases hi : i ∈ s <;> simp [onRows,Digits.mem_send,hi]
  rw [he]

theorem assembled_comp (ρ σ : Perm A) (hr : ‖r‖ ≤ 1) (hb : ∀ j, ‖b j‖ ≤ 1)
    (hX : Semilinear X π r b) (hY : Semilinear Y π r b)
    (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1) (hU : Semilinear U τ q a) (hV : Semilinear V τ q a) :
    (assembled ρ π hr hb X Y).comp (assembled σ τ hq ha U V) =
      assembled (ρ * σ) (π * τ) (scalar_bound hr hq) (offset_bound τ hq ha hb)
        (X.comp U) (Y.comp V) := by
  unfold assembled
  rw [signed_comp]
  apply congrArg (signed (ρ * σ))
  funext s
  rw [common_comp ρ σ hr hb (onRows_var hX hY (Digits.send σ s)) hq ha (onRows_var hU hV s)]
  apply congrArg (common _ _ _ _)
  funext i
  simp only [onRows,Digits.mem_send]
  split <;> rfl

theorem assembled_pow (σ : Perm A) (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1)
    (hU : Semilinear U τ q a) (hV : Semilinear V τ q a) (n : ℕ) :
    (assembled σ τ hq ha U V) ^ n =
      assembled (σ ^ n) (τ ^ n) (scalar_pow_bound hq n) (iterateOffset_bound τ hq ha n)
        (U ^ n) (V ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero,iterateOffset]
    apply ext_put
    intro s x
    have h : onRows (1 : Operator p E J) 1 s = (fun _ => 1) := by
      funext i
      simp [onRows]
    rw [assembled,signed_one,h,common_one]
    rfl
  | succ n ih =>
    rw [pow_succ',ih]
    change (assembled σ τ hq ha U V).comp (assembled (σ ^ n) (τ ^ n)
      (scalar_pow_bound hq n) (iterateOffset_bound τ hq ha n) (U ^ n) (V ^ n)) = _
    rw [assembled_comp _ _ _ _ hU hV _ _ (hU.pow n) (hV.pow n)]
    simp only [pow_succ',iterateOffset]
    rfl

variable [Group G] [Fintype G]

def characterAction (g : G →* Perm A) (χ : G →* ℂ_[p]) (i : G) :
    CubeOp p A E J := χ i • action (g i)

def projector (g : G →* Perm A) (χ : G →* ℂ_[p]) : CubeOp p A E J :=
  Nuclear.average (characterAction g χ)

omit [Fintype E] [Fintype J] in
theorem projector_sq (g : G →* Perm A) (χ : G →* ℂ_[p]) :
    (projector g χ : CubeOp p A E J).comp (projector g χ) = projector g χ := by
  apply ContinuousLinearMap.ext
  intro x
  refine Nuclear.average_projector (g := characterAction (J := J) (E := E) g χ) ?_ x
  intro i j y
  simp only [characterAction,smul_apply,map_smul,smul_smul,map_mul]
  rw [← ContinuousLinearMap.comp_apply,action_mul,mul_comm (χ j)]

theorem projector_assembled (g : G →* Perm A) (χ : G →* ℂ_[p])
    (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1) (hU : Semilinear U τ q a) (hV : Semilinear V τ q a) :
    (projector g χ).comp (assembled 1 τ hq ha U V) =
      (assembled 1 τ hq ha U V).comp (projector g χ) := by
  apply ContinuousLinearMap.ext
  intro x
  refine Nuclear.average_commute (characterAction (E := E) (J := J) g χ)
    (characterAction g χ) (assembled (1 : Perm A) τ hq ha U V).toLinearMap ?_ x
  intro i y
  have h : (action (g i)).comp (assembled 1 τ hq ha U V) =
      (assembled 1 τ hq ha U V).comp (action (g i)) := by
    rw [action_assembled _ _ _ _ hU hV,assembled_action _ _ _ _ hU hV,mul_one,one_mul]
  change χ i • action (g i) (assembled 1 τ hq ha U V y) =
    assembled 1 τ hq ha U V (χ i • action (g i) y)
  rw [map_smul]
  exact congrArg (χ i • ·) (DFunLike.congr_fun h y)

omit [Fintype E] [Fintype J] in
theorem projected_trace (g : G →* Perm A) (χ : G →* ℂ_[p]) {T : CubeOp p A E J}
    (ht : IsNuclear T) :
    nuclearTrace ((projector g χ).comp T) =
      (∑ i, χ i * nuclearTrace ((action (g i)).comp T)) / (Fintype.card G : ℂ_[p]) := by
  have ht' (i : G) := ht.comp_left (characterAction (E := E) (J := J) g χ i)
  have h : (projector g χ).comp T =
      (Fintype.card G : ℂ_[p])⁻¹ • ∑ i, (characterAction g χ i).comp T := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [projector,ContinuousLinearMap.comp_apply,Nuclear.average_apply,
      smul_apply,sum_apply]
  rw [h,nuclearTrace_smul,Nuclear.trace_sum _ _ ht',div_eq_mul_inv,mul_comm]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have he : (characterAction g χ i).comp T = χ i • (action (g i)).comp T := rfl
  rw [he,nuclearTrace_smul]

abbrev Marks (d k : ℕ) := Perm (Fin d) × Perm (Fin k)

def markedAction {d k : ℕ} (e : A ≃ (Fin d ⊕ Fin k)) : Marks d k →* Perm A where
  toFun g := (e.trans (Equiv.sumCongr g.1 g.2)).trans e.symm
  map_one' := by
    ext i
    change e.symm (Equiv.sumCongr (1 : Perm (Fin d)) (1 : Perm (Fin k)) (e i)) = i
    have ho : Equiv.sumCongr (1 : Perm (Fin d)) (1 : Perm (Fin k)) (e i) = e i := by
      cases e i <;> rfl
    rw [ho,e.symm_apply_apply]
  map_mul' g h := by
    ext i
    change e.symm (Equiv.sumCongr (g.1 * h.1) (g.2 * h.2) (e i)) =
      e.symm (Equiv.sumCongr g.1 g.2 (e (e.symm (Equiv.sumCongr h.1 h.2 (e i)))))
    rw [e.apply_symm_apply]
    cases e i <;> rfl

def markSign (p d k : ℕ) [Fact p.Prime] : Marks d k →* ℂ_[p] where
  toFun g := ((Perm.sign g.1 : ℤ) : ℂ_[p])
  map_one' := by simp
  map_mul' := by intro g h; simp [Units.val_mul]

theorem action_trace (ρ : Perm A) (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1)
    (hU : Semilinear U τ q a) (hV : Semilinear V τ q a) :
    nuclearTrace ((action ρ).comp ((assembled 1 τ hq ha U V).comp degreeSign)) =
      nuclearTrace ((assembled ρ τ hq ha U V).comp degreeSign) := by
  rw [← ContinuousLinearMap.comp_assoc,action_assembled _ _ hq ha hU hV,mul_one]

variable [DecidableEq J]

set_option maxHeartbeats 600000 in
theorem zero_projected (g : G →* Perm A) (χ : G →* ℂ_[p])
    {b : ℕ} [NeZero b] {D : Operator p Unit J}
    (c : E) (hU : Semilinear U τ ((p^b : ℕ) : ℂ_[p]) a)
    (hD : Semilinear D τ ((p^b : ℕ) : ℂ_[p]) a)
    (nu : ‖U‖ ≤ 1) (nd : ‖D‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1) :
    (∑ i, χ i * (Fruit.Grid.ratio (g i) τ p b * ∏ z : Cycles (g i),
      (nuclearTrace (U ^ Fintype.card (Rows (g i) z)) -
       nuclearTrace (D ^ Fintype.card (Rows (g i) z))))) / (Fintype.card G : ℂ_[p]) =
    nuclearTrace ((projector g χ).comp ((assembled 1 τ (power_contract p b).le ha U
      ((relation c).pad D)).comp degreeSign)) := by
  have hn := assembled_nuclear (1 : Perm A) τ (power_contract p b) ha U ((relation c).pad D)
  refine Eq.trans ?_ (projected_trace g χ (hn.comp_right degreeSign)).symm
  refine congrArg (fun z : ℂ_[p] => z / (Fintype.card G : ℂ_[p])) ?_
  refine sum_congr rfl fun i _ => congrArg (fun z => χ i * z) ?_
  exact (assembled_ratio (g i) τ c hU hD nu nd ha).trans
    (action_trace (g i) (power_contract p b).le ha hU ((relation c).pad_semilinear hD)).symm

end Fruit.Silent.Tate
end
end

/- SilentTransfer -/
section
noncomputable section
namespace Fruit.Silent.Tate

open Dwork Finset Filter TgfqtShortProof TgfqtShortProof.Toric
open scoped Classical BigOperators Topology

section Algebra
variable {K X : Type} [Field K] [AddCommGroup X] [Module K X]

theorem inner_inverse (d : Module.End K X) :
    ∃ r : Module.End K X, ∀ x, d (r (d x)) = d x := by
  obtain ⟨s,hs⟩ := d.rangeRestrict.exists_rightInverse_of_surjective d.range_rangeRestrict
  obtain ⟨t,ht⟩ := d.range.subtype.exists_leftInverse_of_injective d.range.ker_subtype
  refine ⟨s.comp t,fun x => ?_⟩
  have he : t (d x) = d.rangeRestrict x := LinearMap.congr_fun ht (d.rangeRestrict x)
  rw [LinearMap.comp_apply,he]
  exact congrArg Subtype.val (LinearMap.congr_fun hs (d.rangeRestrict x))

/- Algebraic exactness suffices after cutting the source to finitely many heights. -/
theorem null_homotopy (d Z : Module.End K X) (hd : ∀ x, d (d x) = 0)
    (hz : ∀ x, d (Z x) = Z (d x))
    (hb : ∀ x, d x = 0 → ∃ y, d y = Z x) :
    ∃ H : Module.End K X, ∀ x, Z x = d (H x) + H (d x) := by
  obtain ⟨r,hr⟩ := inner_inverse d
  let P := LinearMap.id (R := K) (M := X) - r.comp d - d.comp r
  have hp (x) : P x = x - r (d x) - d (r x) := rfl
  have h1 (x) : d (P x) = 0 := by rw [hp,map_sub,map_sub,hr,hd,sub_self,sub_zero]
  have h2 (x) : P (d x) = 0 := by rw [hp,hd,map_zero,sub_zero,hr,sub_self]
  refine ⟨Z.comp r + r.comp (Z.comp P),fun x => ?_⟩
  obtain ⟨y,hy⟩ := hb _ (h1 x)
  change Z x = d (Z (r x) + r (Z (P x))) + (Z (r (d x)) + r (Z (P (d x))))
  rw [h2,map_zero,map_zero,add_zero,map_add,hz,← hy,hr,hy,hp,map_sub,map_sub]
  abel

end Algebra

variable {p : ℕ} [Fact p.Prime] {I J : Type} {w : I → PosReal} {u : J → PosReal}

abbrev EndSpace (p : ℕ) [Fact p.Prime] {I : Type} (w : I → PosReal) :=
  WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w

def cutoffMap (H : Module.End ℂ_[p] (WeightedC0 p I w)) (s : Finset I) : EndSpace p w :=
  ∑ i ∈ s, (WeightedC0.coordCLM i).smulRight (H (Toric.pt w i))

theorem cutoffMap_apply (H : Module.End ℂ_[p] (WeightedC0 p I w)) (s : Finset I)
    (x : WeightedC0 p I w) : cutoffMap H s x = H (truncProj s x) := by
  have he : truncProj s x = ∑ i ∈ s, x i • Toric.pt w i := by
    apply WeightedC0.ext
    intro i
    rw [truncProj_apply,WeightedC0.sum_apply]
    by_cases hi : i ∈ s
    · rw [sum_eq_single_of_mem i hi]
      · simp [hi,WeightedC0.smul_apply,pt_apply]
      · intro k _ hk
        simp [WeightedC0.smul_apply,pt_apply,hk.symm]
    rw [ite_eq_right hi]
    symm
    exact sum_eq_zero fun k hk => by
      have hne : i ≠ k := fun he => hi (he.symm ▸ hk)
      simp [WeightedC0.smul_apply,pt_apply,hne]
  rw [he,map_sum,cutoffMap,sum_apply]
  refine sum_congr rfl fun i _ => ?_
  exact (map_smul H _ _).symm

theorem trace_cutoff {V : EndSpace p w} (hv : IsNuclear V)
    {s : ℕ → Finset I} (hs : Tendsto s atTop atTop) :
    Tendsto (fun n => nuclearTrace (V.comp (truncProj (s n)))) atTop (𝓝 (nuclearTrace V)) := by
  have he (n : ℕ) : nuclearTrace (V.comp (truncProj (s n))) =
      ∑ i ∈ s n, matrixEntry V i i := by
    rw [nuclearTrace_comp_comm hv,nuclearTrace_truncProj_comp,Matrix.trace]
    exact Finset.sum_coe_sort (s n) (fun i => matrixEntry V i i)
  simp_rw [he]
  exact hv.summable_diag.hasSum.comp hs

theorem trace_anticommute {D Z V : EndSpace p w} (hv : IsNuclear V)
    (hd : ∀ x, D (D x) = 0) (hz : ∀ x, D (Z x) = Z (D x))
    (hc : ∀ x, V (D x) = -D (V x))
    {s : ℕ → Finset I} (hs : Tendsto s atTop atTop)
    (hcut : ∀ n x, D (truncProj (s n) x) = truncProj (s n) (D x))
    (hb : ∀ n x, D x = 0 → ∃ y, D y = Z (truncProj (s n) x)) :
    nuclearTrace (V.comp Z) = 0 := by
  have he (n : ℕ) : nuclearTrace ((V.comp Z).comp (truncProj (s n))) = 0 := by
    let R := Z.comp (truncProj (s n))
    have hr (x) : D (R x) = R (D x) := by
      simp only [R,ContinuousLinearMap.comp_apply,hz,hcut]
    obtain ⟨H,hH⟩ := null_homotopy D.toLinearMap R.toLinearMap hd hr (hb n)
    let B := cutoffMap H (s n)
    have eq : (V.comp Z).comp (truncProj (s n)) =
        (V.comp B).comp D - D.comp (V.comp B) := by
      apply ContinuousLinearMap.ext
      intro x
      change V (Z (truncProj (s n) x)) = V (B (D x)) - D (V (B x))
      have h : Z (truncProj (s n) x) = D (B x) + B (D x) := by
        simp only [B,cutoffMap_apply]
        rw [← hcut n]
        have hi : truncProj (s n) (truncProj (s n) x) = truncProj (s n) x := by
          apply WeightedC0.ext
          intro i
          simp only [truncProj_apply]
          split <;> rfl
        have h := hH (truncProj (s n) x)
        change Z (truncProj (s n) (truncProj (s n) x)) = _ at h
        rw [hi] at h
        exact h
      rw [h,map_add,hc,sub_eq_add_neg,add_comm]
    have hn := hv.comp_right B
    rw [eq,nuclearTrace_sub (hn.comp_right D) (hn.comp_left D),
      nuclearTrace_comp_comm hn,sub_self]
  have ht := trace_cutoff (hv.comp_right Z) hs
  simp_rw [he] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

/- Projected cycles mapping to zero in the saturated target are boundaries.
   The chosen section of the target need not commute with the branch. -/
theorem saturated_trace {D P T G : EndSpace p w} (hT : IsNuclear T)
    (A : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J u)
    (L : WeightedC0 p J u →L[ℂ_[p]] WeightedC0 p I w)
    (Q : EndSpace p u) (hd : ∀ x, D (D x) = 0)
    (hp : ∀ x, D (P x) = P (D x)) (ht : ∀ x, T (D x) = D (T x))
    (hg : ∀ x, G (D x) = -D (G x)) (hgp : ∀ x, G (P x) = P (G x))
    (hA : ∀ x, A (D x) = 0) (hL : ∀ y, D (L y) = 0)
    (hGL : ∀ y, G (L y) = L y)
    (hQ : ∀ x, A (P x) = Q (A x)) (htp : ∀ x, T (P x) = P (T x))
    {s : ℕ → Finset I} (hs : Tendsto s atTop atTop)
    (hcut : ∀ n x, D (truncProj (s n) x) = truncProj (s n) (D x))
    (hex : ∀ n x, D x = 0 → ∃ y, D y = P (truncProj (s n) x - L (A (truncProj (s n) x)))) :
    nuclearTrace (P.comp (T.comp G)) = nuclearTrace (Q.comp (A.comp (T.comp L))) := by
  let Z := P - (P.comp L).comp A
  have hz (x) : Z x = P x - P (L (A x)) := rfl
  have hdZ (x) : D (Z x) = Z (D x) := by
    simp only [hz,map_sub,hp,hL,hA,map_zero]
  have hb (n x) (hx : D x = 0) : ∃ y, D y = Z (truncProj (s n) x) := by
    rw [hz,← map_sub]
    exact hex n x hx
  have hc (x) : (T.comp G) (D x) = -D ((T.comp G) x) := by
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,hg,map_neg,ht]
  have hn := hT.comp_right G
  have he := trace_anticommute hn hd hdZ hc hs hcut hb
  have heq : (T.comp G).comp Z =
      (T.comp G).comp P - ((T.comp G).comp (P.comp L)).comp A := by
    apply ContinuousLinearMap.ext
    intro x
    change (T.comp G) (Z x) = (T.comp G) (P x) - (T.comp G) (P (L (A x)))
    rw [hz,map_sub]
  rw [heq,nuclearTrace_sub (hn.comp_right P) ((hn.comp_right (P.comp L)).comp_right A),
    nuclearTrace_comp_comm hn P,nuclearTrace_comp_comm (hn.comp_right (P.comp L)) A,
    sub_eq_zero] at he
  rw [he]
  congr 1
  apply ContinuousLinearMap.ext
  intro y
  change A (T (G (P (L y)))) = Q (A (T (L y)))
  rw [hgp,hGL,htp,hQ]

end Fruit.Silent.Tate
end
end

/- RankSaturation -/
section
section
open Finset Dwork MvPolynomial Fruit.Fiber Fruit.Silent.Tate Fruit.Thin.Ordered
open Fruit.Fiber.Koszul (parity)
open scoped Classical
noncomputable section
namespace Fruit.Rank.Facial

variable {p : ℕ} [Fact p.Prime] {A J B : Type} [LinearOrder A] [Fintype A]
  [Fintype J] [Fintype B] {d k : ℕ}

abbrev FiniteChains (p : ℕ) [Fact p.Prime] (A J : Type) :=
  Ordered.Chains A J (MvPolynomial J ℂ_[p])

def embed (p : ℕ) [Fact p.Prime] (A J : Type) [Fintype A] :
    FiniteChains p A J →ₗ[ℂ_[p]] Total p A J where
  toFun x := ∑ s, put s (Shell.evaluate p A J (x s))
  map_add' x y := by simp only [Pi.add_apply,map_add,sum_add_distrib]
  map_smul' r x := by simp only [Pi.smul_apply,map_smul,Finset.smul_sum,RingHom.id_apply]

lemma face_embed (s : Finset A) (x : FiniteChains p A J) :
    get s (embed p A J x) = Shell.evaluate p A J (x s) := by
  change get s (∑ t, put t (Shell.evaluate p A J (x t))) = _
  rw [map_sum,sum_eq_single s]
  · rw [get_put]
  · intro t _ ht
    exact get_put_ne ht.symm _
  · simp

lemma embed_inj : Function.Injective (embed p A J) := by
  intro x y h
  funext s
  apply evaluate_inj p A J
  rw [← face_embed,← face_embed,h]

lemma eval_atoms {L M : Shell.Poly p A J →ₗ[ℂ_[p]] Shell.Space p A J}
    (h : ∀ e m, L (Shell.atom p e m) = M (Shell.atom p e m)) (x : Shell.Poly p A J) :
    L x = M x := by
  obtain ⟨u,rfl⟩ := (Words.assemble A J ℂ_[p]).surjective x
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
  | single z a =>
    obtain ⟨e,m⟩ := z
    have he : Finsupp.single (e,m) a = a • Tate.unitVec ℂ_[p] (e,m) := by
      rw [Tate.unitVec,Finsupp.smul_single,smul_eq_mul,mul_one]
    rw [he,map_smul,Words.assemble_unit,← Shell.atom,map_smul,map_smul,h]

set_option maxHeartbeats 650000 in
lemma eval_edge (i : A) (x : Shell.Poly p A J) :
    Shell.evaluate p A J (Ordered.edge X i x) = Shell.insertOp p i (Shell.evaluate p A J x) := by
  let L : Module.End ℂ_[p] (Shell.Poly p A J) :=
    (Ordered.edge (X : J → MvPolynomial J ℂ_[p]) i).restrictScalars ℂ_[p]
  refine eval_atoms (p := p) (A := A) (J := J)
    (L := (Shell.evaluate p A J).comp L)
    (M := (Shell.insertOp p (J := J) i).toLinearMap.comp (Shell.evaluate p A J)) ?_ x
  intro e m
  change Shell.evaluate p A J (Ordered.edge X i (Shell.atom p e m)) =
    Shell.insertOp p i (Shell.evaluate p A J (Shell.atom p e m))
  rw [Shell.evaluate_atom,Shell.insert_basis,Shell.atom,map_smul,Ordered.edge_word,
    Shell.atom_insert,map_sum]
  simp only [Shell.evaluate_atom]

lemma eval_C (a : ℂ_[p]) (x : Shell.Poly p A J) :
    Shell.evaluate p A J (C (σ := J) a • x) = a • Shell.evaluate p A J x := by
  rw [show C (σ := J) a = algebraMap ℂ_[p] (MvPolynomial J ℂ_[p]) a from rfl,
    IsScalarTower.algebraMap_smul,map_smul]

theorem embed_boundary (x : FiniteChains p A J) :
    boundary p A J (embed p A J x) = embed p A J (Ordered.D X x) := by
  apply ext
  intro s
  rw [get_boundary,face_embed,Ordered.D,Tensor.component,map_sum]
  apply sum_congr rfl
  intro i _
  split
  · rw [map_zero]
  · have hs : parity (MvPolynomial J ℂ_[p]) i s = C (parity ℂ_[p] i s) := by
      simp only [Fiber.Koszul.parity,map_pow,map_neg,map_one]
    rw [hs,eval_C,eval_edge,face_embed]

def mask (p : ℕ) [Fact p.Prime] (A : Type) [Fintype A] [LinearOrder A] (c : J) :
    CubeOp p A J J :=
  Silent.Tate.signed 1 (fun s => Tensor.relabel p J (Ordered.fill c s))

lemma get_mask (s : Finset A) (c : J) (x : Total p A J) :
    get s (mask p A c x) = Tensor.relabel p J (Ordered.fill c s) (get s x) := by
  have h := get_signed (1 : Equiv.Perm A)
    (fun t => Tensor.relabel p J (Ordered.fill c t)) s x
  rw [← Tensor.send_image,Digits.send_one,Digits.twist_one,one_smul] at h
  exact h

lemma eval_turn (σ : Equiv.Perm A) (c : J) (s : Finset A) (x : Shell.Poly p A J) :
    Shell.evaluate p A J (Ordered.mapWord (MvPolynomial J ℂ_[p]) (Ordered.turn σ c s) x) =
      reorder σ (Tensor.relabel p J (Ordered.fill c s) (Shell.evaluate p A J x)) := by
  refine eval_atoms
    (L := (Shell.evaluate p A J).comp
      ((Ordered.mapWord (MvPolynomial J ℂ_[p]) (Ordered.turn σ c s)).restrictScalars ℂ_[p]))
    (M := ((reorder σ).comp (Tensor.relabel p J (Ordered.fill c s))).toLinearMap.comp
      (Shell.evaluate p A J)) ?_ x
  intro e m
  change Shell.evaluate p A J (Ordered.mapWord (MvPolynomial J ℂ_[p]) (Ordered.turn σ c s) (Shell.atom p e m)) =
    reorder σ (Tensor.relabel p J (Ordered.fill c s) (Shell.evaluate p A J (Shell.atom p e m)))
  rw [Shell.evaluate_atom,Tensor.relabel_basis,reorder_basis,Shell.atom,map_smul,
    Ordered.map_word,← Shell.atom,Shell.evaluate_atom]
  rfl

lemma embed_action (σ : Equiv.Perm A) (c : J) (x : FiniteChains p A J) :
    Silent.Tate.action σ (mask p A c (embed p A J x)) = embed p A J (Ordered.spin _ σ c x) := by
  apply ext
  intro t
  obtain ⟨s,rfl⟩ : ∃ s : Finset A, s.image σ = t :=
    ⟨t.image σ.symm,by simp [image_image,Function.comp_def]⟩
  have hs : twist (MvPolynomial J ℂ_[p]) σ s = C (twist ℂ_[p] σ s) := by
    simp only [twist,map_prod,apply_ite C,map_neg,map_one]
  rw [Silent.Tate.action,get_signed,get_mask,face_embed,face_embed,Ordered.spin_at,hs,eval_C,eval_turn]

variable (e : A ≃ Fin d ⊕ Fin k)

def marked (p : ℕ) [Fact p.Prime] (e : A ≃ Fin d ⊕ Fin k) (c : J) : CubeOp p A J J :=
  (projector (markedAction e) (markSign p d k)).comp (mask p A c)

theorem embed_marked (c : J) (x : FiniteChains p A J) :
    marked p e c (embed p A J x) = embed p A J (Ordered.avg ℂ_[p] e c x) := by
  have h (a : ℂ_[p]) (z : FiniteChains p A J) :
      embed p A J (C (σ := J) a • z) = a • embed p A J z := by
    rw [show C (σ := J) a = algebraMap ℂ_[p] (MvPolynomial J ℂ_[p]) a from rfl,
      IsScalarTower.algebraMap_smul,map_smul]
  rw [marked,ContinuousLinearMap.comp_apply,projector,Nuclear.average_apply,
    Ordered.avg_apply,h,map_sum]
  congr 1
  apply sum_congr rfl
  intro g _
  have hs : Ordered.sign (MvPolynomial J ℂ_[p]) g = C (markSign p d k g) := by
    change _ = C (σ := J) ((Equiv.Perm.sign g.1 : ℤ) : ℂ_[p])
    rw [map_intCast]
    rfl
  rw [characterAction,ContinuousLinearMap.smul_apply,embed_action,Ordered.act,
    LinearMap.smul_apply,hs,h]
  rfl

end Fruit.Rank.Facial
end
end

section
open Finset Dwork MvPolynomial Fruit.Fiber Fruit.Silent.Tate Fruit.Thin.Ordered
open scoped Classical
noncomputable section
namespace Fruit.Rank.Facial

variable {p : ℕ} [Fact p.Prime] {A J B : Type} [LinearOrder A] [Fintype A]
    [Fintype J] [Fintype B] {d k : ℕ}

def ground (p : ℕ) [Fact p.Prime] (A : Type) [Fintype A] (c : J) : CubeOp p A J J :=
  (put ∅).comp ((Shell.P p A c).comp (get ∅))

lemma ground_apply (c : J) (x : Total p A J) : ground p A c x = put ∅ (Shell.P p A c (get ∅ x)) :=
  rfl

lemma boundary_sub (c : J) (x : Total p A J) :
    boundary p A J (x - ground p A c x) = boundary p A J x := by
  rw [map_sub,ground_apply,boundary_ground,sub_zero]

lemma ground_zero (c : J) (x : Total p A J) : ground p A c (boundary p A J x) = 0 := by
  rw [ground_apply,ground_boundary,map_zero]

lemma clear_zero (c : J) (x : Total p A J) :
    Shell.W p A c (get ∅ (x - ground p A c x)) = 0 := by
  rw [ground_apply,map_sub,get_put,map_sub,Shell.W_P,sub_self]

lemma finite_cut (n : ℕ) (x : Total p A J) :
    ∃ z, embed p A J z = truncProj (cutoff A J n) x := by
  choose z hz using fun s => polynomial_cut n s (get s x)
  refine ⟨z,ext fun s => ?_⟩
  rw [face_embed,get_cut,hz]

lemma cut_put (n : ℕ) (s : Finset A) (x : Shell.Space p A J) :
    truncProj (cutoff A J n) (put s x) = put s (blockCut p n s x) := by
  apply ext
  intro t
  rw [get_cut]
  by_cases ht : t = s
  · subst t
    rw [get_put,get_put]
  rw [get_put_ne ht,get_put_ne ht,map_zero]

lemma finite_sub (n : ℕ) (c : J) (x : Total p A J) :
    ∃ z, embed p A J z = truncProj (cutoff A J n) x -
        ground p A c (truncProj (cutoff A J n) x) := by
  obtain ⟨z,hz⟩ := finite_cut n (x - ground p A c x)
  refine ⟨z,?_⟩
  rw [hz,map_sub,ground_apply,ground_apply,cut_put,get_cut,project_cut]

variable (e : A ≃ Fin d ⊕ Fin k)

lemma atom_face (s : Finset A) (w : A → J) (u : J →₀ ℕ) :
    embed p A J (Pi.single s (Shell.atom p w u)) = basis p (s,w) u := by
  rw [← put_basis]
  apply ext
  intro t
  rw [face_embed]
  by_cases ht : t = s
  · subst t
    rw [Pi.single_eq_same,Shell.evaluate_atom,get_put]
  rw [Pi.single_eq_of_ne ht,map_zero,get_put_ne ht]

/- Equality of the two bounded operators follows from the polynomial
chain identity on all coordinate vectors, with no choice of a norm
for a homotopy on the infinite sum. -/
theorem marked_chain (c : J) (x : Total p A J) :
    boundary p A J (marked p e c x) = marked p e c (boundary p A J x) := by
  have h : (boundary p A J).comp (marked p e c) = (marked p e c).comp (boundary p A J) := by
    apply ext_basis
    rintro ⟨s,w⟩ u
    rw [← atom_face,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
      embed_marked,embed_boundary,embed_boundary,embed_marked,Ordered.avg_chain]
  exact DFunLike.congr_fun h x

def remainder (p : ℕ) [Fact p.Prime] (e : A ≃ Fin d ⊕ Fin k) (c : J) : CubeOp p A J J :=
  (marked p e c).comp (1 - ground p A c)

lemma remainder_apply (c : J) (x : Total p A J) :
    remainder p e c x = marked p e c (x - ground p A c x) := rfl

theorem remainder_chain (c : J) (x : Total p A J) :
    boundary p A J (remainder p e c x) = remainder p e c (boundary p A J x) := by
  rw [remainder_apply,marked_chain,boundary_sub,remainder_apply,ground_zero,sub_zero]

theorem truncated_exact (hd : d < Fintype.card B) (n : ℕ) (x : Total p A (Option B))
    (hx : boundary p A _ x = 0) :
    ∃ y, boundary p A _ y = remainder p e none (truncProj (cutoff A (Option B) n) x) := by
  obtain ⟨z,hz⟩ := finite_sub n none x
  have hD : Ordered.D X z = 0 := by
    apply embed_inj (p := p)
    rw [← embed_boundary,hz,boundary_sub,boundary_cut,hx,map_zero,map_zero]
  have hW : Words.chart A X none (z ∅) = 0 := by
    apply evaluate_inj p A _
    rw [← Shell.W_evaluate,← face_embed,hz,clear_zero,map_zero]
  obtain ⟨y,hy⟩ := Ordered.avg_boundary e hd z hD hW
  refine ⟨embed p A _ y,?_⟩
  rw [embed_boundary,hy,← embed_marked,hz,remainder_apply]

end Fruit.Rank.Facial
end
end
end

/- RankTrace -/
section
open Dwork Finset Equiv Fruit.Silent.Tate Fruit.Fiber
open scoped Classical
noncomputable section
namespace Fruit.Rank.Facial

variable {p : ℕ} [Fact p.Prime] {A J : Type} [Fintype A] [LinearOrder A] [Fintype J]
  {τ : Perm J} {q : ℂ_[p]} {a : J → ℂ_[p]}

/- Every input letter of a padded relation has the same column.
Hence replacing all those letters by a single fixed symbol has
no effect on the branch, even with a nonzero translation. -/
omit [LinearOrder A] in
lemma common_mask (σ : Perm A) (τ : Perm J) (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1)
    (c : J) (U : Operator p J J) (V : Operator p Unit J) (s : Finset A) (x : Shell.Space p A J) :
    common σ τ hq ha (onRows U ((relation c).pad V) s)
      (Tensor.relabel p J (Ordered.fill c s) x) =
        common σ τ hq ha (onRows U ((relation c).pad V) s) x := by
  let T := onRows U ((relation c).pad V) s
  let F := common σ τ hq ha T
  have he : F.comp (Tensor.relabel p J (Ordered.fill c s)) = F := by
    have hf : Semilinear F τ q a := common_var _ _ _ _ _
    refine semilinear_ext ?_ hf ?_
    · intro j y
      rw [ContinuousLinearMap.comp_apply,Tensor.relabel_var,hf j,ContinuousLinearMap.comp_apply]
    intro w
    rw [ContinuousLinearMap.comp_apply,Tensor.relabel_basis]
    have h (i : A) : T i (basis p (Ordered.fill c s w i) 0) = T i (basis p (w i) 0) := by
      by_cases hi : i ∈ s
      · simp only [T,onRows,hi,ite_true,← Tensor.odd_pad,Tensor.odd,
          ContinuousLinearMap.comp_apply,Tensor.relabel_basis]
      · rw [Ordered.fill,ite_eq_right hi]
    unfold F common
    rw [branch_constant,branch_constant]
    exact congrArg (fun z : A → Coeffs p J J =>
      Silent.Tate.diagonal (rowProduct (B := fun _ => J) σ z)) (funext h)
  exact DFunLike.congr_fun he x

theorem assembled_mask (σ : Perm A) (τ : Perm J) (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1)
    (c : J) (U : Operator p J J) (V : Operator p Unit J) :
    (assembled σ τ hq ha U ((relation c).pad V)).comp (mask p A c) =
      assembled σ τ hq ha U ((relation c).pad V) := by
  apply ext_put
  intro s x
  rw [ContinuousLinearMap.comp_apply,mask,signed_one,assembled,signed_put,signed_put,
    common_mask]

lemma assembled_ground (σ : Perm A) (τ : Perm J) (hq : ‖q‖ ≤ 1) (ha : ∀ j, ‖a j‖ ≤ 1)
    (U V : Operator p J J) (x : Shell.Space p A J) :
    assembled σ τ hq ha U V (degreeSign (put ∅ x)) =
      put ∅ (common σ τ hq ha (fun _ => U) x) := by
  rw [degreeSign_put,card_empty,pow_zero,one_smul,assembled,signed_put]
  have he : onRows U V (∅ : Finset A) = fun _ => U := by funext i; simp [onRows]
  simp [twist,Digits.send,he]

omit [LinearOrder A] in
lemma common_nuclear (σ : Perm A) (τ : Perm J) (hq : ‖q‖ < 1) (ha : ∀ j, ‖a j‖ ≤ 1)
    (U : Operator p J J) :
    IsNuclear (common σ τ hq.le ha (fun _ => U)) :=
  (branch_trace τ (fun e => Silent.Tate.diagonal (productColumns (B := fun _ => J) σ
    (fun _ x => U (basis p x 0)) e)) hq ha).1

theorem trace_ground (σ : Perm A) (τ : Perm J) (hq : ‖q‖ < 1) (ha : ∀ j, ‖a j‖ ≤ 1)
    (U V : Operator p J J) (c : J) :
    nuclearTrace (((assembled σ τ hq.le ha U V).comp degreeSign).comp (ground p A c)) =
      nuclearTrace ((Shell.P p A c).comp
        ((common σ τ hq.le ha (fun _ => U)).comp (Shell.P p A c))) := by
  let P := Shell.P p A c
  let C := common σ τ hq.le ha (fun _ => U)
  let L := (put (∅ : Finset A)).comp (C.comp P)
  let R := P.comp (get (∅ : Finset A))
  have hn : IsNuclear C := common_nuclear σ τ hq ha U
  have hl : IsNuclear L := (hn.comp_right P).comp_left _
  have he : ((assembled σ τ hq.le ha U V).comp degreeSign).comp (ground p A c) = L.comp R := by
    apply ContinuousLinearMap.ext
    intro x
    have hi : P (P (get ∅ x)) = P (get ∅ x) := DFunLike.congr_fun (Shell.P_sq p A c) _
    simp only [ContinuousLinearMap.comp_apply,ground_apply,assembled_ground,L,R]
    exact congrArg (fun y => put (∅ : Finset A) (C y)) hi.symm
  rw [he,nuclearTrace_comp_comm hl]
  congr 1
  apply ContinuousLinearMap.ext
  intro x
  change P (get (∅ : Finset A) (put ∅ (C (P x)))) = P (C (P x))
  rw [get_put]

variable {B : Type} [Fintype B] {d k : ℕ}
  {π : Perm (Option B)} {b : Option B → ℂ_[p]}
  {U : Operator p (Option B) (Option B)} {V : Operator p Unit (Option B)}

set_option maxHeartbeats 700000 in
theorem compare (e : A ≃ Fin d ⊕ Fin k) (hd : d < Fintype.card B)
    (hq : ‖q‖ < 1) (ha : ∀ j, ‖b j‖ ≤ 1) (hu : Semilinear U π q b)
    (hv : Semilinear V π q b)
    (h : ∀ x, Tate.extend (Line.diagonal B (padicValSubring p)) (V x) =
      U (Tate.extend (Line.diagonal B (padicValSubring p)) x)) :
    let T := assembled (1 : Perm A) π hq.le ha U ((relation none).pad V)
    let Q := projector (E := Option B) (J := Option B) (markedAction e) (markSign p d k)
    nuclearTrace (Q.comp (T.comp degreeSign)) =
      nuclearTrace (Q.comp ((T.comp degreeSign).comp (ground p A none))) := by
  intro T Q
  let D := boundary p A (Option B)
  let F := T.comp degreeSign
  let E := ground p A (none : Option B)
  have hn : IsNuclear T := assembled_nuclear 1 π hq ha _ _
  have hf : IsNuclear F := hn.comp_right _
  have hc (x) : F (D x) = -D (F x) := by
    change T (degreeSign (boundary p A _ x)) = -D (T (degreeSign x))
    rw [anti,map_neg]
    exact congrArg Neg.neg (chain 1 hq.le ha hu hv h (degreeSign x)).symm
  have hz := trace_anticommute hf (square (p := p) (A := A) (B := B))
    (remainder_chain e none) hc (cutoff_top A _) boundary_cut (truncated_exact e hd)
  have hg : T.comp degreeSign = degreeSign.comp T := signed_grade _ _
  have ht : Q.comp T = T.comp Q :=
    projector_assembled _ _ hq.le ha hu ((relation none).pad_semilinear hv)
  have hqg : Q.comp degreeSign = degreeSign.comp Q := by
    apply ContinuousLinearMap.ext
    intro x
    refine Nuclear.average_commute
      (characterAction (E := Option B) (J := Option B) (markedAction e) (markSign p d k))
      (characterAction (markedAction e) (markSign p d k))
      (degreeSign : CubeOp p A (Option B) (Option B)).toLinearMap ?_ x
    intro g y
    change markSign p d k g • Silent.Tate.action (markedAction e g) (degreeSign y) =
      degreeSign (markSign p d k g • Silent.Tate.action (markedAction e g) y)
    rw [map_smul]
    exact congrArg (markSign p d k g • ·)
      (DFunLike.congr_fun (signed_grade (markedAction e g)
        (fun _ => (reorder (markedAction e g) : Operator p (A → Option B) (Option B)))) y)
  have hm : T.comp (mask p A none) = T := assembled_mask _ _ hq.le ha _ _ _
  have hfm (x : Total p A (Option B)) : F (marked p e none x) = Q (F x) := by
    change T (degreeSign (Q (mask p A none x))) = Q (T (degreeSign x))
    have eq₁ (z) : degreeSign (Q z) = Q (degreeSign z) := DFunLike.congr_fun hqg.symm z
    have eq₂ (z) : T (Q z) = Q (T z) := DFunLike.congr_fun ht.symm z
    have eq₃ (z) : T (degreeSign z) = degreeSign (T z) := DFunLike.congr_fun hg z
    have eq₄ (z) : T (mask p A none z) = T z := DFunLike.congr_fun hm z
    rw [eq₁,eq₂,eq₃,eq₄,eq₃]
  have he : F.comp (remainder p e none) = Q.comp F - Q.comp (F.comp E) := by
    apply ContinuousLinearMap.ext
    intro x
    rw [ContinuousLinearMap.comp_apply,remainder_apply,hfm,map_sub,map_sub]
    rfl
  rw [he,nuclearTrace_sub (hf.comp_left Q) ((hf.comp_right E).comp_left Q),
    sub_eq_zero] at hz
  exact hz

variable [DecidableEq B]

set_option maxHeartbeats 700000 in
theorem super_saturated (e : A ≃ Fin d ⊕ Fin k) (hd : d < Fintype.card B)
    (hq : ‖q‖ < 1) (ha : ∀ j, ‖b j‖ ≤ 1) (hu : Semilinear U π q b)
    (hv : Semilinear V π q b)
    (h : ∀ x, Tate.extend (Line.diagonal B (padicValSubring p)) (V x) =
      U (Tate.extend (Line.diagonal B (padicValSubring p)) x)) :
    (∑ g, markSign p d k g * superTrace (markedAction e g) π hq.le ha U ((relation none).pad V)) /
        (Fintype.card (Marks d k) : ℂ_[p]) =
      (∑ g, markSign p d k g * nuclearTrace ((Shell.P p A none).comp
        ((common (markedAction e g) π hq.le ha (fun _ => U)).comp (Shell.P p A none)))) /
        (Fintype.card (Marks d k) : ℂ_[p]) := by
  have hn := assembled_nuclear (1 : Perm A) π hq ha U ((relation none).pad V)
  have hf := hn.comp_right degreeSign
  have ho := (relation (none : Option B)).pad_semilinear hv
  refine Eq.trans ?_ ((compare e hd hq ha hu hv h).trans ?_)
  · refine Eq.trans ?_ (projected_trace (markedAction e) (markSign p d k) hf).symm
    refine congrArg (fun z : ℂ_[p] => z / (Fintype.card (Marks d k) : ℂ_[p])) ?_
    refine sum_congr rfl fun g _ => congrArg (markSign p d k g * ·) ?_
    exact (trace_assembled (markedAction e g) π hq ha U ((relation none).pad V)).symm.trans
      (action_trace (markedAction e g) hq.le ha hu ho).symm
  · refine (projected_trace (markedAction e) (markSign p d k)
      (hf.comp_right (ground p A none))).trans ?_
    refine congrArg (fun z : ℂ_[p] => z / (Fintype.card (Marks d k) : ℂ_[p])) ?_
    refine sum_congr rfl fun g _ => congrArg (markSign p d k g * ·) ?_
    rw [← ContinuousLinearMap.comp_assoc,← ContinuousLinearMap.comp_assoc,
      action_assembled _ _ hq.le ha hu ho,mul_one]
    exact trace_ground _ π hq ha U ((relation none).pad V) none

omit [LinearOrder A] in
lemma right_projection (c : J) (C : Operator p (A → J) J) (hn : IsNuclear C) :
    nuclearTrace ((Shell.P p A c).comp (C.comp (Shell.P p A c))) =
      nuclearTrace ((Shell.P p A c).comp C) := by
  rw [← ContinuousLinearMap.comp_assoc,nuclearTrace_comp_comm (hn.comp_left (Shell.P p A c))]
  apply congrArg nuclearTrace
  apply ContinuousLinearMap.ext
  intro x
  exact (Shell.splitting p A c).idem (C x)

set_option maxHeartbeats 700000 in
theorem super_projected (e : A ≃ Fin d ⊕ Fin k) (hd : d < Fintype.card B)
    (hq : ‖q‖ < 1) (ha : ∀ j, ‖b j‖ ≤ 1) (hu : Semilinear U π q b)
    (hv : Semilinear V π q b)
    (h : ∀ x, Tate.extend (Line.diagonal B (padicValSubring p)) (V x) =
      U (Tate.extend (Line.diagonal B (padicValSubring p)) x)) :
    (∑ g, markSign p d k g * superTrace (markedAction e g) π hq.le ha U ((relation none).pad V)) /
        (Fintype.card (Marks d k) : ℂ_[p]) =
      (∑ g, markSign p d k g * nuclearTrace ((Shell.P p A none).comp
        (common (markedAction e g) π hq.le ha (fun _ => U)))) /
        (Fintype.card (Marks d k) : ℂ_[p]) := by
  refine (super_saturated e hd hq ha hu hv h).trans ?_
  refine congrArg (fun z : ℂ_[p] => z / (Fintype.card (Marks d k) : ℂ_[p])) ?_
  refine sum_congr rfl fun g _ => congrArg (markSign p d k g * ·) ?_
  exact right_projection none _ (common_nuclear (markedAction e g) π hq ha U)

set_option maxHeartbeats 600000 in
theorem super_character (e : A ≃ Fin d ⊕ Fin k) (hd : d < Fintype.card B)
    (hq : ‖q‖ < 1) (ha : ∀ j, ‖b j‖ ≤ 1) (hu : Semilinear U π q b)
    (hv : Semilinear V π q b)
    (h : ∀ x, Tate.extend (Line.diagonal B (padicValSubring p)) (V x) =
      U (Tate.extend (Line.diagonal B (padicValSubring p)) x)) :
    (∑ g, Tensor.chi p g * superTrace (Tensor.onRows e g) π hq.le ha U ((relation none).pad V)) =
      ∑ g, Tensor.chi p g * nuclearTrace ((Shell.P p A none).comp
        (common (Tensor.onRows e g) π hq.le ha (fun _ => U))) := by
  simp only [Tensor.chi,div_mul_eq_mul_div,← Finset.sum_div]
  exact super_projected e hd hq ha hu hv h

end Fruit.Rank.Facial
end
end

/- RankDimension -/
section
section
open Dwork Finset Fruit.Fiber Fruit.Silent.Tate
open scoped Classical
noncomputable section
namespace Fruit.Rank.Facial

variable {p : ℕ} [Fact p.Prime] {A J E : Type} [LinearOrder A] [Fintype A] [Fintype J]

def height (x : (Finset A × E) × (J →₀ ℕ)) := x.1.1.card + x.2.degree

/- Select the two gradings independently. The differential has
bidegree zero in total height and minus one in chain degree. -/
def face (p : ℕ) [Fact p.Prime] (A J : Type) (h l : ℕ) : CubeOp p A J J :=
  (Shell.layer p height h).comp (Shell.layer p (fun z => z.1.1.card) l)

lemma layer_basis (f : E × (J →₀ ℕ) → ℕ) (h : ℕ) (e : E) (m : J →₀ ℕ) :
    Shell.layer p f h (basis p e m) =
      if f (e,m) = h then basis p e m else 0 :=
  Shell.layer_point f h (e,m)

lemma face_basis (h l : ℕ) (s : Finset A) (e : A → J) (m : J →₀ ℕ) :
    face p A J h l (basis p (s,e) m) =
      if s.card = l ∧ s.card + m.degree = h then basis p (s,e) m else 0 := by
  rw [face,ContinuousLinearMap.comp_apply,layer_basis]
  by_cases hs : s.card = l
  · rw [ite_eq_left hs,layer_basis,height]
    simp only [hs,true_and]
  · rw [ite_eq_right hs,map_zero,ite_eq_right (fun hm => hs hm.1)]

lemma get_face (h l : ℕ) (s : Finset A) (x : Total p A J) :
    get s (face p A J h l x) = if s.card = l then
      Shell.layer p (fun z => s.card + z.2.degree) h (get s x) else 0 := by
  let S : Shell.Space p A J →L[ℂ_[p]] Shell.Space p A J :=
    if s.card = l then Shell.layer p (fun z => s.card + z.2.degree) h else 0
  have he : (get s).comp (face p A J h l) = S.comp (get s) := by
    apply ext_basis
    rintro ⟨t,e⟩ m
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,face_basis,← put_basis]
    by_cases ht : s = t
    · subst t
      rw [get_put]
      by_cases hs : s.card = l
      · simp only [hs,true_and,S,ite_true,layer_basis]
        split <;> simp only [get_put,map_zero]
      · simp [S,hs]
    split <;> simp only [get_put_ne ht,map_zero]
  have he' : get s (face p A J h l x) = S (get s x) := DFunLike.congr_fun he x
  rw [he']
  by_cases hs : s.card = l <;> simp [S,hs]

lemma shift_layer (h : ℕ) {s : Finset A} {i : A} (hi : i ∉ s) (x : Shell.Space p A J) :
    Shell.insertOp p i (Shell.layer p (fun z => (insert i s).card + z.2.degree) h x) =
      Shell.layer p (fun z => s.card + z.2.degree) h (Shell.insertOp p i x) := by
  have he : (Shell.insertOp p i).comp
      (Shell.layer p (fun z => (insert i s).card + z.2.degree) h) =
        (Shell.layer p (fun z => s.card + z.2.degree) h).comp
          (Shell.insertOp p (J := J) i) := by
    apply ext_basis
    intro e m
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,layer_basis,
      Shell.insert_basis,map_sum,card_insert_of_notMem hi]
    have hh (j : J) : s.card + (m + Finsupp.single j 1).degree = s.card+1+m.degree := by
      rw [map_add,Finsupp.degree_single]
      omega
    simp only [layer_basis,hh]
    split <;> simp [Shell.insert_basis]
  exact DFunLike.congr_fun he x

theorem boundary_face (h l : ℕ) (x : Total p A J) :
    boundary p A J (face p A J h (l+1) x) = face p A J h l (boundary p A J x) := by
  apply ext
  intro s
  rw [get_face,get_boundary,get_boundary]
  by_cases hs : s.card = l
  · rw [ite_eq_left hs,map_sum]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ s
    · rw [ite_eq_left hi,ite_eq_left hi,map_zero]
    rw [ite_eq_right hi,ite_eq_right hi,get_face,ite_eq_left (by rw [card_insert_of_notMem hi,hs]),
      map_smul,shift_layer h hi]
  rw [ite_eq_right hs]
  apply sum_eq_zero
  intro i _
  split
  · rfl
  · rename_i hi
    rw [get_face,ite_eq_right (by rw [card_insert_of_notMem hi]; omega),map_zero,smul_zero]

lemma face_start (h : ℕ) (x : Total p A J) :
    face p A J h 0 x = put ∅ (Shell.layer p Shell.degree h (get ∅ x)) := by
  apply ext
  intro s
  rw [get_face]
  by_cases hs : s = ∅
  · subst s
    rw [card_empty,ite_eq_left rfl,get_put]
    simp only [zero_add] <;> rfl
  rw [ite_eq_right (mt card_eq_zero.mp hs),get_put_ne hs]

lemma face_above (h l : ℕ) (x : Total p A J) :
    get ∅ (face p A J h (l+1) x) = 0 := by
  rw [get_face,card_empty,ite_eq_right (Nat.succ_ne_zero _).symm]

lemma cut_face (h l : ℕ) (x : Total p A J) :
    truncProj (cutoff A J h) (face p A J h l x) = face p A J h l x := by
  have he : (truncProj (cutoff A J h)).comp (face p A J h l) = face p A J h l := by
    apply ext_basis
    rintro ⟨s,e⟩ m
    rw [ContinuousLinearMap.comp_apply,face_basis]
    split
    · rename_i hh
      simp only [trunc_basis,cutoff,limit_mem,ite_eq_left hh.2.le]
    · rw [map_zero]
  exact DFunLike.congr_fun he x

lemma face_cut (h l : ℕ) (x : Total p A J) :
    face p A J h l (truncProj (cutoff A J h) x) = face p A J h l x := by
  have he : (face p A J h l).comp (truncProj (cutoff A J h)) = face p A J h l := by
    apply ext_basis
    rintro ⟨s,e⟩ m
    simp only [ContinuousLinearMap.comp_apply,trunc_basis,cutoff,limit_mem]
    split
    · rfl
    · rename_i hn
      rw [map_zero,face_basis,ite_eq_right (fun hh => hn hh.2.le)]
  exact DFunLike.congr_fun he x

end Fruit.Rank.Facial
end
end

section
open Dwork Finset Module Fruit.Fiber Fruit.Silent.Tate
open Fruit.Word.Slots (Relation relationAction relation_single)
open scoped Classical
noncomputable section
namespace Fruit.Rank.Facial

variable {p : ℕ} [Fact p.Prime] {A B : Type} [LinearOrder A] [Fintype A]
  [Fintype B] {d k h l : ℕ}

def vector (p : ℕ) [Fact p.Prime] (z : Relation A B h l) : Total p A (Option B) :=
  basis p (z.s,z.letter) z.v

def place (p : ℕ) [Fact p.Prime] (A B : Type) [Fintype A] [Fintype B] (h l : ℕ) :
    (Relation A B h l → ℂ_[p]) →ₗ[ℂ_[p]] Total p A (Option B) where
  toFun f := ∑ z, f z • vector p z
  map_add' x y := by simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' r x := by simp only [Pi.smul_apply,smul_smul,Finset.smul_sum,
    RingHom.id_apply,smul_eq_mul]

lemma place_apply (f : Relation A B h l → ℂ_[p]) :
    place p A B h l f = ∑ z, f z • vector p z := rfl

lemma place_single (z : Relation A B h l) :
    place p A B h l (Pi.single z 1) = vector p z := by
  rw [place_apply,sum_eq_single z]
  · rw [Pi.single_eq_same,one_smul]
  · intro t _ ht
    rw [Pi.single_eq_of_ne ht,zero_smul]
  · simp

lemma place_coord (f : Relation A B h l → ℂ_[p]) (z : Relation A B h l) :
    place p A B h l f ((z.s,z.letter),z.v) = f z := by
  rw [place_apply,WeightedC0.sum_apply,sum_eq_single z]
  · simp [vector,WeightedC0.smul_apply,basis_apply]
  · intro t _ ht
    have hn : ¬((z.s,z.letter) = (t.s,t.letter) ∧ z.v = t.v) := by
      rintro ⟨he,hv⟩
      exact ht (Relation.ext (Prod.mk.inj he).1 (Prod.mk.inj he).2 hv).symm
    rw [WeightedC0.smul_apply,vector,basis_apply,ite_eq_right hn,mul_zero]
  · simp

theorem place_inj : Function.Injective (place p A B h l) := by
  intro f g he
  funext z
  rw [← place_coord f,← place_coord g,he]

lemma face_place (f : Relation A B h l → ℂ_[p]) :
    face p A _ h l (place p A B h l f) = place p A B h l f := by
  rw [place_apply,map_sum]
  apply sum_congr rfl
  intro z _
  rw [map_smul,vector,face_basis,ite_eq_left ⟨z.size,by rw [z.size,z.height]⟩]

lemma mask_basis (s : Finset A) (e : A → Option B) (m : Option B →₀ ℕ) :
    mask p A none (basis p (s,e) m) = basis p (s,Ordered.fill none s e) m := by
  rw [← put_basis,mask,signed_one,Tensor.relabel_basis,put_basis]

lemma mask_vector (z : Relation A B h l) :
    mask p A none (vector p z) = vector p z := by
  have hv : Ordered.fill none z.s z.letter = z.letter := by
    funext i
    by_cases hi : i ∈ z.s
    · simp [Ordered.fill,hi,z.forced i hi]
    · simp [Ordered.fill,hi]
  rw [vector,mask_basis,hv]

variable (e : A ≃ Fin d ⊕ Fin k)

lemma mark_vector (z : Relation A B h l) :
    marked p e none (vector p z) =
      place p A B h l ((relationAction ℂ_[p] e B h l).project (Pi.single z 1)) := by
  rw [marked,ContinuousLinearMap.comp_apply,mask_vector,projector,Nuclear.average_apply,
    Word.Slots.Signed.project_apply,map_smul,map_sum]
  congr 1
  apply sum_congr rfl
  intro g _
  rw [relation_single,map_smul,place_single,characterAction,ContinuousLinearMap.smul_apply,
    Silent.Tate.action,vector,← put_basis,signed_put,reorder_basis,put_basis,smul_smul]
  rfl

lemma mark_place (f : Relation A B h l → ℂ_[p]) :
    marked p e none (place p A B h l f) =
      place p A B h l ((relationAction ℂ_[p] e B h l).project f) := by
  have hh : f = ∑ z, f z • (Pi.single z 1 : Relation A B h l → ℂ_[p]) := by
    funext z
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul,mul_ite]
  conv_lhs => rw [place_apply,map_sum]
  conv_rhs => rw [hh,map_sum,map_sum]
  apply sum_congr rfl
  intro z _
  rw [map_smul,mark_vector,map_smul,map_smul]

def cell (p : ℕ) [Fact p.Prime] (e : A ≃ Fin d ⊕ Fin k) (B : Type) [Fintype B] (h l : ℕ) :
    Submodule ℂ_[p] (Total p A (Option B)) :=
  (relationAction ℂ_[p] e B h l).component.map (place p A B h l)

theorem cell_rank (p : ℕ) [Fact p.Prime] (e : A ≃ Fin d ⊕ Fin k) (B : Type)
    [Fintype B] (h l : ℕ) :
    finrank ℂ_[p] (cell p e B h l) =
      finrank ℂ_[p] (relationAction ℂ_[p] e B h l).component :=
  (Submodule.equivMapOfInjective (place p A B h l) place_inj
    (relationAction ℂ_[p] e B h l).component).symm.finrank_eq

lemma cell_finite (p : ℕ) [Fact p.Prime] (e : A ≃ Fin d ⊕ Fin k)
    (B : Type) [Fintype B] (h l : ℕ) : Module.Finite ℂ_[p] (cell p e B h l) := by
  exact Module.Finite.equiv (Submodule.equivMapOfInjective (place p A B h l) place_inj
    (relationAction ℂ_[p] e B h l).component)

lemma cell_top (p : ℕ) [Fact p.Prime] (e : A ≃ Fin d ⊕ Fin k) (B : Type)
    [Fintype B] (h : ℕ) : cell p e B h (d+2) = ⊥ := by
  rw [cell,← Word.Slots.Signed.project_range,Word.Slots.relation_top ℂ_[p] e B h (d+2) (by omega),
    LinearMap.range_zero,Submodule.map_bot]

lemma mark_basis_mem (h l : ℕ) (s : Finset A) (w : A → Option B) (m : Option B →₀ ℕ) :
    marked p e none (face p A _ h l (basis p (s,w) m)) ∈ cell p e B h l := by
  rw [face_basis]
  split
  · rename_i hh
    let z : Relation A B h l :=
      ⟨s,Ordered.fill none s w,m,hh.1,fun _ hi => by simp [Ordered.fill,hi],by rw [← hh.1]; exact hh.2⟩
    have he : mask p A (none : Option B) (basis p (s,w) m) = vector p z := mask_basis s w m
    have hz : marked p e none (basis p (s,w) m) = marked p e none (vector p z) := by
      rw [marked,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,he,mask_vector]
    rw [hz,mark_vector]
    exact ⟨_,(relationAction ℂ_[p] e B h l).project_mem _,rfl⟩
  · rw [map_zero]
    exact zero_mem _

lemma mark_mem (h l : ℕ) (x : Total p A (Option B)) :
    marked p e none (face p A _ h l x) ∈ cell p e B h l := by
  let t := cutoff A (Option B) h
  have he : truncProj t x = ∑ i ∈ t, x i • basis p i.1 i.2 := by
    apply WeightedC0.ext
    rintro ⟨z,u⟩
    rw [truncProj_apply,WeightedC0.sum_apply]
    have hz (i) (hi : i ≠ (z,u)) : (x i • basis p i.1 i.2) (z,u) = 0 := by
      obtain ⟨w,v⟩ := i
      have hn : ¬(z = w ∧ u = v) := fun hh => hi (Prod.ext hh.1 hh.2).symm
      rw [WeightedC0.smul_apply,basis_apply,ite_eq_right hn,mul_zero]
    by_cases hi : (z,u) ∈ t
    · rw [sum_eq_single_of_mem _ hi (fun i _ hn => hz i hn)]
      simp [hi,WeightedC0.smul_apply,basis_apply]
    rw [ite_eq_right hi]
    exact (sum_eq_zero (fun i hm => hz i (by rintro rfl; exact hi hm))).symm
  rw [← face_cut h l x,show cutoff A (Option B) h = t from rfl,he,map_sum,map_sum]
  apply Submodule.sum_mem
  rintro ⟨⟨s,w⟩,m⟩ _
  rw [map_smul,map_smul]
  exact Submodule.smul_mem _ _ (mark_basis_mem e h l s w m)

theorem mem_cell (h l : ℕ) (x : Total p A (Option B)) :
    x ∈ cell p e B h l ↔ face p A _ h l x = x ∧ marked p e none x = x := by
  constructor
  · rintro ⟨f,hf,rfl⟩
    refine ⟨face_place f,?_⟩
    rw [mark_place,(relationAction ℂ_[p] e B h l).project_fix hf]
  · rintro ⟨hf,hm⟩
    have hz := mark_mem e h l x
    rwa [hf,hm] at hz

end Fruit.Rank.Facial
end
end

section
open Dwork Finset Module Fruit.Fiber Fruit.Silent.Tate
open scoped Classical
noncomputable section
namespace Fruit.Rank.Facial

variable {p : ℕ} [Fact p.Prime] {A B J : Type} [Fintype A] [LinearOrder A]
  [Fintype B] [Fintype J] {d k r h l : ℕ}

abbrev rowAverage (p : ℕ) [Fact p.Prime] (e : A ≃ Fin d ⊕ Fin k) (J : Type) :
    Operator p (A → J) J :=
  Word.Column.rowMean e p J

abbrev saturated (p : ℕ) [Fact p.Prime] (e : A ≃ Fin d ⊕ Fin k) (B : Type) [Fintype B] (h : ℕ) :
    Submodule ℂ_[p] (Shell.Space p A (Option B)) :=
  Word.Column.shellImage e p B h

variable (e : A ≃ Fin d ⊕ Fin k)

theorem shell_average (c : J) :
    (Shell.P p A c).comp (rowAverage p e J) =
      Nuclear.average (fun g => markSign p d k g • shellAction p c (markedAction e g)) := by
  apply ContinuousLinearMap.ext
  intro x
  rw [ContinuousLinearMap.comp_apply,rowAverage,Word.Column.rowMean,Nuclear.average_apply,map_smul,map_sum,
    Nuclear.average_apply]
  congr 1
  apply sum_congr rfl
  intro g _
  rw [ContinuousLinearMap.smul_apply,map_smul,ContinuousLinearMap.smul_apply]
  rfl

theorem quotient_range (p : ℕ) [Fact p.Prime] (e : A ≃ Fin d ⊕ Fin k)
    (B : Type) [Fintype B] (h : ℕ) :
    LinearMap.range (characterQuotient (markedAction e) (markSign p d k) h B) =
      saturated p e B h :=
  characterQuotient_range (markedAction e) (markSign p d k) h B

lemma mark_empty (c : J) (x : Shell.Space p A J) :
    marked p e c (put ∅ x) = put ∅ (rowAverage p e J x) := by
  have hm : mask p A c (put ∅ x) = put ∅ x := by
    have hi : Tensor.relabel p J (Ordered.fill c (∅ : Finset A)) =
        (1 : Operator p (A → J) J) := by
      apply ext_basis
      intro w m
      rw [Tensor.relabel_basis]
      have he : Ordered.fill c (∅ : Finset A) w = w := by funext i; simp [Ordered.fill]
      rw [he]
      rfl
    rw [mask,signed_one,hi]
    rfl
  rw [marked,ContinuousLinearMap.comp_apply,hm,projector,Nuclear.average_apply,
    rowAverage,Word.Column.rowMean,Nuclear.average_apply,map_smul,map_sum]
  congr 1
  apply sum_congr rfl
  intro g _
  rw [characterAction,ContinuousLinearMap.smul_apply,Silent.Tate.action,signed_put,
    ContinuousLinearMap.smul_apply,map_smul]
  simp [twist,Digits.send,markSign,markedAction,Word.Slots.char,Word.Slots.perm]

lemma ground_image (h : ℕ) :
    (cell p e B h 0).map (ground p A none).toLinearMap =
      (saturated p e B h).map (put (∅ : Finset A)).toLinearMap := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨hf,hm⟩ := (mem_cell e h 0 x).mp hx
    refine ⟨_,⟨get ∅ x,rfl⟩,?_⟩
    change put ∅ (Shell.P p A none (rowAverage p e (Option B)
      (Shell.layer p Shell.degree h (get ∅ x)))) = ground p A none x
    have he : marked p e none (face p A _ h 0 x) = x := by rw [hf,hm]
    rw [face_start,mark_empty] at he
    conv_rhs => rw [← he,ground_apply,get_put]
  · rintro _ ⟨_,⟨z,rfl⟩,rfl⟩
    refine ⟨_,mark_mem e h 0 (put ∅ z),?_⟩
    change ground p A none (marked p e none (face p A _ h 0 (put ∅ z))) =
      put ∅ (Shell.P p A none (rowAverage p e (Option B) (Shell.layer p Shell.degree h z)))
    rw [face_start,get_put,mark_empty,ground_apply,get_put]

def groundEquiv (p : ℕ) [Fact p.Prime] (e : A ≃ Fin d ⊕ Fin k)
    (B : Type) [Fintype B] (h : ℕ) :
    ((cell p e B h 0).map (ground p A none).toLinearMap) ≃ₗ[ℂ_[p]]
      (saturated p e B h) := by
  have hi : Function.Injective
      (put (∅ : Finset A) : Shell.Space p A (Option B) →L[ℂ_[p]] Total p A (Option B)) := by
    intro x y he
    rw [← get_put (∅ : Finset A) x,he,get_put]
  rw [ground_image]
  exact (Submodule.equivMapOfInjective (put (∅ : Finset A)).toLinearMap hi
    (saturated p e B h)).symm

theorem saturated_finite (p : ℕ) [Fact p.Prime] (e : A ≃ Fin d ⊕ Fin k)
    (B : Type) [Fintype B] (h : ℕ) : Module.Finite ℂ_[p] (saturated p e B h) := by
  letI := cell_finite p e B h 0
  exact Module.Finite.equiv (groundEquiv p e B h)

lemma ground_rank (h : ℕ) :
    finrank ℂ_[p] ((cell p e B h 0).map (ground p A none).toLinearMap) =
      finrank ℂ_[p] (saturated p e B h) :=
  (groundEquiv p e B h).finrank_eq

def out (p : ℕ) [Fact p.Prime] (A B : Type) [Fintype A] [LinearOrder A] [Fintype B] :
    ℕ → CubeOp p A (Option B) (Option B)
  | 0 => ground p A none
  | _+1 => boundary p A (Option B)

lemma out_zero {x : Total p A (Option B)} (hx : x ∈ cell p e B h l) :
    out p A B l x = 0 ↔ boundary p A _ x = 0 ∧ ground p A none x = 0 := by
  have hf := ((mem_cell e h l x).mp hx).1
  cases l with
  | zero =>
    have he : boundary p A _ x = 0 := by rw [← hf,face_start,boundary_ground]
    rw [out,and_iff_right he]
  | succ i =>
    have he : ground p A none x = 0 := by
      rw [← hf,ground_apply,face_above,map_zero,map_zero]
    rw [out,and_iff_left he]

theorem cell_exact (hd : d < Fintype.card B) (h l : ℕ) :
    cell p e B h l ⊓ LinearMap.ker (out p A B l).toLinearMap =
      (cell p e B h (l+1)).map (boundary p A (Option B)).toLinearMap := by
  apply le_antisymm
  · rintro x ⟨hx,he⟩
    obtain ⟨hf,hm⟩ := (mem_cell e h l x).mp hx
    obtain ⟨hdx,hgx⟩ := (out_zero e hx).mp (LinearMap.mem_ker.mp he)
    obtain ⟨y,hy⟩ := truncated_exact e hd h x hdx
    have ht : truncProj (cutoff A (Option B) h) x = x := by rw [← hf,cut_face]
    rw [ht,remainder_apply,hgx,sub_zero,hm] at hy
    refine ⟨_,mark_mem e h (l+1) y,?_⟩
    change boundary p A _ (marked p e none (face p A _ h (l+1) y)) = x
    rw [marked_chain,boundary_face,hy,hf,hm]
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨hf,hm⟩ := (mem_cell e h (l+1) y).mp hy
    have hz : boundary p A _ y ∈ cell p e B h l := by
      apply (mem_cell e h l _).mpr
      constructor
      · rw [← boundary_face,hf]
      · rw [← marked_chain,hm]
    exact ⟨hz,LinearMap.mem_ker.mpr ((out_zero e hz).mpr ⟨square y,ground_zero none y⟩)⟩

lemma image_nullity {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (S : Submodule K V) [Module.Finite K S] (f : Module.End K V) :
    finrank K S = finrank K (S.map f) + finrank K ↥(S ⊓ LinearMap.ker f : Submodule K V) := by
  let F := f.comp S.subtype
  have hr : LinearMap.range F = S.map f := by
    unfold F
    rw [LinearMap.range_comp,Submodule.range_subtype]
  have hk : (LinearMap.ker F).map S.subtype = S ⊓ LinearMap.ker f := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z.property,hz⟩
    · rintro ⟨hx,hz⟩
      exact ⟨⟨x,hx⟩,hz,rfl⟩
  rw [← hr,← hk,Submodule.finrank_map_subtype_eq,F.finrank_range_add_finrank_ker]

lemma cancel_adjacent (f : ℕ → ℤ) (L : ℕ) :
    (∑ i ∈ range L, (-1 : ℤ)^i * (f i + f (i+1))) = f 0 - (-1 : ℤ)^L * f L := by
  induction L with
  | zero => simp
  | succ L ih => rw [sum_range_succ,ih,pow_succ]; ring

theorem saturated_euler (p : ℕ) [Fact p.Prime] (e : A ≃ Fin d ⊕ Fin k)
    (B : Type) [Fintype B] (hd : d < Fintype.card B) (h : ℕ) :
    (finrank ℂ_[p] (saturated p e B h) : ℤ) =
      ∑ l ∈ range (d+2), (-1 : ℤ)^l *
        finrank ℂ_[p] (Word.Slots.relationAction ℂ_[p] e B h l).component := by
  let f := fun i => (finrank ℂ_[p] ((cell p e B h i).map (out p A B i).toLinearMap) : ℤ)
  have hi (i : ℕ) : (finrank ℂ_[p] (Word.Slots.relationAction ℂ_[p] e B h i).component : ℤ) =
      f i + f (i+1) := by
    letI := cell_finite p e B h i
    rw [← cell_rank p e B h i,image_nullity (cell p e B h i) (out p A B i).toLinearMap,
      cell_exact (p := p) e hd h i,Nat.cast_add] <;> rfl
  have hz : f (d+2) = 0 := by
    have he : (cell p e B h (d+2)).map (out p A B (d+2)).toLinearMap = ⊥ := by
      rw [cell_top p e B h,Submodule.map_bot]
    exact (congrArg (fun S : Submodule ℂ_[p] (Total p A (Option B)) =>
      (finrank ℂ_[p] S : ℤ)) he).trans (by simp)
  simp_rw [hi]
  rw [cancel_adjacent,hz,mul_zero,sub_zero]
  exact congrArg (fun i : ℕ => (i : ℤ)) (ground_rank (p := p) (B := B) e h).symm

theorem saturated_dimension (p : ℕ) [Fact p.Prime] (e : A ≃ Fin d ⊕ Fin (r-d))
    (B : Type) [Fintype B] (hd : d < Fintype.card B) (h : ℕ) :
    (finrank ℂ_[p] (saturated p e B h) : ℤ) =
      layerTerm r (Fintype.card B) d 0 h 0 := by
  rw [saturated_euler p e B hd,Word.Slots.relation_euler ℂ_[p] e B]

theorem quotient_dimension (p : ℕ) [Fact p.Prime] (e : A ≃ Fin d ⊕ Fin (r-d))
    (B : Type) [Fintype B] (hd : d < Fintype.card B) (h : ℕ) :
    (finrank ℂ_[p] (LinearMap.range
      (characterQuotient (markedAction e) (markSign p d (r-d)) h B)) : ℤ) =
        layerTerm r (Fintype.card B) d 0 h 0 := by
  rw [quotient_range,saturated_dimension (r := r) p e B hd]

theorem word_ground (p : ℕ) [Fact p.Prime] (e : A ≃ Fin d ⊕ Fin (r-d))
    (B J : Type) [Fintype B] (hd : d < Fintype.card B) (h : ℕ) :
    Word.Column.GroundRank e J ℂ_[p] B h :=
  Word.Column.ground_of_shell e J p (saturated_dimension (r := r) p e B hd h)

end Fruit.Rank.Facial
end
end
end
