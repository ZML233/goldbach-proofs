import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Conjectures.BenGreen.BinaryStepCount.Pack007

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/FlatteningContraction.lean
section
open scoped BigOperators Topology
open Matrix Filter WithLp
namespace Green17.Flattening
variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

noncomputable def hsNorm (A : Matrix I J ℝ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, A i j ^ 2)

theorem hsNorm_nonneg (A : Matrix I J ℝ) : 0 ≤ hsNorm A := Real.sqrt_nonneg _

theorem hsNorm_sq (A : Matrix I J ℝ) : hsNorm A ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

section
open scoped Matrix.Norms.Frobenius in
theorem hsNorm_eq_frobenius (A : Matrix I J ℝ) : hsNorm A = ‖A‖ := by
  simp only [hsNorm, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow,
    Real.rpow_two, Real.norm_eq_abs, sq_abs]
end

open scoped Matrix.Norms.L2Operator

theorem hsNorm_contraction_le [DecidableEq J] (A : Matrix I J ℝ) (B : Matrix K J ℝ) :
    hsNorm (A * Bᵀ) ≤ ‖A‖ * hsNorm B := by
  have hvec (k : K) :
      ‖toLp 2 (fun i : I => (A * Bᵀ) i k)‖ ≤ ‖A‖ * ‖toLp 2 (fun j : J => B k j)‖ := by
    have hv : (fun i : I => (A * Bᵀ) i k) = A *ᵥ (fun j : J => B k j) := by
      funext i
      rfl
    rw [hv]
    exact A.l2_opNorm_mulVec (toLp 2 (fun j : J => B k j))
  have hsq (k : K) :
      (∑ i, (A * Bᵀ) i k ^ 2) ≤ ‖A‖ ^ 2 * ∑ j, B k j ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (hvec k) 2
    rw [mul_pow] at h
    simpa only [PiLp.norm_sq_eq_of_L2, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs] using h
  have hs : hsNorm (A * Bᵀ) ^ 2 ≤ (‖A‖ * hsNorm B) ^ 2 := by
    rw [hsNorm_sq, mul_pow, hsNorm_sq, Finset.mul_sum, Finset.sum_comm]
    exact Finset.sum_le_sum (fun k _ => hsq k)
  nlinarith [hsNorm_nonneg (A * Bᵀ), mul_nonneg (norm_nonneg A) (hsNorm_nonneg B)]

theorem tendsto_contraction_of_bound {S : Type*} {l : Filter S}
    {I J K : S → Type*} [∀ s, Fintype (I s)] [∀ s, Fintype (J s)] [∀ s, Fintype (K s)]
    [∀ s, DecidableEq (J s)]
    {A : (s : S) → Matrix (I s) (J s) ℝ} {B : (s : S) → Matrix (K s) (J s) ℝ}
    {C : ℝ} (ha : Tendsto (fun s => ‖A s‖) l (𝓝 0))
    (hb : ∀ᶠ s in l, hsNorm (B s) ≤ C) :
    Tendsto (fun s => hsNorm (A s * (B s)ᵀ)) l (𝓝 0) := by
  refine squeeze_zero' (Filter.Eventually.of_forall fun s => hsNorm_nonneg _) ?_
    (by simpa only [zero_mul] using ha.mul tendsto_const_nhds (b := C))
  filter_upwards [hb] with s hs
  exact (hsNorm_contraction_le (A s) (B s)).trans (mul_le_mul_of_nonneg_left hs (norm_nonneg _))

end Green17.Flattening
end

-- Green17/OrderedWickBlock.lean
section
open scoped BigOperators
namespace Green17.SymmetricChaos
open HermiteProduct WickContraction
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def mkMulti {d : ℕ} (a : ι → ℕ) (h : degree a = d) : Multi ι d :=
  ⟨a, (mem_image_multiplicity_iff a).mpr h⟩

def addMulti {p q : ℕ} (a : Multi ι p) (b : Multi ι q) : Multi ι (p+q) :=
  mkMulti (a.val + b.val) (by
    simp only [degree, Pi.add_apply, Finset.sum_add_distrib, profile_total a, profile_total b])

abbrev WordBlock (p q r : ℕ) :=
  Multi ι p × Multi ι q × Multi ι r

abbrev ProfileBlock (p q r : ℕ) :=
  Σ a : Multi ι (p+r), Σ b : Multi ι (q+r), {k : Pattern a.val b.val // order k = r}

omit [DecidableEq ι] in
theorem degree_sub_add {a b : ι → ℕ} (h : ∀ i, b i ≤ a i) :
    degree (a-b) + degree b = degree a := by
  unfold degree
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (h i))

def blockForward {p q r : ℕ} : WordBlock (ι := ι) p q r → ProfileBlock (ι := ι) p q r :=
  fun ⟨u,v,c⟩ =>
    ⟨addMulti u c, addMulti v c,
      ⟨fun i => ⟨c.val i, Nat.lt_succ_iff.mpr (le_min (Nat.le_add_left ..) (Nat.le_add_left ..))⟩,
        profile_total c⟩⟩

def blockBackward {p q r : ℕ} : ProfileBlock (ι := ι) p q r → WordBlock (ι := ι) p q r :=
  fun ⟨a,b,k⟩ =>
    let c : ι → ℕ := fun i => (k.val i).val
    have hk : degree c = r := k.property
    (mkMulti (a.val-c) (by
      have h := degree_sub_add (a := a.val) (b := c) fun i => (pointwise_bound k.val i).1
      have ha : degree a.val = p+r := profile_total a
      omega),
    mkMulti (b.val-c) (by
      have h := degree_sub_add (a := b.val) (b := c) fun i => (pointwise_bound k.val i).2
      have hb : degree b.val = q+r := profile_total b
      omega),
    mkMulti c hk)

theorem blockLeft {p q r : ℕ} (x : WordBlock (ι := ι) p q r) :
    blockBackward (blockForward x) = x := by
  rcases x with ⟨u,v,c⟩
  apply Prod.ext
  · apply Subtype.ext
    funext i
    exact Nat.add_sub_cancel _ _
  · apply Prod.ext
    · apply Subtype.ext
      funext i
      exact Nat.add_sub_cancel _ _
    · rfl

theorem profileBlock_ext {p q r : ℕ}
    {a a' : Multi ι (p+r)} {b b' : Multi ι (q+r)}
    (ha : a = a') (hb : b = b')
    {k : {k : Pattern a.val b.val // order k = r}}
    {k' : {k : Pattern a'.val b'.val // order k = r}}
    (hk : ∀ i, (k.val i).val = (k'.val i).val) :
    (⟨a,b,k⟩ : ProfileBlock (ι := ι) p q r) = ⟨a',b',k'⟩ := by
  subst a'
  subst b'
  have h : k = k' := Subtype.ext (funext fun i => Fin.ext (hk i))
  subst k'
  rfl

theorem blockRight {p q r : ℕ} (x : ProfileBlock (ι := ι) p q r) :
    blockForward (blockBackward x) = x := by
  rcases x with ⟨a,b,k⟩
  have ha : addMulti (blockBackward (⟨a,b,k⟩ : ProfileBlock (ι := ι) p q r)).1
        (blockBackward (⟨a,b,k⟩ : ProfileBlock (ι := ι) p q r)).2.2 = a := by
    apply Subtype.ext
    funext i
    exact Nat.sub_add_cancel (pointwise_bound k.val i).1
  have hb : addMulti (blockBackward (⟨a,b,k⟩ : ProfileBlock (ι := ι) p q r)).2.1
        (blockBackward (⟨a,b,k⟩ : ProfileBlock (ι := ι) p q r)).2.2 = b := by
    apply Subtype.ext
    funext i
    exact Nat.sub_add_cancel (pointwise_bound k.val i).2
  apply profileBlock_ext ha hb
  intro i
  rfl

def blockEquiv {p q r : ℕ} : WordBlock (ι := ι) p q r ≃ ProfileBlock (ι := ι) p q r :=
  ⟨blockForward, blockBackward, blockLeft, blockRight⟩

noncomputable def contract {p q r : ℕ}
    (A : (Fin (p+r) → ι) → ℝ) (B : (Fin (q+r) → ι) → ℝ) (z : Fin (p+q) → ι) : ℝ :=
  ∑ w : Fin r → ι,
    A (appendWord (appendWordEquiv.symm z).1 w) * B (appendWord (appendWordEquiv.symm z).2 w)

noncomputable def slotFactor (p q r : ℕ) : ℝ :=
  ((p+r).choose r : ℝ) * ((q+r).choose r : ℝ) * (r.factorial : ℝ)

noncomputable def wickBlock {p q r : ℕ}
    (A : (Fin (p+r) → ι) → ℝ) (B : (Fin (q+r) → ι) → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ y : ProfileBlock (ι := ι) p q r,
    amplitude A y.1 * amplitude B y.2.1 * (ways y.2.2.val : ℝ) * raw (residual y.2.2.val) x

theorem contraction_chaos_words {p q r : ℕ}
    (A : (Fin (p+r) → ι) → ℝ) (B : (Fin (q+r) → ι) → ℝ) (x : ι → ℝ) :
    chaos (contract A B) x = ∑ u : Fin p → ι, ∑ v : Fin q → ι, ∑ w : Fin r → ι,
      A (appendWord u w) * B (appendWord v w) * raw (multiplicity u + multiplicity v) x := by
  unfold chaos
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (appendWordEquiv (ι := ι) (d := p) (e := q)).symm
  intro z
  obtain ⟨⟨u,v⟩, rfl⟩ := (appendWordEquiv (ι := ι) (d := p) (e := q)).surjective z
  simp only [contract, Equiv.symm_apply_apply, Finset.sum_mul]
  have he : appendWordEquiv (u,v) = appendWord u v := rfl
  rw [he, multiplicity_appendWord]

theorem profile_append {p r : ℕ} (u : Fin p → ι) (w : Fin r → ι) :
    profile (appendWord u w) = addMulti (profile u) (profile w) := by
  apply Subtype.ext
  exact multiplicity_appendWord u w

theorem symmetric_append_rep {p r : ℕ} {A : (Fin (p+r) → ι) → ℝ} (hA : Symmetric A)
    {a : Multi ι p} {c : Multi ι r} (u : {u // profile u = a}) (w : {w // profile w = c}) :
    A (appendWord u.val w.val) = A (representative (addMulti a c)).val := by
  apply symmetric_eq_of_profile_eq hA
  rw [profile_append, u.property, w.property, (representative _).property]

theorem contraction_chaos_profiles {p q r : ℕ}
    {A : (Fin (p+r) → ι) → ℝ} {B : (Fin (q+r) → ι) → ℝ}
    (hA : Symmetric A) (hB : Symmetric B) (x : ι → ℝ) :
    chaos (contract A B) x = ∑ y : WordBlock (ι := ι) p q r,
      (copies y.1 : ℝ) * (copies y.2.1 : ℝ) * (copies y.2.2 : ℝ) *
        A (representative (addMulti y.1 y.2.2)).val *
        B (representative (addMulti y.2.1 y.2.2)).val * raw (y.1.val+y.2.1.val) x := by
  rw [contraction_chaos_words, sum_profile, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Fintype.sum_prod_type]
  trans ∑ u : {u // profile u = a}, ∑ b : Multi ι q, ∑ v : {v // profile v = b},
      ∑ c : Multi ι r, ∑ w : {w // profile w = c},
      A (appendWord u.val w.val) * B (appendWord v.val w.val) *
        raw (multiplicity u.val + multiplicity v.val) x
  · refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [sum_profile]
    refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun v _ => ?_))
    apply sum_profile
  · simp_rw [symmetric_append_rep hA, symmetric_append_rep hB]
    have hu : ∀ (u : {u // profile u = a}), multiplicity u.val = a.val :=
      fun u => congrArg Subtype.val u.property
    have hv : ∀ (b : Multi ι q) (v : {v // profile v = b}), multiplicity v.val = b.val :=
      fun _ v => congrArg Subtype.val v.property
    simp only [hu, hv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (copies a : ℝ) * _ = _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    change (copies a : ℝ) * ((copies b : ℝ) * _) = _
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    change (copies a : ℝ) * ((copies b : ℝ) * ((copies c : ℝ) * _)) = _
    ring

theorem contraction_block_count_add {p q r : ℕ}
    (a : Multi ι (p+r)) (b : Multi ι (q+r)) (c : Multi ι r)
    (u : Multi ι p) (v : Multi ι q) (ha : a.val = u.val+c.val) (hb : b.val = v.val+c.val) :
    ((p+r).choose r : ℝ) * ((q+r).choose r : ℝ) * (r.factorial : ℝ) * (copies u : ℝ) *
      (copies v : ℝ) * (copies c : ℝ) =
      (copies a : ℝ) * (copies b : ℝ) * pairWays a.val b.val c.val := by
  let w : (ι → ℕ) → ℝ := HermiteProduct.factorialWeight
  have hw := mul_pos (mul_pos (HermiteProduct.factorialWeight_pos u.val)
    (HermiteProduct.factorialWeight_pos v.val)) (HermiteProduct.factorialWeight_pos c.val)
  apply mul_right_cancel₀ hw.ne'
  have hpair := pairWays_factorial a.val b.val c.val u.val v.val ha hb
  have hd' : ((p+r).choose r : ℝ) * (r.factorial : ℝ) * (p.factorial : ℝ) = ((p+r).factorial : ℝ) := by
    rw [mul_assoc, mul_comm (r.factorial : ℝ), ← mul_assoc]
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial p r
  have he' : ((q+r).choose r : ℝ) * (r.factorial : ℝ) * (q.factorial : ℝ) = ((q+r).factorial : ℝ) := by
    rw [mul_assoc, mul_comm (r.factorial : ℝ), ← mul_assoc]
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial q r
  change _ * (w u.val * w v.val * w c.val) = _
  calc
    _ = (((p+r).choose r : ℝ) * ((q+r).choose r : ℝ)) *
        ((copies u : ℝ) * w u.val) * ((copies v : ℝ) * w v.val) *
        ((copies c : ℝ) * w c.val) * (r.factorial : ℝ) := by ring
    _ = ((p+r).factorial : ℝ) * ((q+r).factorial : ℝ) := by
      dsimp only [w]
      rw [copies_factorial u, copies_factorial v, copies_factorial c, ← hd', ← he']
      ring
    _ = _ := by
      rw [← copies_factorial a, ← copies_factorial b]
      calc
        _ = ((copies a : ℝ) * (copies b : ℝ)) *
            (HermiteProduct.factorialWeight a.val * HermiteProduct.factorialWeight b.val) := by ring
        _ = _ := by rw [← hpair]; ring

theorem wickBlock_eq_slotFactor_contract {p q r : ℕ}
    {A : (Fin (p+r) → ι) → ℝ} {B : (Fin (q+r) → ι) → ℝ}
    (hA : Symmetric A) (hB : Symmetric B) (x : ι → ℝ) :
    wickBlock A B x = slotFactor p q r * chaos (contract A B) x := by
  rw [contraction_chaos_profiles hA hB, Finset.mul_sum]
  unfold wickBlock
  apply Fintype.sum_equiv (blockEquiv (ι := ι) (p := p) (q := q) (r := r)).symm
  intro y
  obtain ⟨⟨u,v,c⟩, rfl⟩ := (blockEquiv (ι := ι) (p := p) (q := q) (r := r)).surjective y
  rw [Equiv.symm_apply_apply]
  let a := addMulti u c
  let b := addMulti v c
  let k : Pattern a.val b.val := ((blockForward (u,v,c) : ProfileBlock (ι := ι) p q r).2.2).val
  change amplitude A a * amplitude B b * (ways k : ℝ) * raw (residual k) x =
    slotFactor p q r * ((copies u : ℝ) * (copies v : ℝ) * (copies c : ℝ) *
      A (representative a).val * B (representative b).val * raw (u.val + v.val) x)
  have hr : residual k = u.val + v.val := by
    funext i
    change u.val i + c.val i + (v.val i + c.val i) - 2*c.val i = u.val i + v.val i
    omega
  have hw : (ways k : ℝ) = pairWays a.val b.val c.val := by
    unfold ways pairWays
    push_cast
    rfl
  rw [hr, hw, amplitude_eq_copies_mul hA, amplitude_eq_copies_mul hB]
  have hh := contraction_block_count_add a b c u v rfl rfl
  calc
    _ = ((copies a : ℝ) * (copies b : ℝ) * pairWays a.val b.val c.val) *
      (A (representative a).val * B (representative b).val * raw (u.val + v.val) x) := by ring
    _ = _ := by rw [← hh]; unfold slotFactor; ring

end Green17.SymmetricChaos
end

-- Green17/OrderedWickProduct.lean
section
open scoped BigOperators
namespace Green17.SymmetricChaos
open HermiteProduct WickContraction
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev AllBlocks (d e : ℕ) :=
  Σ a : Multi ι d, Σ b : Multi ι e, Pattern a.val b.val

def blockOrder {d e : ℕ} (y : AllBlocks (ι := ι) d e) :
    Fin (min d e+1) := ⟨order y.2.2, by
  have h := order_bounds y.2.2
  have hd : degree y.1.val = d := profile_total y.1
  have he : degree y.2.1.val = e := profile_total y.2.1
  rw [hd, he] at h
  exact Nat.lt_succ_iff.mpr h⟩

noncomputable def blockValue {d e : ℕ}
    (A : (Fin d → ι) → ℝ) (B : (Fin e → ι) → ℝ) (x : ι → ℝ)
    (y : AllBlocks (ι := ι) d e) : ℝ :=
  amplitude A y.1 * amplitude B y.2.1 * (ways y.2.2 : ℝ) * raw (residual y.2.2) x

noncomputable def blockAt {d e : ℕ}
    (A : (Fin d → ι) → ℝ) (B : (Fin e → ι) → ℝ) (x : ι → ℝ) (r : Fin (min d e+1)) : ℝ :=
  ∑ y : {y : AllBlocks (ι := ι) d e // blockOrder y = r}, blockValue A B x y.val

theorem chaos_mul_all {d e : ℕ} (A : (Fin d → ι) → ℝ) (B : (Fin e → ι) → ℝ) (x : ι → ℝ) :
    chaos A x * chaos B x = ∑ y : AllBlocks (ι := ι) d e, blockValue A B x y := by
  rw [chaos_grouped, chaos_grouped, Finset.sum_mul, Fintype.sum_sigma]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.mul_sum, Fintype.sum_sigma]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  calc
    _ = (amplitude A a * amplitude B b) * (raw a.val x * raw b.val x) := by ring
    _ = _ := by rw [raw_mul, Finset.mul_sum]; simp only [blockValue, mul_assoc]

theorem chaos_mul_sum_blockAt {d e : ℕ}
    (A : (Fin d → ι) → ℝ) (B : (Fin e → ι) → ℝ) (x : ι → ℝ) :
    chaos A x * chaos B x = ∑ r, blockAt A B x r := by
  rw [chaos_mul_all]
  trans ∑ z : Σ r : Fin (min d e+1), {y : AllBlocks (ι := ι) d e // blockOrder y = r},
    blockValue A B x z.2.val
  · apply Fintype.sum_equiv (Equiv.sigmaFiberEquiv (blockOrder (ι := ι) (d := d) (e := e))).symm
    intro y
    rfl
  · exact Fintype.sum_sigma _

def blockAtEquiv {p q r : ℕ} (h : r < min (p+r) (q+r)+1) :
    {y : AllBlocks (ι := ι) (p+r) (q+r) // blockOrder y = ⟨r,h⟩} ≃
    ProfileBlock (ι := ι) p q r where
  toFun y := ⟨y.val.1,y.val.2.1, ⟨y.val.2.2, congrArg Fin.val y.property⟩⟩
  invFun y := ⟨⟨y.1,y.2.1,y.2.2.val⟩, Fin.ext y.2.2.property⟩
  left_inv y := by rcases y with ⟨⟨a,b,k⟩, h⟩; rfl
  right_inv y := by rcases y with ⟨a,b,⟨k,h⟩⟩; rfl

theorem blockAt_eq_wickBlock {p q r : ℕ} (h : r < min (p+r) (q+r)+1)
    (A : (Fin (p+r) → ι) → ℝ) (B : (Fin (q+r) → ι) → ℝ) (x : ι → ℝ) :
    blockAt A B x ⟨r,h⟩ = wickBlock A B x := by
  unfold blockAt wickBlock
  apply Fintype.sum_equiv (blockAtEquiv (ι := ι) h)
  intro y
  rfl

def transportArray {d p : ℕ} (h : d = p) (A : (Fin d → ι) → ℝ) :
    (Fin p → ι) → ℝ := h ▸ A

omit [Fintype ι] [DecidableEq ι] in
theorem symmetric_transport {d p : ℕ} (h : d = p) {A : (Fin d → ι) → ℝ} (hA : Symmetric A) :
    Symmetric (transportArray h A) := by subst p; exact hA

theorem blockAt_eq_contract {d e p q : ℕ} (r : Fin (min d e+1))
    (hd : d = p+r.val) (he : e = q+r.val) {A : (Fin d → ι) → ℝ} {B : (Fin e → ι) → ℝ}
    (hA : Symmetric A) (hB : Symmetric B) (x : ι → ℝ) :
    blockAt A B x r = slotFactor p q r.val * chaos (contract (transportArray hd A) (transportArray he B)) x := by
  obtain ⟨r, hr⟩ := r
  change d = p+r at hd
  change e = q+r at he
  subst d
  subst e
  rw [blockAt_eq_wickBlock hr, wickBlock_eq_slotFactor_contract hA hB]
  rfl

theorem leftSize {d e : ℕ} (r : Fin (min d e+1)) : d = d-r.val+r.val :=
  (Nat.sub_add_cancel ((Nat.lt_succ_iff.mp r.isLt).trans (min_le_left ..))).symm

theorem rightSize {d e : ℕ} (r : Fin (min d e+1)) : e = e-r.val+r.val :=
  (Nat.sub_add_cancel ((Nat.lt_succ_iff.mp r.isLt).trans (min_le_right ..))).symm

theorem chaos_mul_contraction_sum {d e : ℕ}
    {A : (Fin d → ι) → ℝ} {B : (Fin e → ι) → ℝ} (hA : Symmetric A) (hB : Symmetric B) (x : ι → ℝ) :
    chaos A x * chaos B x =
      ∑ r : Fin (min d e+1), slotFactor (d-r.val) (e-r.val) r.val *
        chaos (contract (transportArray (leftSize r) A) (transportArray (rightSize r) B)) x := by
  rw [chaos_mul_sum_blockAt]
  exact Finset.sum_congr rfl (fun r _ => blockAt_eq_contract r (leftSize r) (rightSize r) hA hB x)

end Green17.SymmetricChaos
end

-- Green17/WickBlockL2.lean
section
open MeasureTheory Filter WithLp Matrix
open scoped BigOperators RealInnerProductSpace Matrix.Norms.L2Operator Topology
namespace Green17.SymmetricChaos
open HermiteProduct
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}

noncomputable def wordNorm (T : (Fin d → ι) → ℝ) : ℝ :=
  Real.sqrt (∑ u, T u ^ 2)

omit [DecidableEq ι] in
theorem wordNorm_sq (T : (Fin d → ι) → ℝ) : wordNorm T ^ 2 = ∑ u, T u ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

theorem integral_chaos_sq_le (T : (Fin d → ι) → ℝ) :
    (∫ x, chaos T x * chaos T x ∂std ι) ≤ (d.factorial : ℝ) * wordNorm T ^ 2 := by
  rw [integral_chaos_mul_coefficients, wordNorm_sq, sum_profile, Finset.mul_sum]
  refine Finset.sum_le_sum (fun a _ => ?_)
  have ha : amplitude T a ^ 2 ≤ (copies a : ℝ) *
      ∑ u : {u // profile u = a}, T u.val ^ 2 := by
    have hh := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      (Finset.univ : Finset {u // profile u = a})
      (r := fun u => T u.val) (f := fun _ => (1:ℝ)) (g := fun u => T u.val ^ 2)
      (fun _ _ => zero_le_one) (fun _ _ => sq_nonneg _) (fun _ _ => by simp)
    simpa [amplitude,copies] using hh
  have hw := factorialWeight_pos a.val
  calc
    coefficient T a * coefficient T a
      = amplitude T a ^ 2 * factorialWeight a.val := by
        have h := Real.sq_sqrt hw.le
        calc
          _ = amplitude T a ^ 2 * (Real.sqrt (factorialWeight a.val))^2 := by
            simp only [coefficient]; ring
          _ = _ := by rw [h]
    _ ≤ ((copies a : ℝ) * ∑ u : {u // profile u = a}, T u.val ^ 2) *
        factorialWeight a.val := mul_le_mul_of_nonneg_right ha hw.le
    _ = _ := by rw [← copies_factorial a]; ring

theorem continuous_chaos (T : (Fin d → ι) → ℝ) : Continuous (chaos T) := by
  have h : Continuous (fun x => ∑ a : Multi ι d, amplitude T a * raw a.val x) :=
    continuous_finsetSum _ (fun a _ => continuous_const.mul (continuous_raw a.val))
  convert h using 1
  exact funext (chaos_grouped T)

theorem memLp_chaos (T : (Fin d → ι) → ℝ) : MemLp (chaos T) 2 (std ι) := by
  rw [memLp_two_iff_integrable_sq (continuous_chaos T).aestronglyMeasurable]
  simpa only [pow_two] using integrable_chaos_mul T T

noncomputable def chaosL2 (T : (Fin d → ι) → ℝ) : (ι → ℝ) →₂[std ι] ℝ :=
  (memLp_chaos T).toLp (chaos T)

theorem norm_chaosL2_sq (T : (Fin d → ι) → ℝ) :
    ‖chaosL2 T‖ ^ 2 = ∫ x, chaos T x * chaos T x ∂std ι := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_chaos T).coeFn_toLp] with x hx
  rw [chaosL2, hx]
  rfl

theorem norm_chaosL2_le (T : (Fin d → ι) → ℝ) :
    ‖chaosL2 T‖ ≤ Real.sqrt (d.factorial : ℝ) * wordNorm T := by
  have hd : 0 ≤ (d.factorial : ℝ) := by positivity
  have h₁ : 0 ≤ Real.sqrt (d.factorial : ℝ) * wordNorm T :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h₂ : ‖chaosL2 T‖ ^ 2 ≤ (Real.sqrt (d.factorial : ℝ) * wordNorm T)^2 := by
    rw [norm_chaosL2_sq, mul_pow, Real.sq_sqrt hd]
    exact integral_chaos_sq_le T
  nlinarith [norm_nonneg (chaosL2 T)]

def flatten {p r : ℕ} (A : (Fin (p+r) → ι) → ℝ) :
    Matrix (Fin p → ι) (Fin r → ι) ℝ :=
  fun u w => A (appendWord u w)

omit [DecidableEq ι] in
theorem wordNorm_contract {p q r : ℕ}
    (A : (Fin (p+r) → ι) → ℝ) (B : (Fin (q+r) → ι) → ℝ) :
    wordNorm (contract A B) = Green17.Flattening.hsNorm (flatten A * (flatten B)ᵀ) := by
  unfold wordNorm Green17.Flattening.hsNorm
  congr 1
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (appendWordEquiv (ι := ι) (d := p) (e := q)).symm
  intro z
  rfl

theorem norm_chaos_contract_le {p q r : ℕ}
    (A : (Fin (p+r) → ι) → ℝ) (B : (Fin (q+r) → ι) → ℝ) :
    ‖chaosL2 (contract A B)‖ ≤ Real.sqrt ((p+q).factorial : ℝ) *
      (‖flatten A‖ * Green17.Flattening.hsNorm (flatten B)) := by
  apply (norm_chaosL2_le _).trans
  rw [wordNorm_contract]
  exact mul_le_mul_of_nonneg_left (Green17.Flattening.hsNorm_contraction_le _ _) (Real.sqrt_nonneg _)

theorem tendsto_norm_chaos_contract {S : Type*} {l : Filter S} {ι : S → Type*}
    [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)] {p q r : ℕ}
    {A : (s : S) → (Fin (p+r) → ι s) → ℝ} {B : (s : S) → (Fin (q+r) → ι s) → ℝ}
    {C : ℝ} (ha : Tendsto (fun s => ‖flatten (A s)‖) l (𝓝 0))
    (hb : ∀ᶠ s in l, Green17.Flattening.hsNorm (flatten (B s)) ≤ C) :
    Tendsto (fun s => ‖chaosL2 (contract (A s) (B s))‖) l (𝓝 0) := by
  have h := Green17.Flattening.tendsto_contraction_of_bound ha hb
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
    (by simpa only [mul_zero] using h.const_mul (Real.sqrt ((p+q).factorial : ℝ)))
  exact Filter.Eventually.of_forall (fun s => by
    simpa only [wordNorm_contract] using norm_chaosL2_le (contract (A s) (B s)))

noncomputable def wickBlockL2 {p q r : ℕ}
    (A : (Fin (p+r) → ι) → ℝ) (B : (Fin (q+r) → ι) → ℝ) : (ι → ℝ) →₂[std ι] ℝ :=
  slotFactor p q r • chaosL2 (contract A B)

theorem wickBlockL2_ae_eq {p q r : ℕ}
    {A : (Fin (p+r) → ι) → ℝ} {B : (Fin (q+r) → ι) → ℝ}
    (hA : Symmetric A) (hB : Symmetric B) :
    (wickBlockL2 A B : (ι → ℝ) → ℝ) =ᵐ[std ι] wickBlock A B := by
  have hp := (memLp_chaos (contract A B)).coeFn_toLp
  unfold wickBlockL2
  filter_upwards [Lp.coeFn_smul (slotFactor p q r) (chaosL2 (contract A B)), hp] with x h₁ h₂
  rw [h₁, Pi.smul_apply, smul_eq_mul, chaosL2, h₂, wickBlock_eq_slotFactor_contract hA hB]

theorem tendsto_norm_wickBlock {S : Type*} {l : Filter S} {ι : S → Type*}
    [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)] {p q r : ℕ}
    {A : (s : S) → (Fin (p+r) → ι s) → ℝ} {B : (s : S) → (Fin (q+r) → ι s) → ℝ}
    {C : ℝ} (ha : Tendsto (fun s => ‖flatten (A s)‖) l (𝓝 0))
    (hb : ∀ᶠ s in l, Green17.Flattening.hsNorm (flatten (B s)) ≤ C) :
    Tendsto (fun s => ‖wickBlockL2 (A s) (B s)‖) l (𝓝 0) := by
  simp only [wickBlockL2, norm_smul]
  simpa only [mul_zero] using (tendsto_norm_chaos_contract ha hb).const_mul ‖slotFactor p q r‖

theorem hsNorm_transpose_real {I J : Type*} [Fintype I] [Fintype J] (A : Matrix I J ℝ) :
    Green17.Flattening.hsNorm Aᵀ = Green17.Flattening.hsNorm A := by
  unfold Green17.Flattening.hsNorm
  congr 1
  simp only [Matrix.transpose_apply]
  exact Finset.sum_comm

omit [DecidableEq ι] in
theorem wordNorm_contract_swap {p q r : ℕ}
    (A : (Fin (p+r) → ι) → ℝ) (B : (Fin (q+r) → ι) → ℝ) :
    wordNorm (contract A B) = wordNorm (contract B A) := by
  rw [wordNorm_contract, wordNorm_contract, ← hsNorm_transpose_real (flatten A * (flatten B)ᵀ),
    Matrix.transpose_mul, Matrix.transpose_transpose]

theorem tendsto_norm_wickBlock_right {S : Type*} {l : Filter S} {ι : S → Type*}
    [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)] {p q r : ℕ}
    {A : (s : S) → (Fin (p+r) → ι s) → ℝ} {B : (s : S) → (Fin (q+r) → ι s) → ℝ}
    {C : ℝ} (ha : ∀ᶠ s in l, Green17.Flattening.hsNorm (flatten (A s)) ≤ C)
    (hb : Tendsto (fun s => ‖flatten (B s)‖) l (𝓝 0)) :
    Tendsto (fun s => ‖wickBlockL2 (A s) (B s)‖) l (𝓝 0) := by
  have ht := Green17.Flattening.tendsto_contraction_of_bound hb ha
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
    (by simpa only [mul_zero] using ht.const_mul (‖slotFactor p q r‖ * Real.sqrt ((p+q).factorial : ℝ)))
  exact Filter.Eventually.of_forall (fun s => by
    rw [wickBlockL2, norm_smul]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [← wordNorm_contract (B s) (A s), ← wordNorm_contract_swap (A s) (B s)]
    exact norm_chaosL2_le _)

end Green17.SymmetricChaos
end

-- Green17/OrderedWickLimit.lean
section
open MeasureTheory Filter Matrix
open scoped BigOperators Matrix.Norms.L2Operator Topology
namespace Green17.SymmetricChaos
open HermiteProduct
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem hsNorm_flatten {p r : ℕ} (A : (Fin (p+r) → ι) → ℝ) :
    Green17.Flattening.hsNorm (flatten (p := p) (r := r) A) = wordNorm A := by
  unfold Green17.Flattening.hsNorm wordNorm
  congr 1
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (appendWordEquiv (ι := ι) (d := p) (e := r))
  intro z
  rfl

omit [DecidableEq ι] in
theorem wordNorm_transport {d e : ℕ} (h : d = e) (A : (Fin d → ι) → ℝ) :
    wordNorm (transportArray h A) = wordNorm A := by subst e; rfl

noncomputable def productTermL2 {d e : ℕ}
    (A : (Fin d → ι) → ℝ) (B : (Fin e → ι) → ℝ) (r : Fin (min d e+1)) :
    (ι → ℝ) →₂[std ι] ℝ :=
  wickBlockL2 (transportArray (leftSize r) A) (transportArray (rightSize r) B)

theorem productTermL2_ae {d e : ℕ} {A : (Fin d → ι) → ℝ} {B : (Fin e → ι) → ℝ}
    (hA : Symmetric A) (hB : Symmetric B) (r : Fin (min d e+1)) :
    ((productTermL2 A B r : (ι → ℝ) →₂[std ι] ℝ) : (ι → ℝ) → ℝ)
      =ᵐ[std ι] fun x => blockAt A B x r := by
  refine (wickBlockL2_ae_eq (symmetric_transport (leftSize r) hA)
    (symmetric_transport (rightSize r) hB)).trans (Filter.Eventually.of_forall fun x => ?_)
  change _ = blockAt A B x r
  rw [wickBlock_eq_slotFactor_contract (symmetric_transport (leftSize r) hA)
    (symmetric_transport (rightSize r) hB), blockAt_eq_contract r (leftSize r) (rightSize r) hA hB]

theorem productL2_ae {d e : ℕ} {A : (Fin d → ι) → ℝ} {B : (Fin e → ι) → ℝ}
    (hA : Symmetric A) (hB : Symmetric B) :
    ((∑ r, productTermL2 A B r : (ι → ℝ) →₂[std ι] ℝ) : (ι → ℝ) → ℝ)
      =ᵐ[std ι] fun x => chaos A x * chaos B x := by
  refine (Lp.coeFn_finsetSum Finset.univ _).trans ((eventuallyEq_sum
    (fun r _ => productTermL2_ae hA hB r)).trans ?_)
  exact Filter.Eventually.of_forall (fun x => by
    rw [Finset.sum_apply]
    exact (chaos_mul_sum_blockAt A B x).symm)

theorem tendsto_proper_sum {S : Type*} {l : Filter S} {ι : S → Type*}
    [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)] {d e : ℕ}
    {A : (s : S) → (Fin d → ι s) → ℝ} {B : (s : S) → (Fin e → ι s) → ℝ}
    {CA CB : ℝ} (ha : ∀ᶠ s in l, wordNorm (A s) ≤ CA) (hb : ∀ᶠ s in l, wordNorm (B s) ≤ CB)
    (P : Finset (Fin (min d e+1)))
    (hop : ∀ r ∈ P,
      Tendsto (fun s => ‖flatten (transportArray (leftSize r) (A s))‖) l (𝓝 0) ∨
      Tendsto (fun s => ‖flatten (transportArray (rightSize r) (B s))‖) l (𝓝 0)) :
    Tendsto (fun s => ‖∑ r ∈ P, productTermL2 (A s) (B s) r‖) l (𝓝 0) := by
  have hterm : ∀ r ∈ P, Tendsto (fun s => ‖productTermL2 (A s) (B s) r‖) l (𝓝 0) := by
    intro r hr
    rcases hop r hr with h | h
    · exact tendsto_norm_wickBlock h (by simpa only [hsNorm_flatten, wordNorm_transport] using hb)
    · exact tendsto_norm_wickBlock_right
        (by simpa only [hsNorm_flatten, wordNorm_transport] using ha) h
  have hsum : Tendsto (fun s => ∑ r ∈ P, ‖productTermL2 (A s) (B s) r‖) l (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum P hterm
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (Filter.Eventually.of_forall fun s => norm_sum_le P (fun r => productTermL2 (A s) (B s) r)) hsum

theorem tendsto_product_minus_survivors {S : Type*} {l : Filter S} {ι : S → Type*}
    [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)] {d e : ℕ}
    {A : (s : S) → (Fin d → ι s) → ℝ} {B : (s : S) → (Fin e → ι s) → ℝ}
    {CA CB : ℝ} (ha : ∀ᶠ s in l, wordNorm (A s) ≤ CA) (hb : ∀ᶠ s in l, wordNorm (B s) ≤ CB)
    (P : Finset (Fin (min d e+1)))
    (hop : ∀ r ∈ P,
      Tendsto (fun s => ‖flatten (transportArray (leftSize r) (A s))‖) l (𝓝 0) ∨
      Tendsto (fun s => ‖flatten (transportArray (rightSize r) (B s))‖) l (𝓝 0)) :
    Tendsto (fun s => ‖(∑ r, productTermL2 (A s) (B s) r) -
      ∑ r ∈ Finset.univ \ P, productTermL2 (A s) (B s) r‖) l (𝓝 0) := by
  have h (s : S) : (∑ r, productTermL2 (A s) (B s) r) -
      ∑ r ∈ Finset.univ \ P, productTermL2 (A s) (B s) r =
      ∑ r ∈ P, productTermL2 (A s) (B s) r := by
    rw [← Finset.sum_sdiff (Finset.subset_univ P)]
    abel
  simp_rw [h]
  exact tendsto_proper_sum ha hb P hop

end Green17.SymmetricChaos
end

-- Green17/PrimitivePair.lean
section
open MeasureTheory Filter Matrix
open scoped BigOperators Matrix.Norms.L2Operator Topology
namespace Green17.SymmetricChaos
open HermiteProduct
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def appendTensor {p q : ℕ} (A : (Fin p → ι) → ℝ) (B : (Fin q → ι) → ℝ)
    (z : Fin (p+q) → ι) : ℝ :=
  A (appendWordEquiv.symm z).1 * B (appendWordEquiv.symm z).2

def transportWord {d e : ℕ} (h : d = e) (u : Fin d → ι) : Fin e → ι :=
  fun i => u (Fin.cast h.symm i)

omit [Fintype ι] [DecidableEq ι] in
theorem appendWord_empty_right {p : ℕ} (u : Fin p → ι) (w : Fin 0 → ι) :
    appendWord u w = transportWord (Nat.add_zero p).symm u := by
  funext i
  obtain ⟨j, hj⟩ := finSumFinEquiv.surjective i
  subst i
  cases j with
  | inl j =>
    unfold appendWord transportWord
    rw [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, finSumFinEquiv_apply_left]
    rfl
  | inr j => exact Fin.elim0 j

omit [Fintype ι] [DecidableEq ι] in
theorem appendWord_empty_left {p : ℕ} (u : Fin 0 → ι) (w : Fin p → ι) :
    appendWord u w = transportWord (Nat.zero_add p).symm w := by
  funext i
  obtain ⟨j, hj⟩ := finSumFinEquiv.surjective i
  subst i
  cases j with
  | inr j =>
    unfold appendWord transportWord
    rw [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr, finSumFinEquiv_apply_right]
    congr 1
    exact Fin.ext (Nat.zero_add _).symm
  | inl j => exact Fin.elim0 j

omit [Fintype ι] [DecidableEq ι] in
theorem transportArray_cancel {d e : ℕ} (h : d = e) (A : (Fin d → ι) → ℝ)
    (u : Fin d → ι) :
    transportArray h A (transportWord h u) = A u := by
  subst e
  rfl

omit [DecidableEq ι] in
theorem contract_zero {p q : ℕ} (A : (Fin p → ι) → ℝ) (B : (Fin q → ι) → ℝ) :
    contract (r := 0) (transportArray (Nat.add_zero p).symm A) (transportArray (Nat.add_zero q).symm B) =
      appendTensor A B := by
  funext z
  unfold contract appendTensor
  simp only [appendWord_empty_right, transportArray_cancel]
  simp

theorem productTerm_zero {p q : ℕ} (A : (Fin p → ι) → ℝ) (B : (Fin q → ι) → ℝ) :
    productTermL2 A B 0 = chaosL2 (appendTensor A B) := by
  simp [productTermL2, wickBlockL2, slotFactor, contract_zero]

omit [DecidableEq ι] in
theorem contract_full {d : ℕ} (A B : (Fin d → ι) → ℝ) :
    contract (p := 0) (q := 0) (r := d)
      (transportArray (Nat.zero_add d).symm A) (transportArray (Nat.zero_add d).symm B) =
      fun _ => ∑ w, A w * B w := by
  funext z
  simp only [contract, appendWord_empty_left, transportArray_cancel]

theorem chaos_zero_const (c : ℝ) (x : ι → ℝ) :
    chaos (d := 0) (fun _ : Fin 0 → ι => c) x = c := by
  have h (u : Fin 0 → ι) : multiplicity u = 0 := by
    funext i
    unfold multiplicity
    simp
  unfold chaos
  simp only [h, WickContraction.raw_zero, mul_one]
  simp

theorem chaosL2_zero_const (c : ℝ) :
    (chaosL2 (d := 0) (fun _ : Fin 0 → ι => c) : (ι → ℝ) → ℝ)
      =ᵐ[std ι] fun _ => c := by
  unfold chaosL2
  exact (memLp_chaos _).coeFn_toLp.trans (Filter.Eventually.of_forall (chaos_zero_const c))

def lastOrder (d : ℕ) : Fin (min d d+1) := ⟨d, by simp⟩

theorem productTerm_full_ae {d : ℕ} {A B : (Fin d → ι) → ℝ}
    (hA : Symmetric A) (hB : Symmetric B) :
    (productTermL2 A B (lastOrder d) : (ι → ℝ) → ℝ) =ᵐ[std ι]
      fun _ => (d.factorial : ℝ) * ∑ w, A w * B w := by
  refine (productTermL2_ae hA hB (lastOrder d)).trans (Filter.Eventually.of_forall fun x => ?_)
  change blockAt A B x (lastOrder d) = _
  rw [blockAt_eq_contract (p := 0) (q := 0) (lastOrder d)
    (Nat.zero_add d).symm (Nat.zero_add d).symm hA hB]
  change slotFactor 0 0 d * chaos
      (contract (transportArray (Nat.zero_add d).symm A)
        (transportArray (Nat.zero_add d).symm B)) x = _
  rw [contract_full, chaos_zero_const]
  simp [slotFactor]

noncomputable def constChaosL2 (c : ℝ) : (ι → ℝ) →₂[std ι] ℝ :=
  chaosL2 (d := 0) (fun _ : Fin 0 → ι => c)

theorem productTerm_full {d : ℕ} {A B : (Fin d → ι) → ℝ}
    (hA : Symmetric A) (hB : Symmetric B) :
    productTermL2 A B (lastOrder d) = constChaosL2 ((d.factorial : ℝ) * ∑ w, A w * B w) := by
  apply Lp.ext
  exact (productTerm_full_ae hA hB).trans (chaosL2_zero_const _).symm

theorem tendsto_primitive_pair_same_degree {S : Type*} {l : Filter S} {ι : S → Type*}
    [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)] {d : ℕ} (hd : 0 < d)
    {A B : (s : S) → (Fin d → ι s) → ℝ}
    (hA : ∀ s, Symmetric (A s)) (hB : ∀ s, Symmetric (B s))
    {CA CB : ℝ} (ha : ∀ᶠ s in l, wordNorm (A s) ≤ CA) (hb : ∀ᶠ s in l, wordNorm (B s) ≤ CB)
    (hop : ∀ r : Fin (min d d+1), 0 < r.val → r.val < d →
      Tendsto (fun s => ‖flatten (transportArray (leftSize r) (A s))‖) l (𝓝 0) ∨
      Tendsto (fun s => ‖flatten (transportArray (rightSize r) (B s))‖) l (𝓝 0)) :
    Tendsto (fun s => ‖(∑ r, productTermL2 (A s) (B s) r) -
      (chaosL2 (appendTensor (A s) (B s)) +
        constChaosL2 ((d.factorial : ℝ) * ∑ w, A s w * B s w))‖) l (𝓝 0) := by
  let E : Finset (Fin (min d d+1)) := {0, lastOrder d}
  let P : Finset (Fin (min d d+1)) := Finset.univ \ E
  have hP : ∀ r ∈ P, (0 < r.val) ∧ (r.val < d) := by
    intro r hr
    have he := (Finset.mem_sdiff.mp hr).2
    have hr0 : r ≠ 0 := fun h => he (by simp [E,h])
    have hrd : r ≠ lastOrder d := fun h => he (by simp [E,h])
    have hr0' : r.val ≠ 0 := fun h => hr0 (Fin.ext h)
    have hrd' : r.val ≠ d := fun h => hrd (Fin.ext h)
    have hlt := r.isLt
    simp only [min_self] at hlt
    omega
  have hT := tendsto_product_minus_survivors ha hb P (fun r hr => hop r (hP r hr).1 (hP r hr).2)
  have hE : Finset.univ \ P = E := by ext r; simp [P]
  have hne : (0 : Fin (min d d+1)) ≠ lastOrder d := by
    intro h
    have H : 0 = d := congrArg Fin.val h
    omega
  have hEnd (s : S) : (∑ r ∈ Finset.univ \ P, productTermL2 (A s) (B s) r) =
      chaosL2 (appendTensor (A s) (B s)) +
        constChaosL2 ((d.factorial : ℝ) * ∑ w, A s w * B s w) := by
    rw [hE]
    change (∑ r ∈ ({0,lastOrder d} : Finset (Fin (min d d+1))), productTermL2 (A s) (B s) r) = _
    have hnm : (0 : Fin (min d d+1)) ∉ ({lastOrder d} : Finset (Fin (min d d+1))) := by
      simpa only [Finset.mem_singleton] using hne
    rw [Finset.sum_insert hnm, Finset.sum_singleton, productTerm_zero, productTerm_full (hA s) (hB s)]
  simp_rw [hEnd] at hT
  exact hT

theorem tendsto_primitive_pair_different_degrees {S : Type*} {l : Filter S} {ι : S → Type*}
    [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)] {d e : ℕ} (hde : d ≠ e)
    {A : (s : S) → (Fin d → ι s) → ℝ} {B : (s : S) → (Fin e → ι s) → ℝ}
    {CA CB : ℝ} (ha : ∀ᶠ s in l, wordNorm (A s) ≤ CA) (hb : ∀ᶠ s in l, wordNorm (B s) ≤ CB)
    (hopA : ∀ r : Fin (min d e+1), 0 < r.val → r.val < d →
      Tendsto (fun s => ‖flatten (transportArray (leftSize r) (A s))‖) l (𝓝 0))
    (hopB : ∀ r : Fin (min d e+1), 0 < r.val → r.val < e →
      Tendsto (fun s => ‖flatten (transportArray (rightSize r) (B s))‖) l (𝓝 0)) :
    Tendsto (fun s => ‖(∑ r, productTermL2 (A s) (B s) r) -
      chaosL2 (appendTensor (A s) (B s))‖) l (𝓝 0) := by
  let P : Finset (Fin (min d e+1)) := Finset.univ.erase 0
  have hP : ∀ r ∈ P, 0 < r.val := by
    intro r hr
    have hr0 : r ≠ 0 := (Finset.mem_erase.mp hr).1
    exact Nat.pos_of_ne_zero (fun h => hr0 (Fin.ext h))
  have hop : ∀ r ∈ P,
      Tendsto (fun s => ‖flatten (transportArray (leftSize r) (A s))‖) l (𝓝 0) ∨
      Tendsto (fun s => ‖flatten (transportArray (rightSize r) (B s))‖) l (𝓝 0) := by
    intro r hr
    have hrb := Nat.lt_succ_iff.mp r.isLt
    have ha := hrb.trans (min_le_left d e)
    have hb := hrb.trans (min_le_right d e)
    by_cases h : r.val < d
    · exact Or.inl (hopA r (hP r hr) h)
    · exact Or.inr (hopB r (hP r hr) (by omega))
  have hT := tendsto_product_minus_survivors ha hb P hop
  have hE : Finset.univ \ P = ({0} : Finset (Fin (min d e+1))) := by
    ext r
    simp [P]
  simpa only [hE, Finset.sum_singleton, productTerm_zero] using hT

end Green17.SymmetricChaos
end

-- Green17/TensorSymmetrization.lean
section
open scoped BigOperators
namespace Green17.SymmetricChaos
open HermiteProduct
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}

noncomputable def symmetrize (A : (Fin d → ι) → ℝ) (u : Fin d → ι) : ℝ :=
  (d.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin d), A (u ∘ σ)

omit [Fintype ι] [DecidableEq ι] in
theorem symmetric_symmetrize (A : (Fin d → ι) → ℝ) : Symmetric (symmetrize A) := by
  intro u τ
  unfold symmetrize
  congr 1
  apply Fintype.sum_equiv (Equiv.mulLeft τ)
  intro σ
  rfl

def wordPerm (σ : Equiv.Perm (Fin d)) : (Fin d → ι) ≃ (Fin d → ι) where
  toFun u := u ∘ σ
  invFun u := u ∘ σ.symm
  left_inv u := by funext i; simp
  right_inv u := by funext i; simp

omit [DecidableEq ι] in
theorem sum_wordPerm {M : Type*} [AddCommMonoid M]
    (f : (Fin d → ι) → M) (σ : Equiv.Perm (Fin d)) :
    (∑ u, f (u ∘ σ)) = ∑ u, f u :=
  Fintype.sum_equiv (wordPerm σ) _ _ (fun _ => rfl)

theorem chaos_symmetrize (A : (Fin d → ι) → ℝ) (x : ι → ℝ) :
    chaos (symmetrize A) x = chaos A x := by
  have hn : (d.factorial : ℝ) ≠ 0 := by positivity
  unfold chaos
  calc
    _ = (d.factorial : ℝ)⁻¹ * ∑ u : Fin d → ι, ∑ σ : Equiv.Perm (Fin d),
        A (u ∘ σ) * raw (multiplicity (u ∘ σ)) x := by
      simp only [symmetrize, Finset.sum_mul, Finset.mul_sum, multiplicity_comp]
      refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun σ _ => ?_))
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      have h (σ : Equiv.Perm (Fin d)) :
          (∑ u : Fin d → ι, A (u ∘ σ) * raw (multiplicity (u ∘ σ)) x) =
          ∑ u : Fin d → ι, A u * raw (multiplicity u) x :=
        sum_wordPerm (fun u => A u * raw (multiplicity u) x) σ
      simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hn]

theorem chaosL2_symmetrize (A : (Fin d → ι) → ℝ) :
    chaosL2 (symmetrize A) = chaosL2 A := by
  apply MeasureTheory.Lp.ext
  unfold chaosL2
  filter_upwards [(memLp_chaos A).coeFn_toLp,(memLp_chaos (symmetrize A)).coeFn_toLp] with x hA hs
  rw [hA, hs, chaos_symmetrize]

omit [DecidableEq ι] in
theorem wordNorm_symmetrize_le (A : (Fin d → ι) → ℝ) :
    wordNorm (symmetrize A) ≤ wordNorm A := by
  have hn : 0 < (d.factorial : ℝ) := by positivity
  have hp₁ (u : Fin d → ι) : symmetrize A u ^ 2 ≤
      (d.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin d), A (u ∘ σ) ^ 2 := by
    have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      (Finset.univ : Finset (Equiv.Perm (Fin d)))
      (r := fun σ => A (u ∘ σ)) (f := fun _ => (1:ℝ)) (g := fun σ => A (u ∘ σ)^2)
      (fun _ _ => zero_le_one) (fun _ _ => sq_nonneg _) (fun _ _ => by simp)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at h
    rw [symmetrize,mul_pow]
    refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans ?_
    have he : ((d.factorial : ℝ)⁻¹)^2 * (d.factorial : ℝ) = (d.factorial : ℝ)⁻¹ := by
      field_simp
    rw [← mul_assoc,he]
  have hp : wordNorm (symmetrize A) ^ 2 ≤ wordNorm A ^ 2 := by
    rw [wordNorm_sq, wordNorm_sq]
    calc
      _ ≤ ∑ u : Fin d → ι, (d.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin d), A (u ∘ σ) ^ 2 :=
        Finset.sum_le_sum (fun u _ => hp₁ u)
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        have h (σ : Equiv.Perm (Fin d)) :
            (∑ u : Fin d → ι, A (u ∘ σ)^2) = ∑ u : Fin d → ι, A u^2 :=
          sum_wordPerm (fun u => A u^2) σ
        simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
          Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hn.ne']
  exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Real.sqrt_nonneg _) hp

end Green17.SymmetricChaos
end

-- Green17/PrimitiveFlattenPairing.lean
section
open scoped BigOperators Matrix.Norms.L2Operator RealInnerProductSpace
namespace Green17.SymmetricChaos
open HermiteProduct Matrix WithLp
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def wordPairing {d : ℕ} (A B : (Fin d → ι) → ℝ) : ℝ :=
  ∑ z, A z * B z

omit [DecidableEq ι] in
theorem wordPairing_symmetrize_right {d : ℕ} {A : (Fin d → ι) → ℝ} (hA : Symmetric A)
    (B : (Fin d → ι) → ℝ) :
    wordPairing A (symmetrize B) = wordPairing A B := by
  unfold wordPairing symmetrize
  calc
    _ = (d.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin d), ∑ z : Fin d → ι,
          A (z ∘ σ) * B (z ∘ σ) := by
      have h (z : Fin d → ι) (σ : Equiv.Perm (Fin d)) : A (z ∘ σ) = A z := hA z σ
      simp_rw [h]
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro σ _
      ring
    _ = _ := by
      simp_rw [sum_wordPerm (fun z => A z * B z)]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
      rw [inv_mul_cancel_left₀ (by positivity : (d.factorial : ℝ) ≠ 0)]

omit [DecidableEq ι] in
 
theorem wordPairing_appendTensor_eq_flatten {p q : ℕ} (A : (Fin (p+q) → ι) → ℝ)
    (B : (Fin p → ι) → ℝ) (C : (Fin q → ι) → ℝ) :
    wordPairing A (appendTensor B C) =
      ∑ u : Fin p → ι, ∑ v : Fin q → ι, flatten A u v * (B u * C v) := by
  unfold wordPairing
  rw [← Fintype.sum_prod_type (fun z : (Fin p → ι) × (Fin q → ι) => flatten A z.1 z.2 * (B z.1 * C z.2))]
  apply Fintype.sum_equiv (appendWordEquiv (ι := ι) (d := p) (e := q)).symm
  intro z
  unfold appendTensor flatten
  rw [show appendWord (appendWordEquiv.symm z).1 (appendWordEquiv.symm z).2 =
    appendWordEquiv (appendWordEquiv.symm z) from rfl,Equiv.apply_symm_apply]

omit [DecidableEq ι] in
theorem wordPairing_symmetrize_appendTensor_eq_flatten {p q : ℕ}
    {A : (Fin (p+q) → ι) → ℝ} (hA : Symmetric A)
    (B : (Fin p → ι) → ℝ) (C : (Fin q → ι) → ℝ) :
    wordPairing A (symmetrize (appendTensor B C)) =
      ∑ u : Fin p → ι, ∑ v : Fin q → ι, flatten A u v * (B u * C v) := by
  rw [wordPairing_symmetrize_right hA,wordPairing_appendTensor_eq_flatten]

omit [DecidableEq ι] in
theorem wordPairing_appendTensor_eq_inner {p q : ℕ}
    (A : (Fin (p+q) → ι) → ℝ) (B : (Fin p → ι) → ℝ) (C : (Fin q → ι) → ℝ) :
    wordPairing A (appendTensor B C) =
      ⟪toLp 2 B,toLp 2 ((flatten A) *ᵥ C)⟫ := by
  rw [wordPairing_appendTensor_eq_flatten,PiLp.inner_apply]
  simp only [Matrix.mulVec,dotProduct,Real.inner_apply]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  ring

omit [DecidableEq ι] in
theorem wordNorm_eq_toLp_norm {d : ℕ} (A : (Fin d → ι) → ℝ) :
    wordNorm A = ‖toLp 2 A‖ := by
  have hs : (wordNorm A)^2 = ‖toLp 2 A‖^2 := by
    rw [wordNorm_sq]
    simp [PiLp.norm_sq_eq_of_L2,Real.norm_eq_abs]
  nlinarith [show 0 ≤ wordNorm A from Real.sqrt_nonneg _,norm_nonneg (toLp 2 A)]

 
theorem flatten_opNorm_le_of_symmetrized_pairings {p q : ℕ}
    {A : (Fin (p+q) → ι) → ℝ} (hA : Symmetric A) (c : ℝ) (hc : 0 ≤ c)
    (H : ∀ (B : (Fin p → ι) → ℝ) (C : (Fin q → ι) → ℝ),
      |wordPairing A (symmetrize (appendTensor B C))| ≤ c * wordNorm B * wordNorm C) :
    ‖flatten A‖ ≤ c := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro x
  obtain ⟨C,rfl⟩ := (WithLp.equiv 2 ((Fin q → ι) → ℝ)).symm.surjective x
  let B := (flatten A) *ᵥ C
  change ‖toLp 2 B‖ ≤ c * ‖toLp 2 C‖
  have h := H B C
  rw [wordPairing_symmetrize_right hA,wordPairing_appendTensor_eq_inner] at h
  change |⟪toLp 2 B,toLp 2 B⟫| ≤ _ at h
  rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _),wordNorm_eq_toLp_norm,
    wordNorm_eq_toLp_norm] at h
  by_cases hz : ‖toLp 2 B‖ = 0
  · rw [hz]
    positivity
  · have hp : 0 < ‖toLp 2 B‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    apply (mul_le_mul_iff_left₀ hp).mp
    nlinarith only [h]

omit [Fintype ι] [DecidableEq ι] in
theorem appendWord_blockPerm {p q : ℕ} (u : Fin p → ι) (v : Fin q → ι)
    (σ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin q)) :
    appendWord (u ∘ σ) (v ∘ τ) = appendWord u v ∘
      ((finSumFinEquiv.symm.trans (Equiv.sumCongr σ τ)).trans finSumFinEquiv) := by
  funext i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
  cases j <;> simp [appendWord,Equiv.sumCongr_apply]

omit [Fintype ι] [DecidableEq ι] in
theorem flatten_blockSymmetric {p q : ℕ} {A : (Fin (p+q) → ι) → ℝ}
    (hA : Symmetric A) (u : Fin p → ι) (v : Fin q → ι)
    (σ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin q)) :
    flatten A (u ∘ σ) (v ∘ τ) = flatten A u v := by
  unfold flatten
  rw [appendWord_blockPerm]
  apply hA

omit [DecidableEq ι] in
theorem wordPairing_appendTensor_symmetrize_blocks {p q : ℕ}
    {A : (Fin (p+q) → ι) → ℝ} (hA : Symmetric A)
    (B : (Fin p → ι) → ℝ) (C : (Fin q → ι) → ℝ) :
    wordPairing A (appendTensor (symmetrize B) (symmetrize C)) =
      wordPairing A (appendTensor B C) := by
  simp only [wordPairing_appendTensor_eq_flatten]
  calc
    _ = ∑ u, symmetrize B u * ∑ v, flatten A u v * symmetrize C v := by
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      ring
    _ = ∑ u, symmetrize B u * ∑ v, flatten A u v * C v := by
      apply Finset.sum_congr rfl
      intro u _
      congr 1
      apply wordPairing_symmetrize_right
      intro v τ
      have H := flatten_blockSymmetric hA u v (Equiv.refl _) τ
      simpa only [Equiv.refl_apply,Equiv.coe_refl,Function.comp_id] using H
    _ = ∑ v, C v * ∑ u, flatten A u v * symmetrize B u := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro u _
      ring
    _ = ∑ v, C v * ∑ u, flatten A u v * B u := by
      apply Finset.sum_congr rfl
      intro v _
      congr 1
      apply wordPairing_symmetrize_right
      intro u σ
      have H := flatten_blockSymmetric hA u v σ (Equiv.refl _)
      simpa only [Equiv.refl_apply,Equiv.coe_refl,Function.comp_id] using H
    _ = _ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      ring

 
theorem flatten_opNorm_le_of_symmetric_tests {p q : ℕ}
    {A : (Fin (p+q) → ι) → ℝ} (hA : Symmetric A) (c : ℝ) (hc : 0 ≤ c)
    (H : ∀ (B : (Fin p → ι) → ℝ) (C : (Fin q → ι) → ℝ), Symmetric B → Symmetric C →
      |wordPairing A (symmetrize (appendTensor B C))| ≤ c * wordNorm B * wordNorm C) :
    ‖flatten A‖ ≤ c := by
  apply flatten_opNorm_le_of_symmetrized_pairings hA c hc
  intro B C
  have h := H (symmetrize B) (symmetrize C) (symmetric_symmetrize _) (symmetric_symmetrize _)
  rw [wordPairing_symmetrize_right hA,wordPairing_appendTensor_symmetrize_blocks hA,
    ← wordPairing_symmetrize_right hA] at h
  refine h.trans (mul_le_mul (mul_le_mul_of_nonneg_left (wordNorm_symmetrize_le B) hc)
    (wordNorm_symmetrize_le C) (Real.sqrt_nonneg _) ?_)
  exact mul_nonneg hc (Real.sqrt_nonneg _)

 
theorem inner_chaosL2_appendTensor_eq_flatten {p q : ℕ}
    {A : (Fin (p+q) → ι) → ℝ} (hA : Symmetric A)
    (B : (Fin p → ι) → ℝ) (C : (Fin q → ι) → ℝ) :
    ⟪chaosL2 A,chaosL2 (appendTensor B C)⟫ =
      ((p+q).factorial : ℝ) * ∑ u : Fin p → ι, ∑ v : Fin q → ι, flatten A u v * (B u*C v) := by
  let T := symmetrize (appendTensor B C)
  rw [← chaosL2_symmetrize (appendTensor B C),MeasureTheory.L2.inner_def]
  have hInt : (∫ x, ⟪chaosL2 A x,chaosL2 T x⟫ ∂std ι) = ∫ x, chaos A x * chaos T x ∂std ι := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards [(memLp_chaos A).coeFn_toLp,(memLp_chaos T).coeFn_toLp] with x hAx hTx
    simp only [chaosL2,hAx,hTx,Real.inner_apply]
  rw [hInt,integral_chaos_mul_symmetric hA (symmetric_symmetrize _)]
  congr 1
  exact wordPairing_symmetrize_appendTensor_eq_flatten hA B C

end Green17.SymmetricChaos
end

-- Green17/SymmetrizeBlockProduct.lean
section
open scoped BigOperators
namespace Green17.SymmetricChaos

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d p q : ℕ}

theorem symmetric_array_pairing_ext {A B : (Fin d → ι) → ℝ}
    (hA : Symmetric A) (hB : Symmetric B)
    (h : ∀ C : (Fin d → ι) → ℝ, Symmetric C → wordPairing C A = wordPairing C B) :
    A = B := by
  let C : (Fin d → ι) → ℝ := fun u => A u - B u
  have hC : Symmetric C := by intro u σ; change A (u ∘ σ) - B (u ∘ σ) = A u - B u; rw [hA,hB]
  have hz : (∑ u, C u ^ 2) = 0 := by
    calc
      _ = wordPairing C A - wordPairing C B := by
        unfold wordPairing
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro u _
        dsimp [C]
        ring
      _ = 0 := sub_eq_zero.mpr (h C hC)
  funext u
  have hu : C u ^ 2 ≤ 0 := hz ▸ Finset.single_le_sum
    (f := fun j => C j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ u)
  change (A u - B u)^2 ≤ 0 at hu
  nlinarith

 
theorem symmetrize_append_symmetrize_blocks
    (A : (Fin p → ι) → ℝ) (B : (Fin q → ι) → ℝ) :
    symmetrize (appendTensor (symmetrize A) (symmetrize B)) =
      symmetrize (appendTensor A B) := by
  apply symmetric_array_pairing_ext (symmetric_symmetrize _) (symmetric_symmetrize _)
  intro C hC
  rw [wordPairing_symmetrize_right hC,wordPairing_symmetrize_right hC,
    wordPairing_appendTensor_symmetrize_blocks hC]

end Green17.SymmetricChaos
end
