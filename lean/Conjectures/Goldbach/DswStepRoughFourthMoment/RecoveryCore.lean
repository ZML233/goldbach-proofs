import Conjectures.Goldbach.DswStepRamanujanRoughCoeff
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

section
-- Seat6Pair
namespace Seat6Pair
open Polynomial Finset
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def Valid (a H : ℕ) (A t : K[X]) (z : K[X] × K[X] × K[X]) : Prop :=
  z.1.Monic ∧ z.2.1.Monic ∧ z.1*z.2.1=A ∧ z.1*z.2.2=t ∧ IsCoprime z.2.2 z.2.1 ∧
  z.1.natDegree<H ∧ z.2.1 ∈ Mi.M K (a-z.1.natDegree) ∧
  z.2.2 ∈ Mi.V K (H-z.1.natDegree) ∧ z.2.2≠0

theorem uniq_split (a H : ℕ) (A t : K[X]) (hA : A ∈ Mi.M K a)
    (ht : t ∈ Mi.V K H) (hne : t ≠ 0) :
    ∃! z : K[X] × K[X] × K[X], Valid a H A t z := by
  obtain ⟨hm,hd⟩ := Mi.miff.mp hA
  obtain ⟨V,B,s,hV,hB,h1,h2,h3⟩ := Mi.factor A t hm
  have hs : s≠0 := by intro he; apply hne; rw [← h2,he,mul_zero]
  have hdA : V.natDegree+B.natDegree=a := by rw [← natDegree_mul hV.ne_zero hB.ne_zero,h1,hd]
  have hdt : V.natDegree+s.natDegree=t.natDegree := by rw [← natDegree_mul hV.ne_zero hs,h2]
  have htN : t.natDegree < H := (natDegree_lt_iff_degree_lt hne).mpr (Mi.memV.mp ht)
  refine ⟨(V,B,s), ⟨hV,hB,h1,h2,h3,by dsimp;omega,Mi.miff.mpr ⟨hB,by dsimp;omega⟩,
    Mi.memV.mpr ((natDegree_lt_iff_degree_lt hs).mp (by dsimp;omega)),hs⟩,?_⟩
  rintro ⟨V',B',s'⟩ ⟨hV',hB',h1',h2',h3',_⟩
  obtain ⟨he₁,he₂,he₃⟩ := Mi.unique V B s V' B' s' hV hV' hB (h1.trans h1'.symm)
    (h2.trans h2'.symm) h3 h3'
  subst V'; subst B'; subst s';rfl

end Seat6Pair
end
section
-- Seat6Partition
noncomputable section
open Polynomial Finset
open scoped Classical
namespace Seat6Partition
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
abbrev Poly := Polynomial K
def rows (K : Type) [Field K] [Fintype K] [DecidableEq K] (a H : ℕ) :=
  (Mi.M K a) ×ˢ ((Mi.V K H).erase 0)
def slices (K : Type) [Field K] [Fintype K] [DecidableEq K] (a H : ℕ) :=
  ((range H).biUnion fun v => (Mi.M K v) ×ˢ ((Mi.M K (a-v)) ×ˢ ((Mi.V K (H-v)).erase 0))).filter
    (fun z => IsCoprime z.2.2 z.2.1)
def undo (z : Polynomial K × Polynomial K × Polynomial K) := (z.1*z.2.1,z.1*z.2.2)

theorem maps_in {a H : ℕ} (hH : H ≤ a) {z : Polynomial K × Polynomial K × Polynomial K}
    (hz : z ∈ slices K a H) :
    (undo z ∈ rows K a H) ∧ Seat6Pair.Valid a H (undo z).1 (undo z).2 z := by
  obtain ⟨⟨v,hvr,hm⟩,hcop⟩ := (show (∃ v ∈ range H,
      z ∈ (Mi.M K v) ×ˢ ((Mi.M K (a-v)) ×ˢ ((Mi.V K (H-v)).erase 0))) ∧ _ by
        simpa only [slices,mem_filter,mem_biUnion] using hz)
  obtain ⟨hV,hB,hSne,hS⟩ := (show z.1 ∈ Mi.M K v ∧ z.2.1 ∈ Mi.M K (a-v) ∧
      z.2.2≠0 ∧ z.2.2 ∈ Mi.V K (H-v) by simpa only [mem_product,mem_erase] using hm)
  have hvH := mem_range.mp hvr
  obtain ⟨hVm,hVd⟩ := Mi.miff.mp hV
  obtain ⟨hBm,hBd⟩ := Mi.miff.mp hB
  have hsd := (natDegree_lt_iff_degree_lt hSne).mpr (Mi.memV.mp hS)
  have hnon := mul_ne_zero hVm.ne_zero hSne
  have hprod : z.1*z.2.2 ∈ Mi.V K H := by
    apply Mi.memV.mpr
    apply (natDegree_lt_iff_degree_lt hnon).mp
    rw [natDegree_mul hVm.ne_zero hSne,hVd];omega
  constructor
  · refine mem_product.mpr ⟨Mi.miff.mpr ⟨hVm.mul hBm,?_⟩,mem_erase.mpr ⟨hnon,hprod⟩⟩
    dsimp [undo];rw [natDegree_mul hVm.ne_zero hBm.ne_zero,hVd,hBd];omega
  · refine ⟨hVm,hBm,rfl,rfl,hcop,?_,?_,?_,hSne⟩ <;> rw [hVd] <;> assumption

theorem sum_partition {T : Type*} [AddCommMonoid T] (a H : ℕ) (hH : H ≤ a)
    (F : Polynomial K × Polynomial K → T) :
    ∑ z ∈ slices K a H, F (undo z) = ∑ u ∈ rows K a H, F u := by
  classical
  apply Finset.sum_bij (fun z _ => undo z)
  · exact fun z hz => (maps_in hH hz).1
  · intro z hz z' hz' he
    have hU := (maps_in hH hz).1
    obtain ⟨hma,htne,ht⟩ := (show (undo z).1 ∈ Mi.M K a ∧ (undo z).2≠0 ∧
      (undo z).2 ∈ Mi.V K H by simpa only [rows,mem_product,mem_erase] using hU)
    exact (Seat6Pair.uniq_split a H _ _ hma ht htne).unique (maps_in hH hz).2 (by
      rw [he];exact (maps_in hH hz').2)
  · rintro ⟨A,t⟩ hu
    obtain ⟨hm,hne,ht⟩ := (show A ∈ Mi.M K a ∧ t≠0 ∧ t ∈ Mi.V K H by
      simpa only [rows,mem_product,mem_erase] using hu)
    obtain ⟨z,hz,_⟩ := Seat6Pair.uniq_split a H A t hm ht hne
    obtain ⟨hVm,hBm,h₁,h₂,hco,hvH,hB,hs,hn⟩ := hz
    refine ⟨z,mem_filter.mpr ⟨mem_biUnion.mpr ⟨_,mem_range.mpr hvH,
      mem_product.mpr ⟨Mi.miff.mpr ⟨hVm,rfl⟩,mem_product.mpr ⟨hB,mem_erase.mpr ⟨hn,hs⟩⟩⟩⟩,hco⟩,
      Prod.ext h₁ h₂⟩
  · exact fun _ _ => rfl
end Seat6Partition
end
end
section
-- Seat6ByDegree
namespace Seat6ByDegree
noncomputable section
open Polynomial Finset
open scoped Classical
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
theorem unfold_slices (a H : ℕ) (F : K[X] × K[X] × K[X] → ℂ) :
    ∑ z ∈ Seat6Partition.slices K a H, F z =
    ∑ v ∈ range H, ∑ V ∈ Mi.M K v, ∑ A ∈ Mi.M K (a-v), ∑ t ∈ (Mi.V K (H-v)).erase 0,
      if IsCoprime t A then F (V,A,t) else 0 := by
  classical
  unfold Seat6Partition.slices
  rw [sum_filter,sum_biUnion]
  · simp only [sum_product]
  · intro i hi j hj hij
    apply disjoint_left.mpr
    intro z h1 h2
    exact hij ((Mi.miff.mp (mem_product.mp h1).1).2.symm.trans (Mi.miff.mp (mem_product.mp h2).1).2)
end
end Seat6ByDegree
end
section
-- Seat6ReducedResidue

noncomputable section
open Polynomial
namespace Seat6ReducedResidue
variable {K : Type} [Field K] [DecidableEq K]

theorem remainder_diff (x c : K[X]) : c ∣ x - x % c := by
  refine ⟨x / c, ?_⟩
  rw [EuclideanDomain.mod_eq_sub_mul_div]; ring

theorem div_bezout (B V W c : K[X]) (h : B*V+W*c=1) : c ∣ B*V-1 := by
  refine ⟨-W,?_⟩
  rw [← h]; ring

theorem mul_rem_cancel (B V z c : K[X]) (hc : c ≠ 0)
    (hz : z.degree<c.degree) (inv : c ∣ B*V-1) :
    (B*((V*z) % c)) % c=z := by
  have hreduce : (B*((V*z) % c)) % c=(B*V*z) % c := by
    symm
    apply Polynomial.mod_eq_of_dvd_sub
    convert dvd_mul_of_dvd_right (remainder_diff (V*z) c) B using 1 <;> ring
  rw [hreduce]
  calc
    (B*V*z) % c = z % c := Polynomial.mod_eq_of_dvd_sub (by
      convert dvd_mul_of_dvd_left inv z using 1 <;> ring)
    _ = z := (Polynomial.mod_eq_self_iff hc).mpr hz

def reducedResidues (c : K[X]) := {z : K[X] // z.degree<c.degree}

noncomputable def mulPerm (V c : K[X]) (hc : c ≠ 0) (hVc : IsCoprime V c) :
    Equiv.Perm (reducedResidues c) := by
  let B : K[X] := Classical.choose hVc
  let W := Classical.choose (Classical.choose_spec hVc)
  have hW : B*V+W*c=1 := Classical.choose_spec (Classical.choose_spec hVc)
  have inv : c ∣ B*V-1 := div_bezout B V W c hW
  exact { toFun := fun z => ⟨(V*z.val) % c, Polynomial.degree_mod_lt _ hc⟩
          invFun := fun z => ⟨(B*z.val) % c, Polynomial.degree_mod_lt _ hc⟩
          left_inv := fun z => Subtype.ext (mul_rem_cancel B V z.val c hc z.property inv)
          right_inv := fun z => Subtype.ext (mul_rem_cancel V B z.val c hc z.property (mul_comm B V ▸ inv)) }

end Seat6ReducedResidue
end
end
section
-- Seat6FiniteRow
namespace Seat6FiniteRow
open Polynomial Finset
open scoped Classical
open Seat6ReducedResidue
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem coprime_of_inverse (V A z c : K[X]) (h : c ∣ V*A*z-1) : IsCoprime V c := by
  obtain ⟨k,hk⟩ := h
  refine ⟨A*z,-k,?_⟩
  calc
    (A*z)*V+(-k)*c = V*A*z-c*k := by ring
    _ = 1 := by rw [← hk]; ring

theorem reduced_inverse_iff (V A z c : K[X]) :
    c ∣ (V*A)*z - 1 ↔ c ∣ A*((V*z) % c)-1 := by
  have hd := dvd_mul_of_dvd_right (remainder_diff (V*z) c) A
  have hEq : (V*A)*z-1=(A*((V*z) % c)-1)+A*(V*z-(V*z) % c) := by ring
  rw [hEq]
  exact dvd_add_left hd

theorem finite_inverse_reindex (V A c : K[X]) (r : ℕ) (hc : c.Monic)
    (hr : c.natDegree=r) (hv : IsCoprime V c) (F : K[X] → ℂ) :
    ∑ z ∈ (Mi.V K r).filter (fun z => c ∣ (V*A)*z-1), F ((V*z) % c) =
    ∑ w ∈ (Mi.V K r).filter (fun w => c ∣ A*w-1), F w := by
  classical
  obtain ⟨B,W,hBW⟩ := hv
  have hBV := div_bezout B V W c hBW
  have hVB : c ∣ V*B-1 := by simpa [mul_comm] using hBV
  have hdeg : c.degree=(r : WithBot ℕ) := (degree_eq_natDegree hc.ne_zero).trans (by rw [hr])
  have win (z : K[X]) : z % c ∈ Mi.V K r := Mi.memV.mpr ((Polynomial.degree_mod_lt z hc.ne_zero).trans_eq hdeg)
  have low {z : K[X]} (hz : z ∈ Mi.V K r) : z.degree<c.degree := by rw [hdeg]; exact Mi.memV.mp hz
  apply Finset.sum_nbij' (fun z => (V*z) % c) (fun w => (B*w) % c)
  · intro z hz
    have hm := (mem_filter.mp hz).2
    exact mem_filter.mpr ⟨win _, (reduced_inverse_iff V A z c).mp hm⟩
  · intro w hw
    obtain ⟨hm,hd⟩ := mem_filter.mp hw
    refine mem_filter.mpr ⟨win _, (reduced_inverse_iff V A _ c).mpr ?_⟩
    rwa [mul_rem_cancel V B w c hc.ne_zero (low hm) hVB]
  · intro z hz
    exact mul_rem_cancel B V z c hc.ne_zero (low (mem_filter.mp hz).1) hBV
  · intro w hw
    exact mul_rem_cancel V B w c hc.ne_zero (low (mem_filter.mp hw).1) hVB
  · intro z hz
    rfl
end Seat6FiniteRow
end
section
-- Seat6SliceWeights
noncomputable section
open Polynomial UniqueFactorizationMonoid
open scoped Classical
namespace Seat6SliceWeights
variable {K : Type} [Field K]
def mask (V : K[X]) (f : K[X] → ℂ) (P : K[X]) : ℂ := by
  classical exact if P ∣ V then 0 else f P

lemma maskedBound (V : K[X]) (f : K[X] → ℂ) (hf : ∀ P, ‖f P‖≤1) (P : K[X]) :
    ‖mask V f P‖≤1 := by
  classical
  by_cases h : P∣V <;> simp [mask,h,hf]

lemma maskWeight (V A : K[X]) (f : K[X] → ℂ) (ha : A≠0) :
    ((normalizedFactors A).map (mask V f)).prod =
      (if IsRelPrime A V then ((normalizedFactors A).map f).prod else 0) := by
  classical
  by_cases h : IsRelPrime A V
  · rw [if_pos h]
    congr 1
    refine Multiset.map_congr rfl ?_
    intro p hp
    have hnd : ¬ p ∣ V := fun hpV => (prime_of_normalized_factor p hp).not_isUnit
      (h (dvd_of_mem_normalizedFactors hp) hpV)
    simp [mask,hnd]
  · rw [if_neg h]
    rw [isRelPrime_iff_no_prime_factors ha] at h
    push_neg at h
    obtain ⟨p,hpA,hpV,hip⟩ := h
    obtain ⟨P,hP,hAssoc⟩ := exists_mem_normalizedFactors_of_dvd ha hip.irreducible hpA
    have hPv : P ∣ V := hAssoc.dvd_iff_dvd_left.mp hpV
    apply Multiset.prod_eq_zero
    exact Multiset.mem_map.mpr ⟨P,hP,by simp [mask,hPv]⟩

lemma degreeType_split (V A : K[X]) (hv : V≠0) (ha : A≠0) :
    (normalizedFactors (V*A)).map Polynomial.natDegree =
      (normalizedFactors V).map Polynomial.natDegree + (normalizedFactors A).map Polynomial.natDegree := by
  rw [normalizedFactors_mul hv ha,Multiset.map_add]

end Seat6SliceWeights
end
end
section
-- Seat6MaskContext
noncomputable section
open Polynomial UniqueFactorizationMonoid Seat6SliceWeights
open scoped Classical
namespace Seat6MaskContext
variable {K : Type} [Field K] [DecidableEq K]
lemma maskWeight (V A : K[X]) (f : K[X] → ℂ) (ha : A≠0) :
    ((normalizedFactors A).map (mask V f)).prod =
      (if IsRelPrime A V then ((normalizedFactors A).map f).prod else 0) := by
  classical
  by_cases h : IsRelPrime A V
  · rw [if_pos h]
    congr 1
    refine Multiset.map_congr rfl ?_
    intro p hp
    have hnd : ¬ p ∣ V := fun hpV => (prime_of_normalized_factor p hp).not_isUnit
      (h (dvd_of_mem_normalizedFactors hp) hpV)
    simp [mask,hnd]
  · rw [if_neg h]
    rw [isRelPrime_iff_no_prime_factors ha] at h
    push_neg at h
    obtain ⟨p,hpA,hpV,hip⟩ := h
    obtain ⟨P,hP,hAssoc⟩ := exists_mem_normalizedFactors_of_dvd ha hip.irreducible hpA
    have hPv : P ∣ V := hAssoc.dvd_iff_dvd_left.mp hpV
    apply Multiset.prod_eq_zero
    exact Multiset.mem_map.mpr ⟨P,hP,by simp [mask,hPv]⟩


end Seat6MaskContext
end
end
section
-- Seat6Phase

noncomputable section
open Polynomial
namespace Seat6GcdRow
variable {K : Type} [Field K] [DecidableEq K]

theorem remainder_diff (x c : K[X]) : c ∣ x - x % c := by
  refine ⟨x / c, ?_⟩
  rw [EuclideanDomain.mod_eq_sub_mul_div]; ring

theorem reduced_inverse_iff (V A z c : K[X]) :
    c ∣ (V*A)*z - 1 ↔ c ∣ A*((V*z) % c)-1 := by
  have hd := dvd_mul_of_dvd_right (remainder_diff (V*z) c) A
  have hEq : (V*A)*z-1=(A*((V*z) % c)-1)+A*(V*z-(V*z) % c) := by ring
  rw [hEq]
  exact dvd_add_left hd

theorem reduced_norm_phase (ψ : K → ℂ) (w t z V c : K[X]) :
    Mi.E ψ c (w*(V*t)*z) = Mi.E ψ c (w*t*((V*z) % c)) := by
  have h : (w*(V*t)*z) % c = (w*t*((V*z) % c)) % c := by
    apply Polynomial.mod_eq_of_dvd_sub
    rw [show w*(V*t)*z - w*t*((V*z) % c) = (w*t)*(V*z-(V*z) % c) by ring]
    exact dvd_mul_of_dvd_right (remainder_diff (V*z) c) (w*t)
  simpa only [Mi.E,h]

theorem reduced_den_phase (ψ : K → ℂ) (u t V A : K[X]) (d H v : ℕ)
    (hv : v ≤ H) (hH : H ≤ d) (hV : V.Monic) (hA : A.Monic) :
    Mi.E ψ (V*A) (X^(d-H)*u*(V*t)) =
      Mi.E ψ A (X^(d-v-(H-v))*u*t) := by
  rw [show d-v-(H-v)=d-H by omega]
  rw [show X^(d-H)*u*(V*t)=V*(X^(d-H)*u*t) by ring]
  exact Mi.liftE ψ V A _ hV hA

theorem reduced_top_digit (V t : K[X]) (H v : ℕ) (hv : v < H)
    (hV : V.Monic) (hd : V.natDegree=v) (ht : t.natDegree<H-v) :
    (V*t).coeff (H-1)=t.coeff (H-v-1) := by
  rw [show H-1=v+(H-v-1) by omega, ← hd,
      coeff_mul_add_eq_of_natDegree_le (le_refl _) (by omega), hV.coeff_natDegree, one_mul]

theorem common_squarefree_weight (f : K[X] → ℂ) (V A : K[X]) (hV : V ≠ 0) (hA : A ≠ 0) :
    ((UniqueFactorizationMonoid.normalizedFactors (V*A)).map f).prod =
    ((UniqueFactorizationMonoid.normalizedFactors V).map f).prod *
    ((UniqueFactorizationMonoid.normalizedFactors A).map f).prod := by
  rw [UniqueFactorizationMonoid.normalizedFactors_mul hV hA, Multiset.map_add, Multiset.prod_add]

def saving (a H r j : ℝ) := min (4*H) (min (2*(a+H)-r) (max 0 (r+H-a+j)))

theorem saving_shift (a H r j v : ℝ) (hv : 0 ≤ v) :
    saving a H r j - 4*v ≤ saving (a-v) (H-v) r j := by
  unfold saving
  have h1 := min_le_left (4*H) (min (2*(a+H)-r) (max 0 (r+H-a+j)))
  have h2 := (min_le_right (4*H) _).trans (min_le_left (2*(a+H)-r) (max 0 (r+H-a+j)))
  have h3 := (min_le_right (4*H) _).trans (min_le_right (2*(a+H)-r) (max 0 (r+H-a+j)))
  refine le_min (by linarith only [h1]) (le_min (by linarith only [h2]) ?_)
  rw [show r+(H-v)-(a-v)+j=r+H-a+j by ring]
  linarith only [h3,hv]

end Seat6GcdRow
end
end
section
-- Seat6PrimitiveRow
noncomputable section
namespace Seat6PrimitiveRow
open Polynomial Finset UniqueFactorizationMonoid
open scoped Classical
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
def dt (A : K[X]) := (normalizedFactors A).map Polynomial.natDegree
def W (f : K[X] → ℂ) (A : K[X]) := ((normalizedFactors A).map f).prod

def term (ψ : K → ℂ) (f : K[X] → ℂ) (b : K → ℂ) (a H r : ℕ)
    (ds : Multiset ℕ) (u c w A t : K[X]) : ℂ :=
  if Squarefree A ∧ dt A = ds then
    W f A * b (t.coeff (H-1)) * Mi.E ψ A (X^(a-H)*u*t) *
      ∑ z ∈ (Mi.V K r).filter (fun z => c ∣ A*z-1), Mi.E ψ c (w*t*z)
  else 0

theorem term_descent (ψ : K → ℂ) (f : K[X] → ℂ) (b : K → ℂ) (a H v r : ℕ)
    (ds : Multiset ℕ) (u c w V A t : K[X]) (hV : V.Monic) (hvd : V.natDegree=v)
    (hA : A.Monic) (hc : c.Monic) (hcd : c.natDegree = r)
    (hv : v<H) (ha : H≤a) (ht : t.natDegree < H-v) :
    term ψ f b a H r ds u c w (V*A) (V*t) =
    if Squarefree V ∧ dt V ≤ ds ∧ IsCoprime V c then
      W f V * term ψ (Seat6SliceWeights.mask V f) b (a-v) (H-v) r (ds-dt V) u c w A t
    else 0 := by
  classical
  have hdt : dt (V*A) = dt V + dt A := by
    simp only [dt,normalizedFactors_mul hV.ne_zero hA.ne_zero,Multiset.map_add]
  have htiff : dt (V*A)=ds ↔ dt V≤ds ∧ dt A=ds-dt V := by
    rw [hdt]
    constructor
    · rintro rfl
      exact ⟨le_add_of_nonneg_right zero_le, (add_tsub_cancel_left _ _).symm⟩
    · rintro ⟨h,h'⟩
      rw [h',add_tsub_cancel_of_le h]
  have hsq : Squarefree (V*A) ↔ IsRelPrime A V ∧ Squarefree V ∧ Squarefree A := by
    rw [squarefree_mul_iff,@isRelPrime_comm _ _ V A]
  by_cases hcop : IsCoprime V c
  · have hz :
        (∑ z ∈ (Mi.V K r).filter (fun z => c ∣ (V*A)*z-1), Mi.E ψ c (w*(V*t)*z)) =
        ∑ z ∈ (Mi.V K r).filter (fun z => c ∣ A*z-1), Mi.E ψ c (w*t*z) := by
      simp_rw [Seat6GcdRow.reduced_norm_phase]
      exact Seat6FiniteRow.finite_inverse_reindex V A c r hc hcd hcop (fun z => Mi.E ψ c (w*t*z))
    have hw : W (Seat6SliceWeights.mask V f) A = if IsRelPrime A V then W f A else 0 :=
      Seat6MaskContext.maskWeight V A f hA.ne_zero
    have hweight : W f (V*A) = W f V * W f A :=
      Seat6GcdRow.common_squarefree_weight f V A hV.ne_zero hA.ne_zero
    unfold term
    simp only [hsq,htiff,hweight,hw,hz,Seat6GcdRow.reduced_den_phase ψ u t V A a H v hv.le ha hV hA,
        Seat6GcdRow.reduced_top_digit V t H v hv hV hvd ht]
    by_cases hs : Squarefree V <;> by_cases hd : dt V≤ds <;> by_cases hA : Squarefree A <;>
      by_cases hB : dt A = ds-dt V <;> by_cases hC : IsRelPrime A V <;>
      simp [hs,hd,hA,hB,hC,hcop,mul_assoc]
  · have hz : (∑ z ∈ (Mi.V K r).filter (fun z => c ∣ (V*A)*z-1), Mi.E ψ c (w*(V*t)*z))=0 := by
      apply Finset.sum_eq_zero; intro z h
      exact (hcop (Seat6FiniteRow.coprime_of_inverse V A z c (mem_filter.mp h).2)).elim
    simp [term,hz,hcop]
end Seat6PrimitiveRow
end
end
section
-- Seat6ExactRow
noncomputable section
namespace Seat6ExactRow
open Polynomial Finset Seat6PrimitiveRow
open scoped Classical
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
def raw (ψ : K → ℂ) (f : K[X] → ℂ) (b : K → ℂ) (a H r : ℕ)
    (ds : Multiset ℕ) (u c w : K[X]) : ℂ :=
  ∑ A ∈ Mi.M K a, ∑ t ∈ (Mi.V K H).erase 0, term ψ f b a H r ds u c w A t
def prim (ψ : K → ℂ) (f : K[X] → ℂ) (b : K → ℂ) (a H r : ℕ)
    (ds : Multiset ℕ) (u c w : K[X]) : ℂ :=
  ∑ A ∈ Mi.M K a, ∑ t ∈ (Mi.V K H).erase 0, if IsCoprime t A then term ψ f b a H r ds u c w A t else 0

theorem exact_row_recovery (ψ : K → ℂ) (f : K[X] → ℂ) (b : K → ℂ) (a H r : ℕ)
    (ds : Multiset ℕ) (u c w : K[X]) (hHa : H ≤ a) (hc : c ∈ Mi.M K r) :
    raw ψ f b a H r ds u c w =
    ∑ v ∈ range H, ∑ V ∈ Mi.M K v,
      if Squarefree V ∧ dt V ≤ ds ∧ IsCoprime V c then
        W f V * prim ψ (Seat6SliceWeights.mask V f) b (a-v) (H-v) r (ds-dt V) u c w else 0 := by
  classical
  let F : K[X] × K[X] → ℂ := fun z => term ψ f b a H r ds u c w z.1 z.2
  have hf : raw ψ f b a H r ds u c w = ∑ z ∈ Seat6Partition.rows K a H, F z := by
    simp only [raw,Seat6Partition.rows,sum_product,F]
  rw [hf,← Seat6Partition.sum_partition a H hHa F,Seat6ByDegree.unfold_slices]
  apply sum_congr rfl
  intro v hv
  apply sum_congr rfl
  intro V hV
  obtain ⟨hVm,hVd⟩ := Mi.miff.mp hV
  obtain ⟨hcm,hcd⟩ := Mi.miff.mp hc
  have key (A t : K[X]) (hA : A∈Mi.M K (a-v)) (ht : t∈(Mi.V K (H-v)).erase 0) :
      F (Seat6Partition.undo (V,A,t)) =
        (if Squarefree V ∧ dt V≤ds ∧ IsCoprime V c then W f V *
          term ψ (Seat6SliceWeights.mask V f) b (a-v) (H-v) r (ds-dt V) u c w A t else 0) :=
    term_descent ψ f b a H v r ds u c w V A t hVm hVd (Mi.miff.mp hA).1 hcm hcd
      (mem_range.mp hv) hHa ((natDegree_lt_iff_degree_lt (mem_erase.mp ht).1).mpr (Mi.memV.mp (mem_erase.mp ht).2))
  by_cases hg : Squarefree V ∧ dt V ≤ ds ∧ IsCoprime V c
  · simp only [if_pos hg,prim,mul_sum]
    apply sum_congr rfl; intro A hA
    apply sum_congr rfl; intro t ht
    by_cases h : IsCoprime t A
    · simp only [h,if_true]; simpa only [if_pos hg] using key A t hA ht
    · simp [h]
  · rw [if_neg hg]
    apply sum_eq_zero; intro A hA
    apply sum_eq_zero; intro t ht
    by_cases h : IsCoprime t A
    · simp only [h,if_true];simpa only [if_neg hg] using key A t hA ht
    · simp [h]
end Seat6ExactRow
end
end
section
-- Seat6FrozenRows
noncomputable section
namespace Seat6FrozenRows
open Polynomial Finset Seat6PrimitiveRow Seat6ExactRow
open scoped Classical
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
def official (primitive : Bool) (ψ : K → ℂ) (f : K[X] → ℂ) (b : K → ℂ) (a H r : ℕ)
    (ds : Multiset ℕ) (u c w : K[X]) : ℂ :=
  ∑ A ∈ (Mi.M K a).filter (fun A => Squarefree A ∧ dt A=ds),
    ∑ z ∈ (Mi.V K r).filter (fun z => c ∣ A*z-1),
      ∑ t ∈ ((Mi.V K H).erase 0).filter (fun t => primitive=true → IsCoprime t A),
        W f A * b (t.coeff (H-1)) * Mi.E ψ c (w*t*z) * Mi.E ψ A (X^(a-H)*u*t)

theorem work_eq_official (primitive : Bool) (ψ : K → ℂ) (f : K[X] → ℂ) (b : K → ℂ) (a H r : ℕ)
    (ds : Multiset ℕ) (u c w : K[X]) :
    (if primitive then prim ψ f b a H r ds u c w else raw ψ f b a H r ds u c w) =
      official primitive ψ f b a H r ds u c w := by
  classical
  have row (A : K[X]) (S : Finset K[X]) (h : Squarefree A ∧ dt A=ds) :
      (∑ t ∈ S, term ψ f b a H r ds u c w A t) =
      ∑ z ∈ (Mi.V K r).filter (fun z => c ∣ A*z-1), ∑ t ∈ S,
        W f A * b (t.coeff (H-1)) * Mi.E ψ c (w*t*z) * Mi.E ψ A (X^(a-H)*u*t) := by
    symm
    rw [sum_comm]
    apply sum_congr rfl; intro t ht
    simp only [term,if_pos h,mul_sum]
    apply sum_congr rfl; intro z hz; ring
  cases primitive
  · simp only [Bool.false_eq_true,ite_false,official,false_implies,filter_true_of_mem,raw]
    conv_rhs => rw [sum_filter]
    apply sum_congr rfl; intro A hA
    by_cases h : Squarefree A ∧ dt A=ds
    · simpa [h] using row A ((Mi.V K H).erase 0) h
    · simp [term,h]
  · simp only [Bool.true_eq,true_implies,ite_true,prim,official]
    conv_rhs => rw [sum_filter]
    apply sum_congr rfl; intro A hA
    by_cases h : Squarefree A ∧ dt A=ds
    · rw [if_pos h]
      have he := row A (((Mi.V K H).erase 0).filter (fun t => IsCoprime t A)) h
      conv_lhs at he => rw [sum_filter]
      exact he
    · simp [term,h]
end Seat6FrozenRows
end
end
section
-- Seat6Budget
namespace Seat6Budget
lemma perSlice (q delta tau tau' v : ℝ) (hq : 1 ≤ q) (hτ : tau-4*v ≤ tau') :
    ((q ^ (-2*v))^4 * q^(delta-tau')) ≤ q^(delta-tau) / (q^v)^4 := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  apply (le_div_iff₀ (pow_pos (Real.rpow_pos_of_pos hq0 _) 4)).mpr
  rw [←Real.rpow_mul_natCast hq0.le,←Real.rpow_mul_natCast hq0.le,←Real.rpow_add hq0,←Real.rpow_add hq0]
  apply Real.rpow_le_rpow_of_exponent_le hq
  norm_num
  linarith only [hτ]
end Seat6Budget
end
section
-- Seat6Loss
noncomputable section
namespace Seat6Loss
def exponent (a H r j : ℕ) (delta : ℝ) : ℝ :=
  4*((a:ℝ)+(H:ℝ)) + r + j + delta - Seat6GcdRow.saving a H r j
theorem byDegree (q delta : ℝ) (a H r j v : ℕ) (hq : 1 ≤ q) (hv : v ≤ H) (hH : H ≤ a) :
    q ^ exponent (a-v) (H-v) r j delta ≤
      q ^ exponent a H r j delta / (q^v)^4 := by
  have hq0 := lt_of_lt_of_le zero_lt_one hq
  have hqv : 0 < (q^v)^4 := pow_pos (pow_pos hq0 _) _
  apply (le_div_iff₀ hqv).mpr
  rw [← Real.rpow_natCast q v, ← Real.rpow_mul_natCast hq0.le, ← Real.rpow_add hq0]
  apply Real.rpow_le_rpow_of_exponent_le hq
  unfold exponent
  rw [Nat.cast_sub (hv.trans hH),Nat.cast_sub hv]
  have h := Seat6GcdRow.saving_shift (a:ℝ) (H:ℝ) (r:ℝ) (j:ℝ) (v:ℝ) (Nat.cast_nonneg _)
  norm_num
  linarith only [h]
end Seat6Loss
end
end
section
-- Seat6Normalize
open Filter
open scoped Topology
namespace Seat6Normalize
theorem cost_eventually {q e : ℝ} (hq : 1<q) (he : 0<e) :
    ∃ M:ℕ, ∀ n≥M, (n:ℝ)^4 ≤ q^(e*n) := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 4 (Real.one_lt_rpow hq he)).eventually_lt_const (show (0:ℝ)<1 by norm_num)
  obtain ⟨M,hM⟩ := eventually_atTop.1 h
  refine ⟨M,fun n hn => ?_⟩
  have hh := (div_lt_iff₀ (pow_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hq) e) n)).mp (hM n hn)
  simpa [Real.rpow_mul_natCast (zero_lt_one.trans hq).le] using hh.le
theorem unscale {q E delta : ℝ} (hq : 0<q) (a H r j : ℕ) :
    E / q^(4*(a+H)+r+j) ≤ q^(delta-Seat6GcdRow.saving a H r j) ↔
    E ≤ q^Seat6Loss.exponent a H r j delta := by
  rw [div_le_iff₀ (pow_pos hq _), ←Real.rpow_natCast q (4*(a+H)+r+j), ←Real.rpow_add hq]
  congr 2
  unfold Seat6Loss.exponent
  push_cast
  ring
theorem absorb {q e : ℝ} (hq : 0<q) (a H r j n : ℕ) (hH : H≤n)
    (hc : (n:ℝ)^4≤q^((e/2)*n)) :
    (H:ℝ)^4 * q^Seat6Loss.exponent a H r j ((e/2)*n) ≤
      q^Seat6Loss.exponent a H r j (e*n) := by
  have h : (H:ℝ)^4≤q^((e/2)*n) :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hH) 4).trans hc
  calc
    _ ≤ q^((e/2)*n) * q^Seat6Loss.exponent a H r j ((e/2)*n) :=
      mul_le_mul_of_nonneg_right h (Real.rpow_pos_of_pos hq _).le
    _ = _ := by rw [← Real.rpow_add hq];congr 1;unfold Seat6Loss.exponent;ring
end Seat6Normalize
end
section
-- Seat6Moment

noncomputable section
open Finset
namespace Seat6Gcd
lemma real_sq_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i)^2 ≤ (s.card : ℝ) * (∑ i ∈ s, f i^2) := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) f

lemma complex_fourth_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖^4 ≤ (s.card : ℝ)^3 * (∑ i ∈ s, ‖f i‖^4) := by
  have h1 := real_sq_sum_le s (fun i => ‖f i‖)
  have h2 := real_sq_sum_le s (fun i => ‖f i‖^2)
  simp_rw [← pow_mul, show 2*2=4 by decide] at h2
  calc
    ‖∑ i ∈ s, f i‖^4 ≤ (∑ i ∈ s, ‖f i‖)^4 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ = ((∑ i ∈ s, ‖f i‖)^2)^2 := by ring
    _ ≤ ((s.card : ℝ)*(∑ i ∈ s, ‖f i‖^2))^2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = (s.card:ℝ)^2 * (∑ i ∈ s, ‖f i‖^2)^2 := mul_pow _ _ _
    _ ≤ (s.card:ℝ)^2 * ((s.card:ℝ) * ∑ i ∈ s, ‖f i‖^4) :=
      mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = _ := by ring

lemma grouped_fourth_sum_le {ι β : Type*} (s : Finset ι) (t : ι → Finset β)
    (f : ι → β → ℂ) :
    ‖∑ i ∈ s, ∑ b ∈ t i, f i b‖^4 ≤
      (s.card : ℝ)^3 * ∑ i ∈ s, ((t i).card : ℝ)^3 * ∑ b ∈ t i, ‖f i b‖^4 := by
  refine (complex_fourth_sum_le s _).trans ?_
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => complex_fourth_sum_le (t i) (f i)) (by positivity)

end Seat6Gcd
end
end
section
-- Seat6Transfer
namespace Seat6Gcd
open Finset
noncomputable section
theorem transfer_row_moment {Ω ι γ : Type*}
    (samples : Finset Ω) (I : Finset ι) (G : ι → Finset γ)
    (F : Ω → ι → γ → ℂ) (B : ℝ) (Q : ι → ℝ)
    (hq : ∀ i ∈ I, 0 < Q i) (hc : ∀ i ∈ I, ((G i).card:ℝ) ≤ Q i) (hB : 0 ≤ B)
    (hbudget : ∀ i ∈ I, ∀ g ∈ G i, ∑ e ∈ samples, ‖F e i g‖^4 ≤ B/(Q i)^4) :
    (∑ e ∈ samples, ‖∑ i ∈ I, ∑ g ∈ G i, F e i g‖^4) ≤ (I.card:ℝ)^4 * B := by
  calc
    _ ≤ ∑ e ∈ samples, (I.card:ℝ)^3 *
        ∑ i ∈ I, ((G i).card : ℝ)^3 * ∑ g ∈ G i, ‖F e i g‖^4 :=
          Finset.sum_le_sum (fun e _ => grouped_fourth_sum_le I G (F e))
    _ = (I.card:ℝ)^3 * ∑ i ∈ I, ((G i).card:ℝ)^3 * ∑ g ∈ G i, ∑ e ∈ samples, ‖F e i g‖^4 := by
      rw [← Finset.mul_sum,Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl;intro i hi
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (I.card:ℝ)^3 * ∑ _i ∈ I, B := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum;intro i hi
      have hpos := hq i hi
      have hci := hc i hi
      have hbd : (∑ g ∈ G i, ∑ e ∈ samples, ‖F e i g‖^4) ≤
          (G i).card * (B/(Q i)^4) := by
        simpa [nsmul_eq_mul] using Finset.sum_le_sum (fun g hg => hbudget i hi g hg)
      calc
        _ ≤ ((G i).card:ℝ)^3 * ((G i).card * (B/(Q i)^4)) :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = ((G i).card:ℝ)^4 * (B/(Q i)^4) := by ring
        _ ≤ (Q i)^4 * (B/(Q i)^4) := by
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hci 4) (div_nonneg hB (by positivity))
        _ = B := by field_simp
    _ = _ := by simp [nsmul_eq_mul];ring
end
end Seat6Gcd
end
section
-- Seat6Terminal
noncomputable section
namespace Seat6Terminal
open Polynomial Finset Seat6PrimitiveRow Seat6ExactRow
open scoped Classical
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
lemma coef_bound (f : K[X] → ℂ) (hf : ∀ P, ‖f P‖≤1) (V : K[X]) : ‖W f V‖≤1 := by
  unfold W
  induction UniqueFactorizationMonoid.normalizedFactors V using Multiset.induction_on with
  | empty => simp
  | cons P s ih =>
    simp only [Multiset.map_cons,Multiset.prod_cons,norm_mul]
    exact (mul_le_mul (hf P) ih (norm_nonneg _) zero_le_one).trans (by norm_num)

theorem unrestricted_moment_of_primitive {Ω : Type*} (S : Finset Ω) (u c w : Ω → K[X])
    (ψ : K → ℂ) (f : K[X] → ℂ) (b : K → ℂ) (a H r j : ℕ) (ds : Multiset ℕ)
    (Y delta : ℝ) (hHa : H≤a) (hc : ∀ e∈S, c e ∈ Mi.M K r)
    (hds : ∀ d ∈ ds, Y < (d:ℝ)) (hf : ∀ P, ‖f P‖≤1)
    (hprim : ∀ v<H, ∀ ds' : Multiset ℕ, (∀ d ∈ ds', Y < (d:ℝ)) →
      ∀ f' : K[X] → ℂ, (∀ P, ‖f' P‖≤1) →
      (∑ e∈S, ‖prim ψ f' b (a-v) (H-v) r ds' (u e) (c e) (w e)‖^4)
        ≤ (Fintype.card K:ℝ) ^ Seat6Loss.exponent (a-v) (H-v) r j delta) :
    (∑ e∈S, ‖raw ψ f b a H r ds (u e) (c e) (w e)‖^4)
      ≤ (H:ℝ)^4 * (Fintype.card K:ℝ)^Seat6Loss.exponent a H r j delta := by
  classical
  let q : ℝ := Fintype.card K
  have hq : 1≤q := by
    dsimp [q];exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Fintype.card_ne_zero (α := K)))
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  let B : ℝ := q ^ Seat6Loss.exponent a H r j delta
  have hB : 0≤B := (Real.rpow_pos_of_pos hq0 _).le
  let F (e : Ω) (v : ℕ) (V : K[X]) : ℂ := if Squarefree V ∧ dt V≤ds ∧ IsCoprime V (c e) then
      W f V * prim ψ (Seat6SliceWeights.mask V f) b (a-v) (H-v) r (ds-dt V) (u e) (c e) (w e) else 0
  have heq (e) (he : e∈S) :
      raw ψ f b a H r ds (u e) (c e) (w e) = ∑ v∈range H, ∑ V∈Mi.M K v, F e v V :=
    exact_row_recovery ψ f b a H r ds (u e) (c e) (w e) hHa (hc e he)
  calc
    _ = ∑ e∈S, ‖∑ v∈range H, ∑ V∈Mi.M K v, F e v V‖^4 := by
      apply sum_congr rfl;intro e he;rw [heq e he]
    _ ≤ ((range H).card:ℝ)^4 * B := by
      apply Seat6Gcd.transfer_row_moment S (range H) (Mi.M K) F B (fun v => q^v)
      · exact fun v _ => pow_pos hq0 _
      · intro v _;rw [Mi.cardM];simp [q]
      · exact hB
      · intro v hv V hV
        have hvH := mem_range.mp hv
        have hds' : ∀ d ∈ ds-dt V, Y < (d:ℝ) :=
          fun d hd => hds d (Multiset.mem_of_le (Multiset.sub_le_self _ _) hd)
        let R (e : Ω) := prim ψ (Seat6SliceWeights.mask V f) b (a-v) (H-v) r (ds-dt V) (u e) (c e) (w e)
        calc
          _ ≤ ∑ e∈S, ‖R e‖^4 := by
            apply sum_le_sum; intro e he
            unfold F
            split_ifs
            · apply pow_le_pow_left₀ (norm_nonneg _)
              rw [norm_mul]
              simpa only [one_mul,R] using mul_le_mul_of_nonneg_right (coef_bound f hf V) (norm_nonneg (R e))
            · simp [norm_nonneg]
          _ ≤ q ^ Seat6Loss.exponent (a-v) (H-v) r j delta :=
            hprim v hvH _ hds' _ (Seat6SliceWeights.maskedBound V f hf)
          _ ≤ B/(q^v)^4 := Seat6Loss.byDegree q delta a H r j v hq hvH.le hHa
    _ = _ := by simp only [card_range,B,q]
end Seat6Terminal
end
end
section
-- Seat6Conclude
noncomputable section
namespace Seat6Conclude
open Polynomial Finset Seat6PrimitiveRow Seat6ExactRow Seat6FrozenRows
open scoped Classical
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
def sample (K : Type) [Field K] [Fintype K] [DecidableEq K] (r j : ℕ) :=
  (Mi.V K j) ×ˢ (((Mi.M K r) ×ˢ (Mi.V K r)).filter (fun p => IsCoprime p.2 p.1))
lemma c_mem {r j : ℕ} {x : K[X] × K[X] × K[X]} (hx : x ∈ sample K r j) : x.2.1 ∈ Mi.M K r :=
  (mem_product.mp (mem_filter.mp (mem_product.mp hx).2).1).1
def mass (p : Bool) (ψ : K → ℂ) (f : K[X] → ℂ) (b : K → ℂ) (a H r j : ℕ) (ds : Multiset ℕ) : ℝ :=
  ∑ u∈Mi.V K j, ∑ c∈Mi.M K r, ∑ w∈(Mi.V K r).filter (fun w => IsCoprime w c),
    ‖official p ψ f b a H r ds u c w‖^4
lemma sampled (p : Bool) (ψ : K → ℂ) (f : K[X] → ℂ) (b : K → ℂ) (a H r j : ℕ) (ds : Multiset ℕ) :
    (∑ x∈sample K r j, ‖if p then prim ψ f b a H r ds x.1 x.2.1 x.2.2 else raw ψ f b a H r ds x.1 x.2.1 x.2.2‖^4) =
    mass p ψ f b a H r j ds := by
  simp only [work_eq_official,sample,mass,sum_product,sum_filter]
def claim (p : Bool) (ψ : K → ℂ) (κ : ℝ) := ∀ ε : ℝ, 0<ε →
    ∃ N : ℕ, ∀ n : ℕ, N≤n → ∀ a H r j : ℕ, 1≤H → H≤a → a≤n → 1≤r →
    ∀ ds : Multiset ℕ, (∀ d∈ds, κ*n < (d:ℝ)) →
    ∀ (f : K[X]→ℂ) (b : K→ℂ), (∀ P, ‖f P‖≤1) → (∀ x, ‖b x‖≤1) →
    mass p ψ f b a H r j ds / (Fintype.card K:ℝ)^(4*(a+H)+r+j) ≤
      (Fintype.card K:ℝ)^(ε*n-Seat6GcdRow.saving a H r j)

theorem claim_of_primitive (ψ : K → ℂ) (κ : ℝ) (hprim : claim true ψ κ) : claim false ψ κ := by
  classical
  intro e he
  let q : ℝ := Fintype.card K
  have hq : 1 < q := by dsimp [q];exact_mod_cast (Fintype.one_lt_card (α:=K))
  have hnq := zero_lt_one.trans hq
  have hd : 0 < e/2 := half_pos he
  obtain ⟨N,hN⟩ := hprim (e/2) hd
  obtain ⟨M,hM⟩ := Seat6Normalize.cost_eventually hq hd
  refine ⟨max N M,?_⟩
  intro n hn a H r j hH hHa han hr ds hds f b hf hb
  have hnN : N≤n := (le_max_left _ _).trans hn
  have hnM : M≤n := (le_max_right _ _).trans hn
  apply (Seat6Normalize.unscale hnq a H r j).mpr
  have hlast := Seat6Terminal.unrestricted_moment_of_primitive (sample K r j)
    (fun x=>x.1) (fun x=>x.2.1) (fun x=>x.2.2) ψ f b a H r j ds (κ*n) (e/2*n)
    hHa (fun _ hx => c_mem hx) hds hf (by
      intro v hv ds' hd' f' hf'
      have h := (Seat6Normalize.unscale hnq (a-v) (H-v) r j).mp
        (hN n hnN (a-v) (H-v) r j (by omega) (by omega) (by omega) hr ds' hd' f' b hf' hb)
      simpa only [← sampled true ψ f' b (a-v) (H-v) r j ds',ite_true] using h)
  have hmass := sampled false ψ f b a H r j ds
  simp only [Bool.false_eq_true,ite_false] at hmass
  rw [← hmass]
  exact hlast.trans (Seat6Normalize.absorb hnq a H r j n (hHa.trans han) (hM n hnM))
end Seat6Conclude
end
end
section
-- Seat6FrozenTerminal
noncomputable section
namespace Seat6DSW

def ExactOriginal : Prop := by
  classical
  exact ∀ (K : Type) [Field K] [Fintype K],
    let q := Fintype.card K
    let V := fun n : ℕ => (Finset.univ : Finset (Fin n → K)).image
      (fun x => ∑ i : Fin n, Polynomial.C (x i) * (Polynomial.X : Polynomial K) ^ i.val)
    let M := fun n : ℕ => (V n).image (fun x => Polynomial.X ^ n + x)
    ∀ ψ : K → ℂ, (∀ x y, ψ (x+y) = ψ x * ψ y) → (∀ x, ‖ψ x‖ = 1) → (∃ x, ψ x ≠ 1) →
    let E := fun c x : Polynomial K => ψ ((x % c).coeff (c.natDegree - 1))
    Odd q → ∀ κ ε : ℝ, 0 < κ → κ < 1/10 → 0 < ε →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ a H r j : ℕ, 1 ≤ H → H ≤ a → a ≤ n → 1 ≤ r →
    ∀ ds : Multiset ℕ, (∀ d ∈ ds, κ*n < (d : ℝ)) →
    ∀ (f : Polynomial K → ℂ) (b : K → ℂ), (∀ P, ‖f P‖ ≤ 1) → (∀ x, ‖b x‖ ≤ 1) →
    let fac := fun A : Polynomial K => UniqueFactorizationMonoid.normalizedFactors A
    let den := (M a).filter (fun A => Squarefree A ∧ (fac A).map Polynomial.natDegree = ds)
    let row := fun u c w : Polynomial K =>
      ∑ A ∈ den, ∑ z ∈ (V r).filter (fun z => c ∣ A*z-1), ∑ t ∈ (V H).erase 0,
        ((fac A).map f).prod * b (t.coeff (H-1)) * E c (w*t*z) * E A (Polynomial.X^(a-H)*u*t)
    let τ := min (4*(H : ℝ)) (min (2*((a : ℝ)+H)-r) (max 0 ((r : ℝ)+H-a+j)))
    (∑ u ∈ V j, ∑ c ∈ M r, ∑ w ∈ (V r).filter (fun w => IsCoprime w c), ‖row u c w‖^4) /
      (q : ℝ)^(4*(a+H)+r+j) ≤ Real.rpow (q : ℝ) (ε*n-τ)

def ExactPrimitive : Prop := by
  classical
  exact ∀ (K : Type) [Field K] [Fintype K],
    let q := Fintype.card K
    let V := fun n : ℕ => (Finset.univ : Finset (Fin n → K)).image
      (fun x => ∑ i : Fin n, Polynomial.C (x i) * (Polynomial.X : Polynomial K) ^ i.val)
    let M := fun n : ℕ => (V n).image (fun x => Polynomial.X ^ n + x)
    ∀ ψ : K → ℂ, (∀ x y, ψ (x+y) = ψ x * ψ y) → (∀ x, ‖ψ x‖ = 1) → (∃ x, ψ x ≠ 1) →
    let E := fun c x : Polynomial K => ψ ((x % c).coeff (c.natDegree - 1))
    Odd q → ∀ κ ε : ℝ, 0 < κ → κ < 1/10 → 0 < ε →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ a H r j : ℕ, 1 ≤ H → H ≤ a → a ≤ n → 1 ≤ r →
    ∀ ds : Multiset ℕ, (∀ d ∈ ds, κ*n < (d : ℝ)) →
    ∀ (f : Polynomial K → ℂ) (b : K → ℂ), (∀ P, ‖f P‖ ≤ 1) → (∀ x, ‖b x‖ ≤ 1) →
    let fac := fun A : Polynomial K => UniqueFactorizationMonoid.normalizedFactors A
    let den := (M a).filter (fun A => Squarefree A ∧ (fac A).map Polynomial.natDegree = ds)
    let row := fun u c w : Polynomial K =>
      ∑ A ∈ den, ∑ z ∈ (V r).filter (fun z => c ∣ A*z-1), ∑ t ∈ ((V H).erase 0).filter (fun t => IsCoprime t A),
        ((fac A).map f).prod * b (t.coeff (H-1)) * E c (w*t*z) * E A (Polynomial.X^(a-H)*u*t)
    let τ := min (4*(H : ℝ)) (min (2*((a : ℝ)+H)-r) (max 0 ((r : ℝ)+H-a+j)))
    (∑ u ∈ V j, ∑ c ∈ M r, ∑ w ∈ (V r).filter (fun w => IsCoprime w c), ‖row u c w‖^4) /
      (q : ℝ)^(4*(a+H)+r+j) ≤ Real.rpow (q : ℝ) (ε*n-τ)

set_option maxHeartbeats 1800000 in
theorem frozen_from_primitive (hp : ExactPrimitive) : ExactOriginal := by
  intro K ff ft
  dsimp only
  intro ψ hsum hnorm hchar hodd κ ε hκ hκ' he
  classical
  letI : DecidableEq K := Classical.decEq K
  have hprim : Seat6Conclude.claim true ψ κ := by
    intro e he'
    obtain ⟨N,hN⟩ := hp K ψ hsum hnorm hchar hodd κ e hκ hκ' he'
    refine ⟨N,?_⟩
    intro n hn a H r j h1 h2 h3 h4 ds hds f b hf hb
    have hh := hN n hn a H r j h1 h2 h3 h4 ds hds f b hf hb
    dsimp only at hh
    simp only [Seat6Conclude.mass,Seat6FrozenRows.official,true_implies,Seat6PrimitiveRow.dt,
      Seat6PrimitiveRow.W,Mi.V,Mi.M,Mi.E,Seat6GcdRow.saving]
    convert! hh using 14 <;> first | rfl | apply Subsingleton.elim
  obtain ⟨N,hN⟩ := Seat6Conclude.claim_of_primitive ψ κ hprim ε he
  refine ⟨N,?_⟩
  intro n hn a H r j h1 h2 h3 h4 ds hds f b hf hb
  have hout := hN n hn a H r j h1 h2 h3 h4 ds hds f b hf hb
  simp only [Seat6Conclude.mass,Seat6FrozenRows.official,Bool.false_eq_true,false_implies,
    Seat6PrimitiveRow.dt,Seat6PrimitiveRow.W,Mi.V,Mi.M,Mi.E,Seat6GcdRow.saving,
    Finset.filter_true] at hout
  convert! hout using 14 <;> first | rfl | apply Subsingleton.elim
end Seat6DSW
end
end
