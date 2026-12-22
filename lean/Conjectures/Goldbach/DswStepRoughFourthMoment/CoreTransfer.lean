import Conjectures.Goldbach.DswStepRamanujanRoughCoeff
import Mathlib.Analysis.Real.Sqrt
import Mathlib.RingTheory.PowerSeries.Inverse

section
-- CoreTransfer
open Polynomial Finset
namespace Score5DSW
noncomputable section
open scoped Classical
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def divis (x : Polynomial K) (k : ℕ) := (Mi.M K k).filter (fun A => A ∣ x)

theorem degreeComplement (x : Polynomial K) (hx : x ≠ 0) (k : ℕ) (hk : k ≤ x.natDegree) :
    (divis x k).card = (divis x (x.natDegree-k)).card := by
  classical
  let y := normalize x
  have hy : y.Monic := Polynomial.monic_normalize hx
  have hn : y.natDegree = x.natDegree := by simp [y]
  have flip {i : ℕ} {p : Polynomial K} (hp : p ∈ divis x i) :
      y / p ∈ divis x (x.natDegree - i) ∧ y / (y/p) = p := by
    obtain ⟨hpM,hpd⟩ := mem_filter.mp hp
    obtain ⟨hm,hi⟩ := Mi.miff.mp hpM
    have hpd' : p ∣ y := by simpa [y] using hpd
    have he : p*(y/p) = y := EuclideanDomain.mul_div_cancel' hm.ne_zero hpd'
    have hm' := hm.of_mul_monic_left (he ▸ hy)
    have hd' : p.natDegree + (y/p).natDegree = x.natDegree := by
      rw [← Polynomial.natDegree_mul hm.ne_zero hm'.ne_zero, he, hn]
    constructor
    · apply mem_filter.mpr
      refine ⟨Mi.miff.mpr ⟨hm', by omega⟩, ?_⟩
      have h : y/p ∣ y := ⟨p, by rw [mul_comm,he]⟩
      simpa [y] using h
    · exact (EuclideanDomain.eq_div_of_mul_eq_left hm'.ne_zero he).symm
  let hdeg : x.natDegree-(x.natDegree-k) = k := by omega
  exact card_bij' (fun p _ => y/p) (fun p _ => y/p) (fun _ h => (flip h).1)
    (fun _ h => hdeg ▸ (flip h).1) (fun _ h => (flip h).2) (fun _ h => (flip h).2)

def smooth (D : Polynomial K) (i : ℕ) : ℕ :=
 ((Mi.M K i).filter (fun A => ∀ P : Polynomial K, Irreducible P → P ∣ A → P ∣ D)).card

def summed (ψ : K → ℂ) (D x : Polynomial K) (r : ℕ) : ℂ :=
 (∑ c ∈ (Mi.M K r).filter (fun c => IsCoprime c D),
   ∑ w ∈ (Mi.V K r).filter (fun w => IsCoprime w c), Mi.E ψ c (w*x)) / (Fintype.card K : ℂ)^r

set_option maxHeartbeats 550000 in
theorem normalizedRamanujan (ψ : K → ℂ)
    (ha : ∀ x y, ψ (x+y)=ψ x*ψ y) (hn : ∀ x, ‖ψ x‖=1) (hne : ∃ x, ψ x ≠ 1)
    (D x : Polynomial K) (hD : D ≠ 0) (hx : x ≠ 0) (hDx : IsCoprime D x) (r : ℕ) :
    summed ψ D x r = ∑ i ∈ Finset.range (r+1),
      ((smooth D i : ℂ) / (Fintype.card K : ℂ)^i) *
      (((divis x (r-i)).card : ℂ) - if r-i=0 then 0 else ((divis x ((r-i)-1)).card : ℂ)) := by
  classical
  let q : ℂ := Fintype.card K
  have hq : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold summed
  rw [show (∑ c ∈ (Mi.M K r).filter (fun c => IsCoprime c D),
    ∑ w ∈ (Mi.V K r).filter (fun w => IsCoprime w c), Mi.E ψ c (w*x)) =
    ∑ i ∈ Finset.range (r+1), q^(r-i)*(smooth D i : ℂ)*
      (((divis x (r-i)).card : ℂ) - if i=r then 0 else ((divis x (r-i-1)).card : ℂ)) from
      (by
        let U (i : ℕ) := (Mi.M K i).filter fun a => IsCoprime a D
        let S (i : ℕ) := ∑ b ∈ U i, ∑ v ∈ (Mi.V K i).filter (fun v => IsCoprime v b), Mi.E ψ b (v*x)
        exact Mi.conv q (fun i => ((U i).card:ℂ)) (fun i => (smooth D i:ℂ)) S
          (fun i => ((divis x i).card:ℂ)) (Mi.cardConv D)
          (fun n => (Mi.reidx ψ D x n).trans (Mi.full ψ ha hn hne D x hDx n)) r),
      div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have he : (i=r) ↔ (r-i=0) := by omega
  simp only [he]
  change _ * (q^r)⁻¹ = (_ /q^i) * _
  rw [show q^r = q^(r-i)*q^i by rw [←pow_add,Nat.sub_add_cancel hi']]
  field_simp [hq] <;> ring

theorem bootstrap_absorb (M C t : ℝ) (hM : 0 ≤ M) (hC : 1 ≤ C)
    (ht : C*t ≤ 1/2) (h : M ≤ C * (1 + Real.sqrt M + t*M)) : M ≤ 9*C^2 := by
  have hsq := Real.sq_sqrt hM
  have hs := Real.sqrt_nonneg M
  have htm := mul_le_mul_of_nonneg_right ht hM
  nlinarith [sq_nonneg (Real.sqrt M - 2*C), mul_nonneg (show 0≤C by linarith) (show 0≤C-1 by linarith)]

theorem smooth_zero (D : Polynomial K) : smooth D 0 = 1 := by
  classical
  unfold smooth
  have he : ((Mi.M K 0).filter (fun A => ∀ P : Polynomial K, Irreducible P → P ∣ A → P ∣ D)) = {1} := by
    ext A
    simp only [mem_filter, mem_singleton, Mi.miff]
    constructor
    · intro h; exact eq_one_of_monic_natDegree_zero h.1.1 h.1.2
    · rintro rfl; exact ⟨⟨monic_one,natDegree_one⟩,fun P hP hd => False.elim (hP.not_isUnit (isUnit_of_dvd_one hd))⟩
  simp [he]

theorem rough_support (D : Polynomial K) (k L : ℕ) (hk : 0<k) (hkL : k≤L)
    (hr : ∀ P : Polynomial K, Irreducible P → P ∣ D → L < P.natDegree) : smooth D k = 0 := by
  classical
  unfold smooth
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro A h
  obtain ⟨hm,h⟩ := mem_filter.mp h
  obtain ⟨hm,hk'⟩ := Mi.miff.mp hm
  obtain ⟨P,hP,hPA⟩ := WfDvdMonoid.exists_irreducible_factor
    (Polynomial.not_isUnit_of_natDegree_pos A (by omega)) hm.ne_zero
  have h1 := hr P hP (h P hP hPA)
  have h2 := Polynomial.natDegree_le_of_dvd hPA hm.ne_zero
  omega

def renorm (D : Polynomial K) (i : ℕ) : ℂ := (smooth D i : ℂ) / (Fintype.card K : ℂ)^i
def undo (D : Polynomial K) (h : ℕ) : ℂ :=
    PowerSeries.coeff h ((PowerSeries.mk (renorm D))⁻¹)

theorem undo_convolution (D : Polynomial K) (r : ℕ) :
    (∑ i ∈ Finset.range (r+1), undo D i * renorm D (r-i)) = if r=0 then 1 else 0 := by
  classical
  have h0 : PowerSeries.constantCoeff (PowerSeries.mk (renorm D)) ≠ 0 := by
    simp [PowerSeries.constantCoeff_mk,renorm,smooth_zero]
  have he := congrArg (PowerSeries.coeff (R := ℂ) r)
    (PowerSeries.inv_mul_cancel (PowerSeries.mk (renorm D)) h0)
  simpa only [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_mk, undo, PowerSeries.coeff_one] using he

end
end Score5DSW
end
