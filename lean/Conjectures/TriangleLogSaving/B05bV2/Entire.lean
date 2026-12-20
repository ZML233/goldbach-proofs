import Conjectures.TriangleLogSaving.B05bV2.Local

/-! Gluing, and determination of the full zero divisor of the resulting function. -/

noncomputable section
namespace TLSJoin
open Finset Filter Topology

def Z (s : ℂ) := localZ (disk_cover s).choose s

theorem Z_eq_local {n : ℕ} {s : ℂ} (hn : ready n) (hs : s ∈ disk n) :
    Z s = localZ n s :=
  agree (disk_cover s).choose_spec.1 hn ⟨(disk_cover s).choose_spec.2,hs⟩

theorem Z_near {n : ℕ} {s : ℂ} (hn : ready n) (hs : s ∈ disk n) :
    Z =ᶠ[𝓝 s] localZ n :=
  Filter.Eventually.mono ((disk_open n).mem_nhds hs) fun _ hx => Z_eq_local hn hx

theorem Z_diff : Differentiable ℂ Z := by
  intro s
  obtain ⟨n,hn,hs⟩ := disk_cover s
  exact ((localZ_diff hn).differentiableAt ((disk_open n).mem_nhds hs)).congr_of_eventuallyEq
    (Z_near hn hs)

theorem Z_source {s : ℂ} (hs : s ∈ halfPlane) : Z s = source s :=
  localZ_eq (disk_cover s).choose_spec.1 (disk_cover s).choose_spec.2 hs

theorem Z_zero {s : ℂ} (hs : Z s = 0) : ∃ y, present y ∧ s = rho y := by
  obtain ⟨n,hn,hd⟩ := disk_cover s
  rw [Z_eq_local hn hd,localZ,mul_eq_zero] at hs
  obtain ⟨y,hy,he⟩ := prod_eq_zero_iff.mp (hs.resolve_right (Complex.exp_ne_zero _))
  obtain ⟨i,_,hi⟩ := prefix_mem.mp hy
  exact ⟨y,⟨i,hi⟩,sub_eq_zero.mp he⟩

theorem Z_line {s : ℂ} (hs : Z s = 0) : s.re = 1/2 := by
  obtain ⟨y,_,rfl⟩ := Z_zero hs
  exact rho_re y

theorem Z_one : Z 1 ≠ 0 := by
  intro h
  have := Z_line h
  norm_num at this

def mult (y : ℝ) := analyticOrderNatAt Z (rho y)

theorem simple {y : ℝ} (hy : present y) : mult y = 1 := by
  obtain ⟨n,hn,hd⟩ := disk_cover (rho y)
  have hp := disk_prefix hn hd hy
  have he : analyticOrderAt Z (rho y) = ((1:ℕ) : ℕ∞) := by
    apply ((Z_diff.analyticAt _).analyticOrderAt_eq_natCast (n := 1)).mpr
    refine ⟨fun z => poly ((prefixSet n).erase y) z * Complex.exp (antideriv n z),?_,?_,?_⟩
    · exact ((poly_diff _).analyticAt _).mul
        (((antideriv_diff hn).analyticOnNhd (disk_open n) _ hd).cexp)
    · refine mul_ne_zero (prod_ne_zero_iff.mpr fun z hz => sub_ne_zero.mpr ?_)
        (Complex.exp_ne_zero _)
      exact fun e => (mem_erase.mp hz).1 (rho_inj e.symm)
    · filter_upwards [Z_near hn hd] with z hz
      rw [hz,localZ,pow_one,smul_eq_mul,← mul_assoc,poly,poly,mul_prod_erase _ (fun v => z-rho v) hp]
  rw [mult,analyticOrderNatAt,he]
  simp

theorem Z_present {y : ℝ} : Z (rho y) = 0 ↔ present y := by
  constructor
  · intro h
    obtain ⟨z,hz,he⟩ := Z_zero h
    exact (rho_inj he).symm ▸ hz
  · intro hy
    exact apply_eq_zero_of_analyticOrderNatAt_ne_zero (show mult y ≠ 0 by rw [simple hy]; norm_num)

theorem mult_pos {y : ℝ} : 0 < mult y ↔ present y := by
  refine ⟨fun h => Z_present.mp (apply_eq_zero_of_analyticOrderNatAt_ne_zero h.ne'),fun hy => ?_⟩
  rw [simple hy]
  exact Nat.one_pos

theorem mult_neg (y : ℝ) : mult (-y) = mult y := by
  by_cases hy : present y
  · rw [simple hy,simple ((present_neg y).mpr hy)]
  · exact (Nat.eq_zero_of_not_pos (mt mult_pos.mp (mt (present_neg y).mp hy))).trans
      (Nat.eq_zero_of_not_pos (mt mult_pos.mp hy)).symm

end TLSJoin
