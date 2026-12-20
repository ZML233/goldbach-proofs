import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.ArcBase

/-! The reserve in the rounded progression length accommodates
arbitrary fixed constants once the initial index is chosen. -/

namespace GN06.Arc
open GN06.Segments GN06.ColumnGraph GN06.ColumnGraph.Concrete

variable {K M J j N r s : ℕ} {S : Segment}

theorem tail_exp (hj : 32 ≤ j) : 4096*j*j ≤ advance j := by
  have ha : 40960*j ≤ 2^j := by
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j hj ih =>
      rw [pow_succ]
      omega
  rw [advance,Nat.le_div_iff_mul_le (by decide : 0 < 10),cost]
  exact le_trans (by ring_nf; exact le_rfl) (Nat.mul_le_mul_left j ha)

theorem large_scale (hj : 500 ≤ j) : 2^400 ≤ advance j := by
  have h : 2^400 ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
  rw [advance,Nat.le_div_iff_mul_le (by decide : 0 < 10),cost,Nat.mul_comm]
  exact Nat.mul_le_mul (show 10 ≤ j by omega) h

theorem scale_reserve (hj : 32 ≤ j) (hm : 0 < M) (hM : M ≤ 2^(advance j/16)) :
    (advance j)^200 * (M*2^(3*advance j)) ≤ scale (advance j) / (10000*M) := by
  have hk := SizeBudget.advance_lower (show 24 ≤ j by omega)
  have hu : (advance j)^200 ≤ 2^(advance j/16) :=
    (SizeBudget.below_power (a := 200) (j := j) (c := advance j/16) (by omega)).le
  rw [Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0 < 10000) hm)]
  have hh := Nat.mul_le_mul (Nat.mul_le_mul hu (Nat.mul_le_mul hM
    (le_refl (2^(3*advance j))))) (Nat.mul_le_mul (by decide : 10000 ≤ 2^14) hM)
  apply hh.trans
  simp only [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem stage_reserve (st : Stage S s j) (hj : 32 ≤ j) :
    (advance j)^200 * (baseModulus S (2^s) j * 2^(3*advance j)) ≤ SizeBudget.length S s j :=
  scale_reserve hj st.control.mpos (st.control.mod_le.trans st.control.limit)

theorem interval_length (hm : 0 < M) (hu : scale K ≤ 20000*M*N)
    (hl : scale K < 2*r) (hh : r+M*(J-1) ≤ 2*scale K) (hn : 0 < N) :
    J ≤ 2*scale K ∧ J ≤ 40001*N := by
  have h₀ := Nat.le_mul_of_pos_left (J-1) hm
  have h₁ : M*(J-1) ≤ M*(40000*N) := calc
    _ ≤ 2*(20000*M*N) := by omega
    _ = _ := by ring
  have h₂ := Nat.le_of_mul_le_mul_left h₁ hm
  omega

theorem denominator (j : ℕ) :
    (advance j)^250 ≤ 2^(500*j) := by
  have hu : advance j ≤ 2^(j+j) := (Nat.div_le_self _ _).trans (SizeBudget.cost_bound j)
  apply (Nat.pow_le_pow_left hu 250).trans
  rw [← Nat.pow_mul,show (j+j)*250 = 500*j by omega]

end GN06.Arc
