import Conjectures.Goldbach.FerrLagBalancedClass.CutLine
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.SignalCorr

/- Correlation and phase conventions follow Goldbach Proofs EdgeCRT.
   The finite contraction here applies to the parity-split layout. -/
noncomputable section
open Finset Filter GBLin GBLin.Fiber
open scoped Classical BigOperators
namespace LagBalanced.Pivot
open Five.Line
variable {q l Q d e f T m : ℕ} [NeZero T]
  {R : ℝ} {n : ZMod q}

def size (T M l m : ℕ) [NeZero T] (a : Fin l) (j : ZMod T) : ℝ :=
  ‖𝔼 i, phase j (shifts T M l m a i)‖

lemma size_bound (M m : ℕ) [NeZero m] (a : Fin l) (j : ZMod T) :
    0 ≤ size T M l m a j ∧ size T M l m a j ≤ 1 := by
  unfold size
  refine ⟨norm_nonneg _,(RCLike.norm_expect_le (K := ℂ)).trans (expect_le univ_nonempty fun i _ => ?_)⟩
  exact (phase_waves.unit _ _).le

lemma size_level (M l m : ℕ) :
    (fun j => 𝔼 a, size T M l m a j ^ 2) = CP.density phase (shifts T M l m) := by
  funext j
  simp only [size, CP.density, CP.sym, phase_comm j]

private theorem centered_le [NeZero m] (σ ρ : Bool) (x y : ZMod q) (a b c : Fin l)
    (hx : Strong (2*q) T l m (line q T (l*m) σ x))
    (hy : Strong (2*q) T l m (line q T (l*m) ρ y))
    (he : (∑ j ∈ univ.erase (0 : ZMod T),
        amp (line q T (l*m) σ x) j * amp (line q T (l*m) ρ y) j *
          (‖𝔼 i, phase j (shifts T (2*q) l m a i)‖ *
           ‖𝔼 i, phase j (shifts T (2*q) l m b i)‖ *
           ‖𝔼 i, phase j (shifts T (2*q) l m c i)‖)) ≤ 0.996)
    (z : ZMod T) : 0.001 ≤ centered q T l m σ ρ x y a b c z := by
  refine le_trans ?_ (Five.corr_le (line q T (l*m) σ x) (line q T (l*m) ρ y)
    (shifts T (2*q) l m a) (shifts T (2*q) l m b) (shifts T (2*q) l m c) z)
  have hμ := mul_le_mul hx.1 hy.1 (by norm_num) ((by norm_num : (0:ℝ) ≤ 0.999).trans hx.1)
  exact (by norm_num : (0.001:ℝ) ≤ 0.999*0.999 - 0.996).trans (sub_le_sub hμ he)


lemma sufficient [NeZero m] [NeZero Q] [NeZero d] [NeZero e] [NeZero f]
    (hk : Cert.InputBound) (ho : Odd Q) (hs : Squarefree Q) (hn : ¬ 3 ∣ Q)
    (hp : 2^d ≡ 1 [MOD Q]) (hr : 0 < R) (ht : 3 ∣ q)
    (hl : ∀ p : ZMod 3, p ≠ 0 → ∀ n : ZMod q, Nonempty (Layout q l Q d e f n R ht p))
    (hw : ∀ b x, R ≤ cut q l b x → Strong (2*q) T l m (line q T (l*m) b x)) :
    Good q T l m ht := by
  intro p hp0 n
  obtain ⟨L⟩ := hl p hp0 n
  let g := fun b x => amp (line q T (l*m) b x)
  have hlevel (j : ZMod T) : (𝔼 i, size T (2*q) l m i j ^ 2) =
      CP.density phase (shifts T (2*q) l m) j := congrFun (size_level _ _ _) j
  obtain ⟨x,y,σ,ρ,a,b,c,eq,hx,hy,hcx,hcy,he⟩ := ready hk ho hs hn hp L
    (univ.erase (0 : ZMod T)) (size T (2*q) l m) g (fun _ _ _ => size_bound _ _ _ _)
    (fun u v h => by simp_rw [hlevel]; exact (hw _ _ h).2)
  refine ⟨x,y,σ,ρ,a,b,c,eq,hx,hy,hr.trans_le hcx,hr.trans_le hcy,?_⟩
  exact centered_le _ _ _ _ _ _ _ (hw _ _ hcx) (hw _ _ hcy) he

theorem fit {Q A B d e f : ℕ} [NeZero Q] [NeZero d] {K : ℝ} {P P' : ℕ}
    (hk : Cert.InputBound) (ho : Odd Q) (hs : Squarefree Q) (hn : ¬ 3 ∣ Q)
    (hp : 2^d ≡ 1 [MOD Q]) (ht : 3 ∣ 3*Q*A*B)
    (hA : Five.Aux.GoodWheel K 0.00001 P (2*d) A e)
    (hB : Five.Aux.GoodWheel K 0.00001 P' (2*d*e) B f)
    (ha : (3*Q).Coprime A) (hb : (3*Q*A).Coprime B)
    (hw : Lines (3*Q*A*B) (2*d*e*f) (0.00000000375 * Real.exp K)) :
    FittedWheel (3*Q*A*B) (2*d*e*f) ht := by
  let : NeZero e := ⟨hA.dpos.ne'⟩
  let : NeZero f := ⟨hB.dpos.ne'⟩
  have h : Nat.Coprime 3 Q := Nat.prime_three.coprime_iff_not_dvd.mpr hn
  unfold FittedWheel
  filter_upwards [hw] with T hT
  intro hne m hm ha' hlog
  exact sufficient hk ho hs hn hp (R := 0.00000000375 * Real.exp K) (by positivity) ht
    (fun p hp0 n => layout h hp hA hB ha hb n ht p hp0) (hT m ha' hlog)
end LagBalanced.Pivot
