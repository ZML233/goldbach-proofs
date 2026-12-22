import Conjectures.Goldbach.DswStepRoughFourthMoment.GenuineMass4
import Conjectures.Goldbach.DswStepRoughFourthMoment.RecoveryCore
import Conjectures.Goldbach.DswStepRoughFourthMoment.Seat6MarkedDivisors
import Conjectures.Goldbach.DswStepRoughFourthMoment.SharedTrueExpansion4

section
-- LongMarkedPuncture6
open Finset Polynomial Score4DSW
noncomputable section
namespace Seat6Long
open scoped Classical
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
def entry (ψ:K→ℂ) (M P V C Q b w:K[X]) (r h:ℕ) (t:K[X]) : ℂ :=
  (Mi.E ψ (X^h) (b*t)*Mi.E ψ (V*(C*P)) (Q*(V*t)))*
    ∑ z∈(Mi.V K r).filter (fun z=>M∣(V*(C*P))*z-1),Mi.E ψ M (w*(V*t)*z)
def punctured (ψ:K→ℂ) (M P V C Q b w:K[X]) (r h:ℕ) : ℂ :=
    ∑ t∈(Mi.V K h).erase 0, entry ψ M P V C Q b w r h t
lemma remove_zero (ψ:K→ℂ) (M P V C Q b w:K[X]) (r h:ℕ) :
    punctured ψ M P V C Q b w r h = genuineComplete ψ M P V C Q b w r h -
      entry ψ M P V C Q b w r h 0 := by
  classical
  have hz : (0:K[X]) ∈ Mi.V K h := Mi.memV.mpr (by simp)
  exact eq_sub_of_add_eq (Finset.sum_erase_add _ _ hz)
lemma entry_bound (ψ:K→ℂ) (hn:∀x,‖ψ x‖=1) (M P V C Q b w:K[X]) (r h:ℕ) (hM:M.Monic) (hr:M.natDegree=r) (t:K[X]) :
    ‖entry ψ M P V C Q b w r h t‖≤1 := by
  unfold entry
  rw [DSWWeak.inverse_selection (V*(C*P)) M r hM hr]
  split_ifs <;> simp only [Mi.E,norm_mul,hn,one_mul,mul_zero,norm_zero,zero_le_one,le_refl]
theorem punctured_mass (ψ:K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y)
    (hn:∀x,‖ψ x‖=1) (hnt:∃x,ψ x≠1) (M P V Q b w i:K[X]) (r h c k:ℕ)
    (hM:M.Monic) (hr:M.natDegree=r) (hP:P.Monic) (hV:V.Monic) (hPi:M∣P*i-1)
    (hw0:w≠0) (hw:w.natDegree<M.natDegree) (hp:0<h) (hk:0<k) (hb:b.natDegree=0)
    (weight:K[X]→ℂ) (hwt:∀ A∈Mi.M K c, ‖weight A‖≤1) :
    let q := Fintype.card K
    let L := r + max (c+1-h) (Q/P).natDegree
    ∑ C∈Mi.M K c, ‖weight C*punctured ψ M P V C Q b w r h‖ ≤
      (q:ℝ)^h * (q^(c+1-h)*((L+1)^(q^k)*2^(L/k)):ℕ)+(q:ℝ)^c := by
  intro q L
  have hm := genuine_mass ψ ha hn hnt M P V Q b w i r h c k hM hr hP hV hPi hw0 hw hp hk hb weight hwt
  calc
    _ ≤ ∑ C∈Mi.M K c, (‖weight C*genuineComplete ψ M P V C Q b w r h‖+1) := by
      apply sum_le_sum;intro C hC
      rw [remove_zero,mul_sub]
      apply (norm_sub_le _ _).trans
      apply add_le_add (le_refl _)
      rw [norm_mul]
      simpa only [one_mul] using mul_le_mul (hwt C hC) (entry_bound ψ hn M P V C Q b w r h hM hr 0) (norm_nonneg _) zero_le_one
    _ ≤ _ := by rw [sum_add_distrib];simpa [q,L,Mi.cardM] using add_le_add_right hm ((q:ℝ)^c)

lemma top_reduce (ψ:K→ℂ) (b:K) (V t:K[X]) (H v:ℕ) (hV:V.Monic) (hvd:V.natDegree=v)
    (hv:v<H) (ht:t∈(Mi.V K (H-v)).erase 0) :
    Mi.E ψ (X^H) (Polynomial.C b*(V*t)) = Mi.E ψ (X^(H-v)) (Polynomial.C b*t) := by
  obtain ⟨hne,hs⟩ := mem_erase.mp ht
  have hd := (natDegree_lt_iff_degree_lt hne).mpr (Mi.memV.mp hs)
  have hz := mul_ne_zero hV.ne_zero hne
  have hvt : V*t∈Mi.V K H := by
    apply Mi.memV.mpr ((natDegree_lt_iff_degree_lt hz).mp ?_)
    rw [natDegree_mul hV.ne_zero hne,hvd];omega
  rw [← DSWSharedFourier.digit_phase ψ b (V*t) H (by omega) hvt,
      ← DSWSharedFourier.digit_phase ψ b t (H-v) (by omega) hs,
      Seat6GcdRow.reduced_top_digit V t H v hv hV hvd hd]
theorem reindex_puncture (ψ:K→ℂ) (M P V C Q w:K[X]) (b:K) (H v r:ℕ) (hV:V.Monic)
    (hvd:V.natDegree=v) (hv:v<H) :
    (∑ t∈((Mi.V K H).erase 0).filter (fun t=>V∣t),
      (Mi.E ψ (X^H) (Polynomial.C b*t)*Mi.E ψ (V*(C*P)) (Q*t))*
        ∑ z∈(Mi.V K r).filter (fun z=>M∣(V*(C*P))*z-1),Mi.E ψ M (w*t*z)) =
    punctured ψ M P V C Q (Polynomial.C b) w r (H-v) := by
  rw [← Seat6MarkedDivisors.window_reindex V hV.ne_zero,hvd]
  apply sum_congr rfl;intro t ht
  rw [top_reduce ψ b V t H v hV hvd hv ht];rfl
end Seat6Long
end
end
