import Conjectures.Goldbach.DswStepRoughFourthMoment.PairIntegral4

section
-- PairDiagonal4
open Finset Polynomial
open scoped Classical ComplexConjugate
noncomputable section
namespace Score4DSW
open DSWWeak
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
lemma wt_le (f:K[X]→ℂ) (b:K→ℂ) (H:ℕ) (ds:Multiset ℕ)
    (hf:∀z,‖f z‖≤1) (hb:∀z,‖b z‖≤1) (A t:K[X]) : ‖wtA f b H ds (A,t)‖≤1 := by
  have hw (m:Multiset K[X]) : ‖(m.map f).prod‖≤1 := by
    induction m using Multiset.induction_on with
    | empty=>simp
    | cons p m ih=>simpa only [Multiset.map_cons,Multiset.prod_cons,norm_mul] using mul_le_one₀ (hf p) (norm_nonneg _) ih
  unfold wtA rowweight
  split_ifs <;> simp only [norm_zero, zero_le_one, norm_mul, Seat6PrimitiveRow.W] <;> exact mul_le_one₀ (hw _) (norm_nonneg _) (hb _)
lemma wt_coprime (f:K[X]→ℂ) (b:K→ℂ) (H:ℕ) (ds:Multiset ℕ) (A t:K[X])
    (hn:wtA f b H ds (A,t)≠0) : IsCoprime t A ∧ Seat6PrimitiveRow.dt A=ds := by
  unfold wtA rowweight at hn
  split_ifs at hn with h hh <;> first | exact ⟨hh.1,hh.2.2⟩ | contradiction

lemma rowphase_one (ψ:K→ℂ) (hn:∀x,‖ψ x‖=1) (θ u c w:K[X]) (x:K[X]×K[X]) :
    ‖rowphase ψ θ u c w x‖≤1 := by
  unfold rowphase
  split_ifs <;> simp [norm_mul,Mi.E,hn]

lemma pair_abs (ψ:K→ℂ) (hn:∀x,‖ψ x‖=1) (A B t s θ:K[X]) (r j:ℕ) :
    ‖pairIntegral ψ A B t s θ r j‖≤(Fintype.card K:ℝ)^j*(Fintype.card K:ℝ)^r*(Fintype.card K:ℝ)^r := by
  let q:ℝ:=Fintype.card K
  have H (u c:K[X]) :
     ‖∑ w∈(Mi.V K r).filter (fun w=>IsCoprime w c),rowphase ψ θ u c w (A,t)*conj (rowphase ψ θ u c w (B,s))‖ ≤q^r := by
    calc _ ≤ ∑ w∈(Mi.V K r).filter (fun w=>IsCoprime w c),‖rowphase ψ θ u c w (A,t)*conj (rowphase ψ θ u c w (B,s))‖ := norm_sum_le _ _
         _ ≤ ∑ _w∈(Mi.V K r).filter (fun w=>IsCoprime w c),(1:ℝ) := by
           apply sum_le_sum;intro w _
           rw [norm_mul,Complex.norm_conj];exact mul_le_one₀ (rowphase_one ψ hn _ _ _ _ _) (norm_nonneg _) (rowphase_one ψ hn _ _ _ _ _)
         _ ≤ ∑ _w∈Mi.V K r,(1:ℝ) := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros;norm_num)
         _ = _ := by simp [Mi.cardV,q]
  unfold pairIntegral
  calc _ ≤ ∑ u∈Mi.V K j,‖∑ c∈Mi.M K r,∑ w∈(Mi.V K r).filter (fun w=>IsCoprime w c),rowphase ψ θ u c w (A,t)*conj (rowphase ψ θ u c w (B,s))‖ := norm_sum_le _ _
       _ ≤ ∑ _u∈Mi.V K j,∑ _c∈Mi.M K r,q^r := by
          apply sum_le_sum;intro u _
          exact (norm_sum_le _ _).trans (sum_le_sum (fun c _=>H u c))
       _ = _ := by simp [q,Mi.cardV,Mi.cardM,mul_assoc]

def wtPair (f:K[X]→ℂ) (β:K→ℂ) (H:ℕ) (ds:Multiset ℕ) (A B:K[X]) (p:K[X]×K[X]) :=
  wtA f β H ds (A,p.1)*conj (wtA f β H ds (B,p.2))

lemma wtPair_le (f:K[X]→ℂ) (β:K→ℂ) (H:ℕ) (ds:Multiset ℕ) (hf:∀z,‖f z‖≤1)
    (hb:∀z,‖β z‖≤1) (A B:K[X]) (p:K[X]×K[X]) : ‖wtPair f β H ds A B p‖≤1 := by
  unfold wtPair;rw [norm_mul,Complex.norm_conj]
  exact mul_le_one₀ (wt_le f β H ds hf hb ..) (norm_nonneg _) (wt_le f β H ds hf hb ..)

theorem marked_pair_diag (ψ:K→ℂ) (hn:∀x,‖ψ x‖=1)
    (f:K[X]→ℂ) (β:K→ℂ) (hf:∀z,‖f z‖≤1) (hb:∀z,‖β z‖≤1) (ds:Multiset ℕ)
    (P B B' θ:K[X]) (H r j:ℕ) (hP:P.Monic) (hB:B.Monic) (hB':B'.Monic) (hd:B.natDegree=B'.natDegree) :
    let q:ℝ:=Fintype.card K
    ∑ p ∈ (Mi.V K H ×ˢ Mi.V K H).filter (fun p=>p.1*B'=p.2*B),
      ‖wtPair f β H ds (P*B) (P*B') p * pairIntegral ψ (P*B) (P*B') p.1 p.2 θ r j‖ ≤
      if B=B' then q^H*(q^j*q^r*q^r) else 0 := by
  intro q
  let T := q^j*q^r*q^r
  let W:=wtPair f β H ds (P*B) (P*B')
  have hT:0≤T:=by dsimp [T,q];positivity
  rw [sum_filter,sum_product]
  have hi (t s:K[X]) :
    (if t*B'=s*B then ‖W (t,s) * pairIntegral ψ (P*B) (P*B') t s θ r j‖ else 0) ≤
    (if B=B' ∧ t=s then T else 0) := by
    by_cases e:t*B'=s*B
    · rw [if_pos e];by_cases z:W (t,s)=0
      · rw [z,zero_mul,norm_zero];split_ifs <;> positivity
      · have hA : wtA f β H ds (P*B,t)≠0 := (mul_ne_zero_iff.mp z).1
        have hred := (wt_coprime _ _ _ _ _ _ hA).1.symm
        have cr : t*(P*B')=s*(P*B) := by linear_combination P*e
        have hh:=reduced_diag (P*B) (P*B') t s (hP.mul hB) (hP.mul hB')
           (by rw [natDegree_mul hP.ne_zero hB.ne_zero,natDegree_mul hP.ne_zero hB'.ne_zero,hd]) hred cr
        rw [if_pos ⟨mul_left_cancel₀ hP.ne_zero hh.1,hh.2⟩,norm_mul]
        exact (mul_le_mul_of_nonneg_right (wtPair_le f β H ds hf hb _ _ _) (norm_nonneg _)).trans (by rw [one_mul];exact pair_abs ψ hn ..)
    · rw [if_neg e];split_ifs <;> positivity
  calc _ ≤ ∑ t∈Mi.V K H,∑ s∈Mi.V K H,(if B=B'∧t=s then T else 0) :=
          sum_le_sum (fun t _=>sum_le_sum (fun s _=>hi t s))
       _ = _ := by
          by_cases h:B=B'
          · simp [h,Mi.cardV,T,q]
          · simp [h]
end Score4DSW
end
end
