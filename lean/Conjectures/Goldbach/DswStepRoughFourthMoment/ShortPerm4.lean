import Conjectures.Goldbach.DswStepRoughFourthMoment.ShortBij4

section
-- ShortPerm4
open Finset Polynomial
open scoped Classical
noncomputable section
namespace Score4DSW
open DSWWeak Seat6PrimitiveRow
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
theorem sum_quotient {β:Type*} [AddCommMonoid β] (P:K[X]) (d j:ℕ)
   (hP:P.Monic) (hpd:P.natDegree=d) (F:K[X]→β) :
   ∑ u∈Mi.V K j,F ((X^d*u)/P) = ∑ u∈Mi.V K j,F u := by
  classical
  have he : (Mi.V K j:Set K[X])={v:K[X]|v=0∨v.natDegree<j} := by
    ext p
    change p∈Mi.V K j ↔ p=0 ∨ p.natDegree<j
    rw [Mi.memV]
    by_cases hz:p=0
    · simp [hz]
    · simp [hz,natDegree_lt_iff_degree_lt hz]
  have hb:= short_bijection K P d j hP hpd
  change Set.BijOn _ {v:K[X]|v=0∨v.natDegree<j} {v:K[X]|v=0∨v.natDegree<j} at hb
  rw [←he] at hb
  apply Finset.sum_bij (fun u _=>(X^d*u)/P)
  · exact fun _ h=>hb.1 h
  · exact fun i hi l hl e=>hb.2.1 hi hl e
  · intro w hw;obtain ⟨z,hz,e⟩ := hb.2.2 hw;exact ⟨z,hz,e⟩
  · intros;rfl

theorem sum_mark_w {β:Type*} [AddCommMonoid β] (P c:K[X]) (r:ℕ)
   (hc:c∈Mi.M K r) (hp:IsCoprime P c) (F:K[X]→β) :
   ∑ w∈(Mi.V K r).filter (fun w=>IsCoprime w c), F ((w*invC P c) % c) =
   ∑ w∈(Mi.V K r).filter (fun w=>IsCoprime w c), F w := by
  classical
  obtain ⟨hm,hd⟩:=Mi.miff.mp hc
  have hdeg:c.degree=(r:WithBot ℕ):=(degree_eq_natDegree hm.ne_zero).trans (by rw [hd])
  have hi:=invC_ok hp
  have hinv:IsCoprime (invC P c) c := by
    obtain ⟨x,hx⟩:=hi;exact ⟨P,-x,by linear_combination hx⟩
  have mem (b w:K[X]) (hb:IsCoprime b c) (hw:w∈(Mi.V K r).filter (fun w=>IsCoprime w c)) :
    (b*w) % c∈(Mi.V K r).filter (fun w=>IsCoprime w c) := by
    refine mem_filter.mpr ⟨Mi.memV.mpr ((degree_mod_lt _ hm.ne_zero).trans_eq hdeg),?_⟩
    rw [EuclideanDomain.mod_eq_sub_mul_div]
    simpa using hb.mul_left (mem_filter.mp hw).2
  have low (w:K[X]) (hw:w∈(Mi.V K r).filter (fun w=>IsCoprime w c)) :
    w.degree<c.degree := by rw [hdeg];exact Mi.memV.mp (mem_filter.mp hw).1
  refine sum_bij' (fun w _=>(invC P c*w) % c) (fun w _=>(P*w) % c) (fun w h=>mem _ _ hinv h) (fun w h=>mem _ _ hp h) ?_ ?_ ?_
  · intro w h;exact Seat6ReducedResidue.mul_rem_cancel P (invC P c) w c hm.ne_zero (low w h) hi
  · intro w h;exact Seat6ReducedResidue.mul_rem_cancel (invC P c) P w c hm.ne_zero (low w h) (by rwa [mul_comm (invC P c) P])
  · intro w _;rw [mul_comm w (invC P c)]

theorem two_four (x y:ℂ) : ‖x-y‖^4 ≤ 8*(‖x‖^4+‖y‖^4) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 4).trans ?_
  nlinarith [mul_nonneg (sq_nonneg (‖x‖-‖y‖)) (show 0≤7*‖x‖^2+10*‖x‖*‖y‖+7*‖y‖^2 by positivity)]
end Score4DSW
end
end
