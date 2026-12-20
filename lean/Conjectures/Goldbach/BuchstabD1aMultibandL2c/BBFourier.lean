import Conjectures.Goldbach.BuchstabD1aMultibandL2c.BBPacket
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MarkCombine

/- The Fourier coefficients for a Rosser box can be kept unchanged when
   an independent prime row is prepended. The argument for the tuple sum
   adapts MarkFourier.lean, Goldbach-Proofs contributors, Apache-2.0. -/
noncomputable section
namespace L2cCurve
open Finset WangSieve Dyadic2k.RI L2cAlt Goldbach.Dyadic2k.HighModulus
open WangS1.Split (Grid cost liftSeed mass)
open scoped Classical
open private BB.Mark.sum_cons from Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MarkFourier

def prefixCount (A : Finset ℕ) (c : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ p ∈ A, if p ∣ n then c (n/p) else 0

def markCount : List (Finset ℕ) → (ℕ → ℂ) → ℕ → ℂ
  | [], c => c
  | A :: L, c => prefixCount A (markCount L c)

def RowRange (k : ℕ) (s δ : ℝ) (A : Finset ℕ) : Prop :=
  ∀ p ∈ A, p.Prime ∧ p ∉ r3Primes (2^k) ∧ (p:ℝ) ≤ (2^k:ℝ)^s ∧
    (s - δ) * Real.log (2^k:ℝ) ≤ Real.log (p:ℝ) + Real.log 2

def TupleRows (k r : ℕ) (P : Finset ℕ) (m x : List ℝ) (c : ℕ → ℂ) : Prop :=
  ∃ (n : ℕ) (v err : Fin n → ℝ) (S : Fin n → Finset ℕ)
      (w : Grid k r → ℂ) (g : Grid k r → Fin n → ArithmeticFunction ℂ)
      (ms xs : List (Fin n)),
    List.finRange n = ms ++ xs ∧ ms.map v = m ∧ xs.map v = x ∧
    (∀ i, 0 ≤ err i) ∧ mass err (List.finRange n) ≤ m.length * 0.000002 ∧
    (∀ i, S i ⊆ P) ∧ (∀ i, RowRange k (v i) (err i) (S i)) ∧
    8 * (∑ a, ‖w a‖) ≤ cost k r ∧
    (∀ a i t, ‖g a i t‖ ≤ 1 ∧ (g a i t ≠ 0 → t ∈ S i)) ∧
    (∀ y ∈ Fintype.piFinset S,
      (∑ a, w a * ∏ i, g a i (y i)) ≠ 0 → Function.Injective y) ∧
    ∀ t, c t = ∑ y ∈ Fintype.piFinset S,
      (∑ a, w a * ∏ i, g a i (y i)) * (if t = ∏ i, y i then 1 else 0)

variable {k r n N : ℕ} {P A : Finset ℕ} {m x : List ℝ} {s : ℝ} {c : ℕ → ℂ}
  {w : Window} {l : Box} {L : List (Finset ℕ)}

theorem fin_succ_map {α : Type} (t : List (Fin n)) (a : α) (v : Fin n → α) :
    (t.map Fin.succ).map (Fin.cons a v) = t.map v := by
  simp [List.map_map,Function.comp_def]

theorem TupleRows.cons (h : TupleRows k r P m x c) (hd : Disjoint A P)
    (hA : RowRange k s 0.000002 A) :
    TupleRows k r (A ∪ P) (s :: m) x (prefixCount A c) := by
  obtain ⟨n,v,err,S,w,g,ms,xs,hf,hm,hx,he,hc,hsub,hr,hw,hg,hi,ht⟩ := h
  let T : Fin (n+1) → Finset ℕ := Fin.cons A S
  let F (a : Grid k r) : Fin (n+1) → ArithmeticFunction ℂ :=
    Fin.cons (liftSeed (BB.Mark.tags A)) (g a)
  have hsum (p : ℕ) (hp : p ∈ A) (y : Fin n → ℕ) :
      (∑ a, w a * ∏ i, F a i ((Fin.cons p y : Fin (n+1) → ℕ) i)) =
        ∑ a, w a * ∏ i, g a i (y i) := by
    have hv : liftSeed (BB.Mark.tags A) p = 1 := by
      change ((BB.Mark.tags A p:ℝ):ℂ) = _
      rw [tag_apply A (hA p hp).1.ne_zero,ite_eq_left hp,Complex.ofReal_one]
    simp only [Fin.prod_univ_succ,F,Fin.cons_zero,Fin.cons_succ,hv,one_mul]
  refine ⟨n+1,Fin.cons s v,Fin.cons 0.000002 err,T,w,F,
    0 :: ms.map Fin.succ,xs.map Fin.succ,?_,?_,?_,?_,?_,?_,?_,hw,?_,?_,?_⟩
  · rw [List.finRange_succ,hf,List.map_append,List.cons_append]
  · rw [List.map_cons,Fin.cons_zero,fin_succ_map,hm]
  · rw [fin_succ_map,hx]
  · intro i
    cases i using Fin.cases with
    | zero => rw [Fin.cons_zero]; norm_num
    | succ i => rw [Fin.cons_succ]; exact he i
  · rw [List.finRange_succ,mass,List.map_cons,Fin.cons_zero,fin_succ_map,
      List.sum_cons,List.length_cons,Nat.cast_succ]
    unfold mass at hc
    linarith
  · intro i
    cases i using Fin.cases with
    | zero => simpa [T] using (subset_union_left (s₁:=A) (s₂:=P))
    | succ i => simpa [T] using (hsub i).trans (show P ⊆ A ∪ P from subset_union_right)
  · intro i
    cases i using Fin.cases with
    | zero => simpa [T] using hA
    | succ i => simpa [T] using hr i
  · intro a i d
    cases i using Fin.cases with
    | zero =>
      simp only [F,T,Fin.cons_zero]
      refine ⟨by simpa only [pow_zero] using lift_bound (tag_bound A) d,?_⟩
      intro hn
      exact tag_mem fun he => hn (by simp [liftSeed,he])
    | succ i => simpa [F,T] using hg a i d
  · intro y hy hn
    have hm' := Fintype.mem_piFinset.mp hy
    have h₀ : y 0 ∈ A := by simpa [T] using hm' 0
    have hy' : Fin.tail y ∈ Fintype.piFinset S :=
      Fintype.mem_piFinset.mpr fun i => by simpa [T,Fin.tail] using hm' i.succ
    have hu := hsum _ h₀ (Fin.tail y)
    rw [Fin.cons_self_tail] at hu
    rw [hu] at hn
    have hall : Function.Injective (Fin.cons (y 0) (Fin.tail y)) := by
      refine Fin.cons_injective_iff.mpr ⟨?_,hi _ hy' hn⟩
      rintro ⟨i,heq⟩
      exact disjoint_left.mp hd h₀ (heq ▸ hsub i (Fintype.mem_piFinset.mp hy' i))
    rwa [Fin.cons_self_tail] at hall
  intro t
  rw [prefixCount,show T = Fin.cons A S from rfl,BB.Mark.sum_cons]
  refine sum_congr rfl fun p hp => ?_
  simp_rw [hsum _ hp]
  simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
  by_cases hpt : p ∣ t
  · rw [ite_eq_left hpt,ht]
    refine sum_congr rfl fun y _ => ?_
    have hiff : (t/p = ∏ i, y i) ↔ t = p * ∏ i, y i := by
      rw [Nat.div_eq_iff_eq_mul_left (hA p hp).1.pos hpt,mul_comm _ p]
    simp only [hiff]
  rw [ite_eq_right hpt]
  symm
  exact sum_eq_zero fun y _ => by
    rw [ite_eq_right (show t ≠ p * ∏ i, y i from fun h => hpt ⟨_,h⟩),mul_zero]

theorem mark_range (hN : 1 < N) (hl : 2^k ≤ 2*N) (hu : N ≤ 2^k)
    (hw : 0.07 ≤ w.1 ∧ w.1 < w.2 ∧ w.2 ≤ 0.3328) (hf : w.2-w.1 ≤ 0.000002)
    (ht : A ⊆ WangS4.marks N w.1 w.2) (hr : ∀ p ∈ A, p ∉ r3Primes (2^k)) :
    RowRange k w.2 0.000002 A := by
  intro p hp
  obtain ⟨_,hpr,_,_,hp₁,hp₂⟩ := WangS4.mem_marks.mp (ht hp)
  refine ⟨hpr,hr p hp,hp₂.le.trans (Real.rpow_le_rpow (by positivity)
    (by exact_mod_cast hu) (by linarith [hw.1,hw.2.1])),?_⟩
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hN.le
  have h2 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have hₗ := Real.log_le_log (by positivity : (0:ℝ) < 2^k)
    (by exact_mod_cast hl : (2:ℝ)^k ≤ 2*N)
  rw [Real.log_mul (by norm_num) (by linarith)] at hₗ
  have hₚ := Real.log_le_log (by positivity : 0 < (N:ℝ)^w.1) hp₁
  rw [Real.log_rpow (by linarith)] at hₚ
  have h₃ := mul_le_mul_of_nonneg_right (show w.2 - 0.000002 ≤ w.1 by linarith)
    (Real.log_nonneg (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) : (1:ℝ) ≤ 2^k))
  linarith only [h₃,hₚ,mul_le_mul_of_nonneg_left hₗ (by linarith [hw.1] : 0 ≤ w.1),
    mul_le_mul_of_nonneg_right (by linarith [hw.2.1,hw.2.2] : w.1 ≤ 1) h2]

theorem TupleRows.prepend (h : TupleRows k r P [] x c) (hN : 1 < N)
    (hl : 2^k ≤ 2*N) (hu : N ≤ 2^k)
    (ha : ∀ w ∈ l, 0.07 ≤ w.1 ∧ w.1 < w.2 ∧ w.2 ≤ 0.3328)
    (hf : Fine l) (ht : MarkFit N L l) (hd : L.Pairwise Disjoint)
    (hd' : Disjoint (tagUnion L) P) (hr : ∀ p ∈ tagUnion L, p ∉ r3Primes (2^k)) :
    TupleRows k r (tagUnion L ∪ P) (l.map Prod.snd) x (markCount L c) := by
  induction ht with
  | nil => simpa [tagUnion,markCount] using h
  | @cons A w L l hw htt ih =>
    obtain ⟨hA,hL⟩ := List.pairwise_cons.mp hd
    rw [tagUnion,disjoint_union_left] at hd'
    have hsub : Disjoint A (tagUnion L) := by
      refine disjoint_left.mpr ?_
      intro p hp hm
      obtain ⟨B,hB,hp'⟩ := mem_tagUnion.mp hm
      exact disjoint_left.mp (hA B hB) hp hp'
    have hx := ih (fun q hq => ha q (List.mem_cons_of_mem _ hq))
      (fun q hq => hf q (List.mem_cons_of_mem _ hq)) hL hd'.2
      (fun p hp => hr p (mem_union_right _ hp))
    rw [tagUnion,union_assoc,List.map_cons,markCount]
    exact hx.cons (disjoint_union_right.mpr ⟨hsub,hd'.1⟩)
      (mark_range hN hl hu (ha w List.mem_cons_self) (hf w List.mem_cons_self) hw
        (fun p hp => hr p (mem_union_left _ hp)))

end L2cCurve
end
