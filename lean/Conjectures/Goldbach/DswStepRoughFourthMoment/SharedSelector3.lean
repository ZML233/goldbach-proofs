import Conjectures.Goldbach.DswStepRoughFourthMoment.SharedRecipFast3

section
-- SharedSelector3
open Finset Polynomial Score5Markers Score5Pool
open scoped Classical
noncomputable section
namespace SharedRecip3
variable {α:Type} [Fintype α] [DecidableEq α]

theorem hits_zero (S:Fin 4→Finset α): hits S=0 ↔ distinctRows S := by
  classical
  constructor
  · intro h
    have aux (i l:Fin 4) (hil:i<l) : Disjoint (S i) (S l) := by
      have hle : (S i∩S l).card≤hits S :=
        (single_le_sum (f:=fun k:Fin 4=>(S i∩S k).card) (fun _ _=>Nat.zero_le _) (mem_filter.mpr ⟨mem_univ _,hil⟩)).trans
           (single_le_sum (fun k _=>Nat.zero_le (∑ l∈univ.filter (fun l:Fin 4=>k<l),(S k∩S l).card)) (mem_univ i))
      rw [h] at hle
      exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (Nat.eq_zero_of_le_zero hle))
    intro i l hil
    rcases lt_or_gt_of_ne hil with h|h
    · exact aux i l h
    · exact (aux l i h).symm
  · intro h;unfold hits
    apply sum_eq_zero;intro i _
    apply sum_eq_zero;intro l hl
    simpa [disjoint_iff_inter_eq_empty.mp (h i l (mem_filter.mp hl).2.ne)]

theorem mark_count (S:Fin 4→Finset α) (v:ℂ) :
    (∑i:Fin 4,∑l∈univ.filter (fun l:Fin 4=>i<l),∑p:α,
      if p∈S i ∧ p∈S l then v else 0)=(hits S:ℂ)*v := by
  unfold hits;push_cast
  rw [sum_mul];apply sum_congr rfl;intro i _
  rw [sum_mul];apply sum_congr rfl;intro l _
  rw [←Finset.sum_filter]
  have he : univ.filter (fun p=>p∈S i ∧ p∈S l)=S i∩S l := by ext;simp
  simp [he]

theorem selector (m:ℕ) :
    let N:=24*m+1
    ∃ (c:ℕ→ℂ) (μ:ℕ→(α→Fin 9)→ℝ) (g:ℕ→(α→Fin 9)→α→ℂ),
      (∑j∈range N,‖c j‖)≤N ∧ (∀j y,0≤μ j y) ∧ (∀j,∑y,μ j y=1) ∧
      (∀j y p,‖g j y p‖=5) ∧ ∀S:Fin 4→Finset α, (∀i,(S i).card≤m) →
      (if distinctRows S then (0:ℂ) else 1) =
      ∑j∈range N,c j*∑y,(μ j y:ℂ)*(∑i:Fin 4,∑l∈univ.filter (fun l:Fin 4=>i<l),∑p:α,
        if p∈S i ∧ p∈S l then rowProd S (g j y) else 0) := by
  classical
  intro N
  have hn:0<N:=by dsimp[N];omega
  let z:=Complex.exp (2*Real.pi*Complex.I/N)
  have hz:IsPrimitiveRoot z N:=Complex.isPrimitiveRoot_exp N hn.ne'
  have hzn:=hz.norm'_eq_one hn.ne'
  choose μ g hp hs hg he using (fun j:ℕ=>phase_law (α:=α) z hzn j)
  refine ⟨coeff N z,μ,g,coeff_l1 N hn z hzn,hp,hs,hg,?_⟩
  intro S hS
  simp_rw [mark_count]
  have h1 (j:ℕ): (∑y,(μ j y:ℂ)*((hits S:ℂ)*rowProd S (g j y)))=(hits S:ℂ)*wave S z j:=by
    rw [←he j S,mul_sum];apply sum_congr rfl;intro y _;ring
  simp_rw [h1]
  have h2:(∑j∈range N,coeff N z j*((hits S:ℂ)*wave S z j)) =
      (hits S:ℂ)*∑j∈range N,coeff N z j*wave S z j :=by
    rw [mul_sum];apply sum_congr rfl;intro j _;ring
  rw [h2,reduced S m N hS (by dsimp[N];omega) z hz]
  by_cases hd:distinctRows S
  · simp [hd,(hits_zero S).mpr hd]
  · have hpos:hits S≠0:=mt (hits_zero S).mp hd
    simp [hd,hpos]
end SharedRecip3
end
end
