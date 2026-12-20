import Mathlib

theorem Conjectures.Goldbach.AnfwApcutoffModSixteenBoundaryMissesOneoneeightSixthreefour : (by
  classical
  exact
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 16 = 3 ∧ q % 16 = 3 ∧ p + q = 118) ∧
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 16 = 5 ∧ q % 16 = 5 ∧ p + q = 634)) := by
  constructor
  · rintro ⟨p,q,hp,hq,hm,_,he⟩
    have h : ∀ i : Fin 8, ¬ ((16*i.val+3).Prime ∧ (118-(16*i.val+3)).Prime) := by decide +kernel
    let i : Fin 8 := ⟨p/16,by omega⟩
    apply h i
    have hz : 16*i.val+3 = p := by change 16*(p/16)+3 = p; omega
    rwa [hz,show 118-p=q by omega,and_iff_right hp]
  · rintro ⟨p,q,hp,hq,hm,_,he⟩
    have h : ∀ i : Fin 40, ¬ ((16*i.val+5).Prime ∧ (634-(16*i.val+5)).Prime) := by decide +kernel
    let i : Fin 40 := ⟨p/16,by omega⟩
    apply h i
    have hz : 16*i.val+5 = p := by change 16*(p/16)+5 = p; omega
    rwa [hz,show 634-p=q by omega,and_iff_right hp]
