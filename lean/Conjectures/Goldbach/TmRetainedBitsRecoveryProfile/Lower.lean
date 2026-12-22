import Conjectures.Goldbach.TmRetainedBitsRecoveryProfile.Trace

namespace BitCache

set_option maxHeartbeats 1100000 in
theorem lower {m h d k : ℕ} {M : Machine k} {start : Word m → Fin k}
    {ans : Fin k → Word m} {T : Word m → ℕ} (hp : Works h d k M start ans T)
    (t N : ℕ) (g : Fin N → Word m) (ig : Function.Injective g)
    (hT : ∀ i, T (g i) ≤ 2*(d+t)) : N ≤ 2^(h+t) := by
  obtain ⟨⟨cache,init,eq⟩,hz⟩ := hp
  choose z hs h0 he ha using hz
  let probe := fun v : Word m => (cache v,fun i : Fin t => tape d v ((d:ℤ)+1+i.val))
  have same (v w : Word m) (h : T v ≤ T w) (hv : T v ≤ 2*(d+t)) (e : probe v = probe w) :
      v = w := by
    have ini : start v = start w := by
      rw [eq,eq,show cache v = cache w from congrArg Prod.fst e]
    have initEq (x : ℤ) (hx : x ≤ (↑(d+t : ℕ) : ℤ)) : tape d v x = tape d w x := by
      by_cases hxd : x ≤ d
      · have a (u : Word m) : tape d u x = false := by
          apply decide_eq_false; rintro ⟨j,y,_⟩; omega
        rw [a,a]
      let i : Fin t := ⟨(x-d-1).toNat,by omega⟩
      rw [show x = (d:ℤ)+1+i.val by unfold i; dsimp; omega]
      exact congrFun (congrArg Prod.snd e) i
    have lim := bound M (z v) (T v) (hs v).1 (by simp [h0]) (by rw [he]) (d+t) hv
    have sync (j : ℕ) (hj : j ≤ T v) :
        (z v j).1 = (z w j).1 ∧ (z v j).2.1 = (z w j).2.1 ∧
        ∀ x : ℤ, x ≤ (↑(d+t : ℕ) : ℤ) → (z v j).2.2 x = (z w j).2.2 x := by
      induction j with
      | zero => rw [h0,h0,ini]; exact ⟨rfl,rfl,initEq⟩
      | succ j ih =>
        obtain ⟨a,p,F⟩ := ih (by omega)
        have g := F _ (lim j (by omega))
        have l := (hs v).1 j hj
        have u := (hs w).1 j (by omega)
        unfold step at l u
        rw [g,a,p] at l
        cases hr : read M (z w j).1 ((z w j).2.2 (z w j).2.1) with
        | none => rw [hr] at l; contradiction
        | some r =>
          rcases r with ⟨a',b',c'⟩
          rw [hr] at l u
          rw [← Option.some.inj l,← Option.some.inj u]
          exact ⟨rfl,rfl,fun x hx => by simp [F x hx]⟩
    obtain ⟨a,p,F⟩ := sync (T v) le_rfl
    have te : T v = T w := by
      apply h.eq_or_lt.resolve_right
      intro hh
      have endv := (hs v).2
      have endw := (hs w).1 (T v) hh
      unfold step at endv endw
      rw [F _ (lim _ le_rfl),a,p] at endv
      cases hr : read M (z w (T v)).1 ((z w (T v)).2.2 (z w (T v)).2.1) <;>
        rw [hr] at endv endw <;> simp at endv endw
    exact (ha v).symm.trans ((congrArg ans (a.trans (congrArg (fun i => (z w i).1) te))).trans (ha w))
  have inj : Function.Injective (fun i => probe (g i)) := by
    intro i j eq
    apply ig
    rcases le_total (T (g i)) (T (g j)) with l|l
    · exact same _ _ l (hT i) eq
    · exact (same _ _ l (hT j) eq.symm).symm
  simpa [pow_add,Fintype.card_fun] using Fintype.card_le_of_injective _ inj

end BitCache
