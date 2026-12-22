import Conjectures.Goldbach.TmRetainedBitsRecoveryProfile.Trace

namespace BitCache

set_option maxHeartbeats 1500000 in
theorem upper (m h d : ℕ) (hm : h ≤ m) :
    ∃ k M start ans, Works (m := m) h d k M start ans
      (fun _ => if h = m then 0 else 2*(d+(m-h))) := by
  classical
  let L := if h = m then 0 else d+(m-h)
  let N := 2*L
  have nt : (if h = m then 0 else 2*(d+(m-h))) = N := by
    unfold N L; split <;> omega
  simp only [nt]
  let e := Fintype.equivFin (Fin (N+1) × Word m)
  let ce : Word h ≃ Fin (2^h) := Fintype.equivFinOfCardEq (by simp [Word,Fintype.card_fun])
  let cache := fun v : Word m => ce (fun i => v ⟨m-h+i.val,by omega⟩)
  let expand := fun u : Fin (2^h) => fun i : Fin m =>
    if he : m-h ≤ i.val then ce.symm u ⟨i.val-(m-h),by omega⟩ else false
  let state := fun (t : ℕ) (v : Word m) => e (⟨min t N,by omega⟩,v)
  let init := fun u => state 0 (expand u)
  let stored := fun (t : ℕ) (v : Word m) (i : Fin m) =>
    if m-h ≤ i.val ∨ d+1+i.val < t then v i else false
  let upd := fun (t : ℕ) (v : Word m) (b : Bool) (i : Fin m) =>
    if t = d+1+i.val ∧ i.val < m-h then b else v i
  let code := fun (t : ℕ) (u : Word m) (b : Bool) =>
    if t < N then some (b,decide (t < L),state (t+1) (upd t u b)) else none
  let M := fun j => (code (e.symm j).1.val (e.symm j).2 false,code (e.symm j).1.val (e.symm j).2 true)
  have rule (t) (ht : t ≤ N) (v b) : read M (state t v) b = code t v b := by
    cases b <;> simp [read,M,state,min_eq_left ht]
  let X := fun t : ℕ => if t ≤ L then (t : ℤ) else (N:ℤ)-t
  refine ⟨_,M,fun v => init (cache v),fun j => (e.symm j).2,⟨cache,init,fun _ => rfl⟩,?_⟩
  intro v
  have ini : stored 0 v = expand (cache v) := by
    funext i
    by_cases h' : m-h ≤ i.val
    · simp [stored,expand,h',cache]
    · unfold stored expand; rw [if_neg (by omega),dif_neg h']
  have full : stored N v = v := by
    funext i; unfold stored
    rw [if_pos (by unfold N L; split <;> omega)]
  have update (t : ℕ) : upd t (stored t v) (tape d v (X t)) = stored (t+1) v := by
    funext i
    unfold upd
    split
    next hu =>
      have xt : X t = (d:ℤ) + 1 + i.val := by
        unfold X L; split_ifs <;> omega
      rw [xt,val]; unfold stored; rw [if_pos (by omega)]
    next hu =>
      unfold stored; split_ifs <;> first | rfl | omega
  let z := fun t => (state t (stored t v),X t,tape d v)
  refine ⟨z,⟨?_,?_⟩,?_,?_,?_⟩
  · intro t ht
    have x : X t + (if decide (t < L) then 1 else -1) = X (t+1) := by
      simp only [decide_eq_true_eq]; unfold X N; split_ifs <;> omega
    have u : (fun i : ℤ => if i = X t then tape d v (X t) else tape d v i) = tape d v := by
      funext i; split <;> simp [*]
    dsimp only [step,z]
    rw [rule _ ht.le]
    unfold code; rw [if_pos ht]
    simp only [Option.map_some,update,x,u]
  · dsimp only [step,z]
    rw [rule _ le_rfl]
    simp [code]
  · simp [z,ini,X,init]
  · have x : X N = 0 := by unfold X N; split <;> omega
    simp [z,x]
  · simp [z,state,full]

end BitCache
