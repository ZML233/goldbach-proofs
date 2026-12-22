import Conjectures.Goldbach.TmOrbitIntersection.Core
open Intersection
set_option maxHeartbeats 900000 in

theorem Conjectures.Goldbach.TmOrbitIntersection : (by
  classical
  exact
    ∀ (X : Type) (step : X → Option X) (P : ℕ → ℕ → X) (H : ℕ → X),
    let run := fun (x : X) (n : ℕ) =>
      Nat.rec (motive := fun _ => Option X) (some x)
        (fun _ y => y.bind step) n
    let go := fun (x y : X) => ∃ n : ℕ, 0 < n ∧ run x n = some y
    let agree := fun (x y : X) (u v : ℕ) =>
      ∃ z : X, run x u = some z ∧ run y v = some z
    let blocked := fun (p q n : ℕ) =>
      p+q ≤ n ∧ n % 2 = (p+q) % 2 ∧
      ¬ ∃ j : ℕ, 2 ≤ j ∧ j ≤ (if n = p+q then p else n-2) ∧
        j.Prime ∧ (n-j).Prime
    (∀ p q a b : ℕ, 1 ≤ p → 2 ≤ q → 1 ≤ a → 2 ≤ b →
      P p q = P a b → p = a ∧ q = b) →
    Function.Injective H →
    (∀ n, step (H n) = none) →
    (∀ q, 2 ≤ q → go (P 1 q) (H (q+1))) →
    (∀ p q, 2 ≤ p → 2 ≤ q →
      (p.Prime ∧ q.Prime → go (P p q) (P (p+q) 2)) ∧
      (¬ (p.Prime ∧ q.Prime) → go (P p q) (P (p-1) (q+1)))) →
    ∀ p q a b : ℕ, 1 ≤ p → 2 ≤ q → 1 ≤ a → 2 ≤ b →
    let x := P p q
    let y := P a b
    let M := max (p+q) (a+b)
    let target := if blocked p q M then H M else P M 2
    let meets := ∃ u v : ℕ, agree x y u v
    (meets ↔ (p+q) % 2 = (a+b) % 2 ∧
      ∀ n ≤ M, (blocked p q n ↔ blocked a b n)) ∧
    (meets → ∃ u v m n : ℕ,
      run x m = some target ∧ run y n = some target ∧
      agree x y u v ∧
      (∀ j k : ℕ, (agree x y j k ↔
        ∃ d : ℕ, j = u+d ∧ k = v+d ∧ (run x j).isSome = true)) ∧
      ∀ j k : ℕ, agree x y j k → j+n = k+m)) := by
  classical
  intro X step P H run' go agree blocked hpin hhin hstop h1 hstep p q a b hp hq ha hb x y M target meets
  have weak {x y} (h : go x y) : reaches step x y := by
    obtain ⟨n,_,e⟩ := h
    exact ⟨n,e⟩
  have R : Rules step P H := ⟨hpin,hhin,hstop,fun j hj => weak (h1 j hj),
    fun i j hi hj => ⟨fun e => weak ((hstep i j hi hj).1 e),
      fun e => weak ((hstep i j hi hj).2 e)⟩⟩
  let cond := (p+q) % 2=(a+b) % 2 ∧ ∀ n ≤ M, block p q n ↔ block a b n
  have forward (h : meets) : cond := by
    obtain ⟨u,v,z,hu,hv⟩ := h
    have e := compat R p q a b u v hp hq ha hb ⟨z,hu,hv⟩
    have g := compat R a b p q v u ha hb hp hq ⟨z,hv,hu⟩
    have e1 := e.1
    have g1 := g.1
    refine ⟨by omega,fun n hn => ⟨e.2 n hn,g.2 n ?_⟩⟩
    rwa [max_comm]
  have common (h : cond) : reaches step x target ∧ reaches step y target := by
    obtain ⟨par,h⟩ := h
    have no (n : ℕ) (hn : n < M) : ¬block p q n := by
      intro e
      have h0 := e.1
      have h2 := ((h n hn.le).mp e).1
      unfold M at hn
      omega
    have m1 : p+q ≤ M := le_max_left _ _
    have m2 : a+b ≤ M := le_max_right _ _
    have he : M % 2=(p+q) % 2 := by unfold M;omega
    have hx := arrive R p q M hp hq m1 he no
    have hy := arrive R a b M ha hb m2 (he.trans par)
      (fun n hn e => no n hn ((h n hn.le).mpr e))
    have htx : dest P H p q M = target := by
      unfold dest target
      split_ifs <;> first | rfl | contradiction
    have hty : dest P H a b M = dest P H p q M := by
      simp only [dest,h M le_rfl]
    rw [hty,htx] at hy
    rw [htx] at hx
    exact ⟨hx,hy⟩
  constructor
  · refine ⟨forward,?_⟩
    intro hc
    obtain ⟨⟨m,hm⟩,⟨n,hn⟩⟩ := common hc
    exact ⟨m,n,target,hm,hn⟩
  intro h
  obtain ⟨⟨m,hm⟩,⟨n,hn⟩⟩ := common (forward h)
  have hs : Simple step x := (stopInfo R p q hp hq).1
  obtain ⟨u,v,hu,hall⟩ := firstMeet hs hm hn
  exact ⟨u,v,m,n,hm,hn,hu,hall,fun _ _ h => shifts hs hm hn h⟩
