import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Find
namespace Tc
abbrev Cfg (k : ℕ) := Fin k × (ℤ → Bool)
abbrev Tab (k : ℕ) := Fin k → Bool → Option (Bool × Bool × Fin k)
variable {k : ℕ}
def tick (tab : Tab k) (z : ℤ × Cfg k) :=
  (tab z.2.1 (z.2.2 0)).map fun (b, right, s) =>
    let d : ℤ := if right then 1 else -1
    (z.1 + d, s, fun i : ℤ => if i + d = 0 then b else z.2.2 (i + d))
def run (tab : Tab k) (x : Cfg k) (t : ℕ) :=
  Nat.rec (motive := fun _ => Option (ℤ × Cfg k)) (some (0, x))
    (fun _ prev => prev.bind (tick tab)) t
def go (tab : Tab k) (x y : Cfg k) := ∃ t : ℕ, 0 < t ∧ ∃ d : ℤ, run tab x t = some (d, y)
def pair (entry : Fin k) (p q : ℕ) : Cfg k :=
  (entry, fun i : ℤ => decide ((0 ≤ i ∧ i ≤ (p : ℤ)) ∨
      ((p : ℤ) + 2 ≤ i ∧ i ≤ (p : ℤ) + (q : ℤ) + 2)))
def out (stop : Fin k) (n : ℕ) : Cfg k :=
  (stop, fun i : ℤ => decide (i = -1 ∨ (1 ≤ i ∧ i ≤ (n : ℤ))))
def ray (entry : Fin k) (p : ℕ) : Cfg k :=
  (entry, fun i : ℤ => decide (0 ≤ i ∧ i ≠ (p : ℤ) + 1))
structure Rules (tab : Tab k) (i o : Fin k) : Prop where
  ne : i ≠ o
  step : ∀ p q : ℕ, 2 ≤ p → 2 ≤ q →
      (Nat.Prime p ∧ Nat.Prime q → go tab (pair i p q) (pair i (p+q) 2)) ∧
      (¬ (Nat.Prime p ∧ Nat.Prime q) → go tab (pair i p q) (pair i (p-1) (q+1)))
  last : ∀ q : ℕ, 2 ≤ q → go tab (pair i 1 q) (out o (q+1))
  halt : ∀ n : ℕ, tick tab (0,out o n) = none
end Tc

namespace Tc
variable {k : ℕ} {tab : Tab k} {x y z : Cfg k} {t s : ℕ} {d e : ℤ}

lemma run_next : run tab x (t+1) = (run tab x t).bind (tick tab) := rfl

lemma shiftRun (h : run tab x t = some (d,y)) (s : ℕ) :
    run tab x (t+s) = (run tab y s).map (fun u => (d+u.1,u.2)) := by
  induction s with
  | zero =>
    rw [Nat.add_zero,h]
    change some (d,y) = some (d+0,y)
    rw [add_zero]
  | succ s ih =>
    rw [← Nat.add_assoc, run_next, ih, run_next]
    cases run tab y s with
    | none => rfl
    | some v =>
      rcases v with ⟨l,i,a⟩
      simp only [Option.map_some,Option.bind_some,tick]
      cases tab i (a 0) with
      | none => rfl
      | some r =>
        rcases r with ⟨b,dir,j⟩
        simp [add_assoc]

lemma add (h : run tab x t = some (d,y)) (g : run tab y s = some (e,z)) :
    run tab x (t+s) = some (d+e,z) := by
  rw [shiftRun h, g]
  rfl

lemma sub (h : run tab x t = some (d,y)) (g : run tab x s = some (e,z)) (le : t ≤ s) :
    run tab y (s-t) = some (e-d,z) := by
  have eq := shiftRun h (s-t)
  rw [Nat.add_sub_of_le le, g] at eq
  cases hr : run tab y (s-t) with
  | none => rw [hr] at eq; cases eq
  | some v =>
    rcases v with ⟨l,w⟩
    rw [hr] at eq
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at eq
    rw [eq.1,eq.2,add_sub_cancel_left]

lemma trans (h : go tab x y) (g : go tab y z) : go tab x z := by
  obtain ⟨t,ht,d,hd⟩ := h
  obtain ⟨s,hs,e,he⟩ := g
  exact ⟨t+s, Nat.add_pos_left ht _, d+e, add hd he⟩

lemma dead (h : tick tab (0,x) = none) : ¬ go tab x y := by
  rintro ⟨t,ht,d,hd⟩
  have hn (s : ℕ) : run tab x (s+1) = none := by
    induction s with
    | zero => exact h
    | succ s ih => rw [run_next, ih]; rfl
  cases t with
  | zero => exact (Nat.lt_irrefl _ ht)
  | succ t => rw [hn] at hd; cases hd
end Tc

namespace Tc
lemma truncAux {k : ℕ} {tab : Tab k} {i : Fin k} {p u : ℕ} {d : ℤ} {c : Cfg k}
    (h : run tab (ray i p) u = some (d,c)) (n : ℕ) (hn : p+u+2 ≤ n) :
    (-(u:ℤ) ≤ d ∧ d ≤ (u:ℤ)) ∧
    run tab (pair i p (n-p)) u = some (d,c.1,fun j : ℤ => if j+d ≤ (n:ℤ)+2 then c.2 j else false) := by
  induction u generalizing d c with
  | zero =>
    change some ((0:ℤ),ray i p) = some (d,c) at h
    cases h
    refine ⟨by omega, ?_⟩
    change some ((0:ℤ),pair i p (n-p)) = _
    apply congrArg Option.some
    refine Prod.ext rfl ?_
    refine Prod.ext rfl ?_
    funext j
    simp only [pair, ray, Int.add_zero]
    split
    · apply decide_eq_decide.mpr
      omega
    · simp only [decide_eq_false_iff_not]
      omega
  | succ u ih =>
    change (run tab (ray i p) u).bind (tick tab) = some (d,c) at h
    change (-(↑(u+1) : ℤ) ≤ d ∧ d ≤ ↑(u+1)) ∧
      (run tab (pair i p (n-p)) u).bind (tick tab) = _ 
    cases hu : run tab (ray i p) u with
    | none => simp [hu] at h
    | some v =>
      obtain ⟨e,s,t⟩ := v
      obtain ⟨⟨he₁,he₂⟩,ht⟩ := ih hu (by omega)
      rw [ht]
      rw [hu] at h
      have he : (0:ℤ) + e ≤ (n:ℤ) + 2 := by omega
      simp only [Option.bind_some, tick, ite_eq_left he] at h ⊢
      cases hs : tab s (t 0) with
      | none => simp [hs] at h
      | some a =>
        obtain ⟨b,r,s'⟩ := a
        rw [hs] at h
        simp only [Option.map_some] at h ⊢
        cases h
        refine ⟨by split <;> omega, ?_⟩
        apply congrArg Option.some
        refine Prod.ext rfl ?_
        refine Prod.ext rfl ?_
        funext j
        dsimp only
        split_ifs <;> first | rfl | exfalso; omega
lemma trunc {k : ℕ} {tab : Tab k} {i : Fin k} {p u : ℕ} {d : ℤ} {c : Cfg k}
    (h : run tab (ray i p) u = some (d,c)) (n : ℕ) (hn : p+u+2 ≤ n) :
    run tab (pair i p (n-p)) u = some (d,c.1,fun j : ℤ => if j+d ≤ (n:ℤ)+2 then c.2 j else false) :=
  (truncAux h n hn).2
end Tc

namespace Tc
lemma gap (b m : ℕ) : ∃ q : ℕ, b ≤ q ∧ Nat.Prime q ∧
    ∀ r : ℕ, q < r → r ≤ q+m → ¬ Nat.Prime r := by
  obtain ⟨p,hb,hp⟩ := Nat.exists_infinite_primes b
  let k := p+m+1
  let F := k.factorial
  have hf : k ≤ F := Nat.self_le_factorial k
  have hf' : 0 < F := Nat.factorial_pos k
  have hpk : p ≤ F+1 := by omega
  let q := Nat.findGreatest Nat.Prime (F+1)
  have hq : q ≤ F+1 := Nat.findGreatest_le (P := Nat.Prime) _
  refine ⟨q,hb.trans (Nat.le_findGreatest hpk hp),Nat.findGreatest_spec hpk hp,?_⟩
  intro r hr hm
  by_cases h : r ≤ F+1
  · exact Nat.findGreatest_is_greatest hr h
  have hd : r-F ∣ F := Nat.dvd_factorial (by omega) (by omega)
  have hd' : r-F ∣ r := by
    simpa only [Nat.add_sub_of_le (by omega : F ≤ r)] using
      (Nat.dvd_add hd (dvd_refl (r-F)))
  exact Nat.not_prime_of_dvd_of_lt hd' (by omega) (by omega)

lemma avoid (b m : ℕ) : ∃ n : ℕ, b ≤ n ∧
    ∀ j : ℕ, 2 ≤ j → j ≤ m → ¬ (Nat.Prime j ∧ Nat.Prime (n-j)) := by
  obtain ⟨q,hq,_,h⟩ := gap b m
  refine ⟨q+m+1,by omega,?_⟩
  intro j hj hle hp
  exact h (q+m+1-j) (by omega) (by omega) hp.2
end Tc

namespace Tc
variable {k : ℕ} {tab : Tab k} {x y c z : Cfg k} {u v : ℕ} {d e : ℤ}
lemma merge (hx : run tab x u = some (d,c)) (hy : run tab y v = some (e,c))
    (g : go tab x z) (hz : tick tab (0,z) = none) (hne : y ≠ z) : go tab y z := by
  obtain ⟨t,_,a,ha⟩ := g
  have le : u ≤ t := by
    by_contra h
    exact dead (y := c) hz ⟨u-t,by omega,d-a,sub ha hx (by omega)⟩
  have h := add hy (sub hx ha le)
  refine ⟨v+(t-u),?_,_,h⟩
  by_contra hn
  rw [show v+(t-u) = 0 by omega] at h
  change some ((0:ℤ),y) = some (e+(a-d),z) at h
  exact hne (congrArg Prod.snd (Option.some.inj h))
end Tc

namespace Tc
variable {k : ℕ} {tab : Tab k} {i o : Fin k}

lemma finish (h : Rules tab i o) (p n : ℕ) (hp : 1 ≤ p) (hn : p+2 ≤ n)
    (ha : ∀ j : ℕ, 2 ≤ j → j ≤ p → ¬ (Nat.Prime j ∧ Nat.Prime (n-j))) :
    go tab (pair i p (n-p)) (out o n) := by
  induction p with
  | zero => omega
  | succ p ih =>
    by_cases hz : p = 0
    · subst p
      have he := h.last (n-1) (by omega)
      rw [show n-1+1 = n by omega] at he
      exact he
    · have hs := (h.step (p+1) (n-(p+1)) (by omega) (by omega)).2
        (ha (p+1) (by omega) le_rfl)
      rw [Nat.add_sub_cancel,show n-(p+1)+1 = n-p by omega] at hs
      exact trans hs (ih (by omega) (by omega) (fun j hj hj' => ha j hj (by omega)))

lemma hit (h : Rules tab i o) (p n j : ℕ) (hj : j ≤ p) (hn : p+2 ≤ n)
    (hj1 : Nat.Prime j) (hj2 : Nat.Prime (n-j)) :
    go tab (pair i p (n-p)) (pair i n 2) := by
  have hjp := hj1.two_le
  induction p with
  | zero => omega
  | succ p ih =>
    have hs := h.step (p+1) (n-(p+1)) (by omega) (by omega)
    by_cases hp : Nat.Prime (p+1) ∧ Nat.Prime (n-(p+1))
    · have he := hs.1 hp
      rw [Nat.add_sub_of_le (show p+1 ≤ n by omega)] at he
      exact he
    · have he := hs.2 hp
      have hj' : j ≤ p := by
        by_contra h'
        have eq : j = p+1 := by omega
        subst j
        exact hp ⟨hj1,hj2⟩
      rw [Nat.add_sub_cancel,show n-(p+1)+1 = n-p by omega] at he
      exact trans he (ih hj' (by omega))
end Tc

namespace Tc
variable {k : ℕ} {tab : Tab k} {i o : Fin k}
lemma bound (h : Rules tab i o) (p q n : ℕ) (hp : 1 ≤ p) (hq : 2 ≤ q)
    (g : go tab (pair i p q) (out o n)) : p+q ≤ n := by
  obtain ⟨t,ht,d,rt⟩ := g
  induction t using Nat.strongRecOn generalizing p q d with
  | ind t ih =>
    have limit (y : Cfg k) (s : ℕ) (e : ℤ) (rs : run tab (pair i p q) s = some (e,y)) :
        s ≤ t := by
      by_contra hst
      exact dead (h.halt n) (show go tab (out o n) y from
        ⟨s-t,by omega,e-d,sub rt rs (by omega)⟩)
    by_cases hp1 : p = 1
    · subst p
      obtain ⟨s,_,e,rs⟩ := h.last q hq
      have hst := limit _ _ _ rs
      have hts : t ≤ s := by
        by_contra hts
        exact dead (h.halt (q+1)) (show go tab (out o (q+1)) (out o n) from
          ⟨t-s,by omega,d-e,sub rs rt hst⟩)
      have eq : s = t := by omega
      subst s
      rw [rt] at rs
      have eout : out o n = out o (q+1) := congrArg Prod.snd (Option.some.inj rs)
      have ee := congrArg (fun z : Cfg k => z.2 ((q:ℤ)+1)) eout
      have het : (out o (q+1)).2 ((q:ℤ)+1) = true := by
        apply decide_eq_true
        right
        omega
      rw [het] at ee
      have hq1 : ((q:ℤ)+1 = -1 ∨ (1 ≤ (q:ℤ)+1 ∧ (q:ℤ)+1 ≤ n)) := of_decide_eq_true ee
      omega
    have aux (r s : ℕ) (hr : 1 ≤ r) (hs : 2 ≤ s) (hsize : p+q ≤ r+s)
        (hg : go tab (pair i p q) (pair i r s)) : p+q ≤ n := by
      obtain ⟨u,hu,e,ru⟩ := hg
      have hut := limit _ _ _ ru
      have hne : u ≠ t := by
        intro he
        subst u
        rw [rt] at ru
        exact h.ne (congrArg (fun z : ℤ × Cfg k => z.2.1) (Option.some.inj ru)).symm
      have rr := sub ru rt hut
      exact hsize.trans (ih (t-u) (by omega) r s hr hs (by omega) (d-e) rr)
    have st := h.step p q (by omega) hq
    by_cases primes : Nat.Prime p ∧ Nat.Prime q
    · exact aux (p+q) 2 (by omega) (by omega) (by omega) (st.1 primes)
    · exact aux (p-1) (q+1) (by omega) (by omega) (by omega) (st.2 primes)
end Tc

namespace Tc
variable {k : ℕ} {tab : Tab k} {i o : Fin k} {p a u v : ℕ} {d e : ℤ} {c : Cfg k}

lemma ordD (h : Rules tab i o) (hp : 1 ≤ p) (ha : 1 ≤ a)
    (x : run tab (ray i p) u = some (d,c)) (y : run tab (ray i a) v = some (e,c)) : e ≤ d := by
  by_contra he
  obtain ⟨n,hn,hs⟩ := avoid (p+u+a+v+5) p
  let m := n+(e-d).toNat
  have xm := trunc x n (by omega)
  have ym := trunc y m (by unfold m;omega)
  have eq : (fun j : ℤ => if j+e ≤ (m:ℤ)+2 then c.2 j else false) =
      (fun j : ℤ => if j+d ≤ (n:ℤ)+2 then c.2 j else false) := by
    funext j
    unfold m
    split_ifs <;> first | rfl | exfalso; omega
  rw [eq] at ym
  have g := merge xm ym (finish h p n hp (by omega) hs) (h.halt n)
    (fun h' => h.ne (congrArg Prod.fst h'))
  have := bound h a (m-a) n ha (by unfold m;omega) g
  unfold m at this
  omega

lemma noJ (h : Rules tab i o) (ha : 1 ≤ a)
    (x : run tab (ray i p) u = some (d,c)) (y : run tab (ray i a) v = some (d,c))
    (j : ℕ) (haj : a < j) (hjp : j ≤ p) (hj : Nat.Prime j) : False := by
  obtain ⟨q,hq,hpr,hs⟩ := gap (p+u+a+v+5) j
  let n := j+q
  have xm := trunc x n (by unfold n;omega)
  have ym := trunc y n (by unfold n;omega)
  have endA := finish h a n ha (by unfold n;omega) (by
    intro l hl hl' w
    exact hs (n-l) (by unfold n;omega) (by unfold n;omega) w.2)
  have g := merge ym xm endA (h.halt n) (fun h' => h.ne (congrArg Prod.fst h'))
  obtain ⟨t,_,b,hb⟩ := hit h p n j hjp (by unfold n;omega) hj (by simpa [n] using hpr)
  have g' := merge hb (show run tab (pair i n 2) 0 = some (0,pair i n 2) from rfl) g
    (h.halt n) (fun h' => h.ne (congrArg Prod.fst h'))
  have := bound h n 2 n (by unfold n;omega) (by omega) g'
  omega

lemma timeLe (h : Rules tab i o) (hp : 1 ≤ p)
    (x : run tab (ray i p) u = some (d,c)) (y : run tab (ray i p) v = some (d,c)) : v ≤ u := by
  by_contra he
  obtain ⟨n,hn,hs⟩ := avoid (p+u+v+5) p
  have xm := trunc x n (by omega)
  have ym := trunc y n (by omega)
  obtain ⟨t,_,b,hb⟩ := finish h p n hp (by omega) hs
  have hu : u ≤ t := by
    by_contra hh
    exact dead (h.halt n) ⟨u-t,by omega,_,sub hb xm (by omega)⟩
  have g := add ym (sub xm hb hu)
  exact dead (h.halt n) ⟨_,by omega,_,sub hb g (by omega)⟩
end Tc

open Tc in
theorem Conjectures.Goldbach.TmInfiniteTailCollision : (by
  classical
  exact
    ∀ (k : ℕ) (tab : Fin k → Bool → Option (Bool × Bool × Fin k)) (entry stop : Fin k),
    let Cfg := Fin k × (ℤ → Bool)
    let tick := fun z : ℤ × Cfg =>
      (tab z.2.1 (z.2.2 0)).map fun (b, right, s) =>
        let d : ℤ := if right then 1 else -1
        (z.1 + d, s, fun i : ℤ => if i + d = 0 then b else z.2.2 (i + d))
    let run := fun (x : Cfg) (t : ℕ) =>
      Nat.rec (motive := fun _ => Option (ℤ × Cfg)) (some (0, x))
        (fun _ prev => prev.bind tick) t
    let go := fun x y : Cfg => ∃ t : ℕ, 0 < t ∧ ∃ d : ℤ, run x t = some (d, y)
    let pair := fun p q : ℕ =>
      (entry, fun i : ℤ => decide ((0 ≤ i ∧ i ≤ (p : ℤ)) ∨
        ((p : ℤ) + 2 ≤ i ∧ i ≤ (p : ℤ) + (q : ℤ) + 2)))
    let out := fun n : ℕ =>
      (stop, fun i : ℤ => decide (i = -1 ∨ (1 ≤ i ∧ i ≤ (n : ℤ))))
    let ray := fun p : ℕ =>
      (entry, fun i : ℤ => decide (0 ≤ i ∧ i ≠ (p : ℤ) + 1))
    entry ≠ stop →
    (∀ p q : ℕ, 2 ≤ p → 2 ≤ q →
      (Nat.Prime p ∧ Nat.Prime q → go (pair p q) (pair (p+q) 2)) ∧
      (¬ (Nat.Prime p ∧ Nat.Prime q) → go (pair p q) (pair (p-1) (q+1)))) →
    (∀ q : ℕ, 2 ≤ q → go (pair 1 q) (out (q+1))) →
    (∀ n : ℕ, tick (0, out n) = none) →
    ∀ (p a u v : ℕ) (d e : ℤ) (c : Cfg), 1 ≤ p → 1 ≤ a →
      run (ray p) u = some (d,c) → run (ray a) v = some (e,c) →
      d = e ∧ (∀ j : ℕ, min p a < j → j ≤ max p a → ¬ Nat.Prime j) ∧ (p = a → u = v)) := by
  intro k tab i o Cfg tick run go pair out ray h₁ h₂ h₃ h₄ p a u v d e c hp ha hx hy
  have h : Rules tab i o := ⟨h₁,h₂,h₃,h₄⟩
  have he : d = e := le_antisymm (ordD h ha hp hy hx) (ordD h hp ha hx hy)
  subst e
  refine ⟨rfl,?_,?_⟩
  · intro j hj hj' pj
    rcases le_total a p with hap|hpa
    · exact noJ h ha hx hy j (by omega) (by omega) pj
    · exact noJ h hp hy hx j (by omega) (by omega) pj
  · rintro rfl
    exact le_antisymm (timeLe h hp hy hx) (timeLe h hp hx hy)
