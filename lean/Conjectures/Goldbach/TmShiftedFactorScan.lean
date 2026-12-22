import Conjectures.Goldbach.TmShiftedFactorScan.Reset
import Conjectures.Goldbach.TmShiftedFactorScan.Ends
open ShiftF
set_option maxHeartbeats 1400000 in

theorem Conjectures.Goldbach.TmShiftedFactorScan : (by
  classical
  exact
    ∀ (T : Fin 18 → Bool → Option (Bool × Bool × Fin 18)),
    let Z := Fin 18 × ℤ × (ℤ → Bool)
    let a := fun (v r : Bool) (s : Fin 18) => some (v,r,s)
    let tick := fun z : Z =>
      (T z.1 (z.2.2 z.2.1)).map fun (v,r,s) =>
        (s,z.2.1 + (if r then 1 else -1 : ℤ), fun i => if i = z.2.1 then v else z.2.2 i)
    ∀ k h : Bool, (h = true → k = false) →
    T 14 true = a false true (if h then 15 else 9) →
    (h = false → T 9 true = a true true 2) →
    T 2 true = a false true 3 → T 3 false = a false true 14 →
    T 10 false = a (h || k) false 4 →
    T 4 false = a (!h) false 4 → T 4 true = a true true 15 →
    T 15 false = (if h then a true true 15 else if k then a false true 3 else a true true 2) →
    T 15 true = (if h then a true true 2 else a true true 15) →
    ∀ (b : ℤ) (f : ℤ → Bool) (n : ℕ), 2 ≤ n → f (b+n+1) = false →
    let band := fun (g : ℤ → Bool) i => if b ≤ i ∧ i ≤ b+n then g i else f i
    let mark := fun j : ℕ => ((3,b+j+1,band (fun i => decide (b < i ∧ i ≠ b+j))) : Z)
    let cut := fun j : ℕ => ((10,b+j,band (fun i =>
      if i=b+j+1 then !k else decide (b < i ∧ (i ≤ b+↑(j-n % j) ∨ b+j < i)))) : Z)
    let fee := fun j : ℕ => (n-j)*(n+4) - (n % j*(j-n % j)+3)
    let good := fun (z : ℕ → Z) (i : ℕ) =>
      tick (z i) = some (z (i+1)) ∧ b ≤ (z i).2.1 ∧ (z i).2.1 ≤ b+n+1
    (∀ j : ℕ, 2 ≤ j → j < n →
      ∃ z : ℕ → Z, z 0 = mark j ∧ z (fee j) = cut j ∧
        ∀ i < fee j, good z i ∧ (z i).1 ≠ 14 ∧ (z i).1 ≠ 10) →
    let d := n.minFac
    let atJ := fun t : ℕ => 3 + ∑ j ∈ Finset.Ico 2 t, (fee j + 2*(n % j)+2)
    let t := atJ d + (if d=n then 1 else fee d)
    let last := if d=n then ((14,b+n+2,band (fun i => decide (b < i ∧ i < b+n))) : Z)
      else ((10,b+d,band (fun i => decide (b < i ∧ (k = false ∨ i ≠ b+d+1)))) : Z)
    4 ≤ t ∧ ∃ w : ℕ → Z, w 0 = (14,b,band (fun _ => true)) ∧ w t = last ∧
      (∀ j, 2 ≤ j → j ≤ d → w (atJ j) = mark j ∧
        (j < n → w (atJ j + fee j) = cut j)) ∧
      ∀ i < t, good w i ∧ ((w i).1 = 14 ↔ i = 0) ∧
        ((w i).1 = 10 → (w i).2.2 (w i).2.1 = false)) := by
  intro T
  dsimp only
  intro k h hk a14 a9 a2 a3 a10 l turn a u b f n hn hn' trial
  let d := n.minFac
  have hd : 2 ≤ d := (Nat.minFac_prime (n:=n) (by omega)).two_le
  have dn : d ≤ n := Nat.minFac_le (by omega)
  have dv : d ∣ n := Nat.minFac_dvd n
  let w := go T (init b f n)
  have hw : Runs T w := by
    intro i z hz
    change (tick T (w i)).getD (init b f n) = z
    rw [hz];rfl
  have start : w 0 = init b f n := rfl
  obtain ⟨m2,first,safe⟩ := entrance hn a14 a9 a2 u w hw start
  have test (j : ℕ) (hj : 2 ≤ j) (jn : j < n) :
      Path T b n (mark b f n j) (cut b f n k j) (fee n j) := by
    obtain ⟨z,s,e,p⟩ := trial j hj jn
    exact follow z s e p
  have all (j : ℕ) (hj : 2 ≤ j) (jd : j ≤ d) :
      w (atJ n j) = mark b f n j ∧ ∀ i, 1 ≤ i → i < atJ n j → Safe T b n w i := by
    induction j, hj using Nat.le_induction with
    | base =>
      rw [show atJ n 2 = 3 by simp [atJ]]
      exact ⟨m2,safe⟩
    | succ j hj ih =>
      have jn : j < n := by omega
      have jp : 0 < n % j := by
        apply Nat.pos_of_ne_zero
        intro z
        have f' := Nat.minFac_le_of_dvd hj (Nat.dvd_of_mod_eq_zero z)
        change d ≤ j at f'
        omega
      obtain ⟨old,s⟩ := ih (by omega)
      rw [advance n j hj]
      have step := (test j hj jn).thenP (reset f hk a2 a10 l turn a u j (by omega) jn jp)
      obtain ⟨new,ss⟩ := step w hw (atJ n j) old
      refine ⟨new,?_⟩
      intro i lo hi
      exact if e : i < atJ n j then s i lo e else ss i (by omega) hi
  let t := atJ n d + (if d=n then 1 else fee n d)
  have stop : Path T b n (mark b f n d) (last b f n k d) (if d=n then 1 else fee n d) := by
    split
    · next e => rw [e];exact endPrime k hn' a3
    · next e =>
      rw [← endComposite b f k d (by omega) dv]
      exact test d hd (by omega)
  obtain ⟨md,sd⟩ := all d hd le_rfl
  obtain ⟨out,se⟩ := stop w hw (atJ n d) md
  refine ⟨endTime n d dn dv,w,start,out,?_,?_⟩
  · intro j hj jd
    have m := (all j hj jd).1
    exact ⟨m,fun lt => (test j hj lt w hw _ m).1⟩
  intro i hi
  change i < t at hi
  by_cases z : i = 0
  · subst i
    refine ⟨⟨first,?_,?_⟩,?_,?_⟩
    · rw [start];exact le_rfl
    · rw [start];change b ≤ b+n+1;omega
    · exact iff_of_true rfl rfl
    · intro zz;rw [start] at zz;change (14:Fin 18) = 10 at zz;exact absurd zz (by decide)
  have good : Safe T b n w i :=
    if lt : i < atJ n d then sd i (by omega) lt else se i (by omega) hi
  exact ⟨good.1,iff_of_false good.2.1 z,good.2.2⟩
