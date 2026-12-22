import Conjectures.Goldbach.TmShiftedFactorScan.Tapes
open Finset
namespace ShiftF

variable {T : Machine} {b : ℤ} {f : Tape} {n : ℕ} {h k : Bool}

theorem entrance (hn : 2 ≤ n)
    (a14 : T 14 true = act false true (if h then 15 else 9))
    (a9 : h = false → T 9 true = act true true 2)
    (a2 : T 2 true = act false true 3)
    (u : T 15 true = (if h then act true true 2 else act true true 15))
    (w : ℕ → Z) (hw : Runs T w) (start : w 0 = init b f n) :
    w 3 = mark b f n 2 ∧ tick T (w 0) = some (w 1) ∧
    ∀ i, 1 ≤ i → i < 3 → Safe T b n w i := by
  let g := band b f n fun i => decide (b < i)
  have step : tick T (w 0) = some ((if h then 15 else 9),b+1,g) := by
    have tr : band b f n (fun _ => true) b = true := by unfold band;grind
    have eq : put (band b f n (fun _ => true)) b false = g := by
      funext i
      simp only [put,g,band]
      grind
    rw [start]
    simp only [init,tick,tr,a14,act,Option.map_some,ite_true,eq]
  have s1 := hw _ _ step
  have a : T (if h then 15 else 9) true = act true true 2 := by
    cases h <;> simp_all
  have p : Path T b n ((if h then 15 else 9),b+1,g) (2,b+2,g) 1 := by
    apply one (v:=true) (r:=true)
    · rw [show g (b+1) = true by unfold g band;grind];exact a
    · simp; omega
    · funext i;simp only [put,g,band];grind
    · omega
    · omega
    · cases h <;> decide
    · cases h <;> intro z <;> exact absurd z (by decide)
  have q : Path T b n (2,b+2,g) (mark b f n 2) 1 := by
    unfold mark
    apply one (v:=false) (r:=true)
    · rw [show g (b+2) = true by unfold g band;grind];exact a2
    · simp
    · funext i;simp only [put,g,band];norm_num;grind
    · omega
    · omega
    · decide
    · intro z;exact absurd z (by decide)
  obtain ⟨out,hout⟩ := (p.thenP q) w hw 1 s1
  exact ⟨out,step.trans (congrArg some s1.symm),hout⟩

theorem endPrime (k : Bool) (hn : f (b+n+1) = false) (a3 : T 3 false = act false true 14) :
    Path T b n (mark b f n n) (last b f n k n) 1 := by
  unfold mark last
  rw [ite_eq_left rfl]
  apply one (v:=false) (r:=true)
  · have r : band b f n (fun i => decide (b < i ∧ i ≠ b+n)) (b+n+1) = false := by
      unfold band;grind
    rw [r];exact a3
  · simp; omega
  · funext i
    by_cases he : i=b+n+1
    · subst i;simp [put,band,hn]
    simp only [put,band,ite_eq_right he]
    split
    · exact decide_eq_decide.mpr (by omega)
    rfl
  · omega
  · omega
  · decide
  · intro z;exact absurd z (by decide)

theorem endComposite (b : ℤ) (f : Tape) (k : Bool) (d : ℕ)
    (hd : d < n) (dv : d ∣ n) : cut b f n k d = last b f n k d := by
  unfold cut last
  rw [ite_eq_right hd.ne,Nat.mod_eq_zero_of_dvd dv,Nat.sub_zero]
  congr 2
  funext i
  by_cases he : i=b+d+1
  · subst i
    cases k <;> simp only [band] <;> grind
  have tr : i ≤ b+d ∨ b+d<i := by omega
  simp [band,he,tr]

theorem advance (n j : ℕ) (hj : 2 ≤ j) :
    atJ n (j+1) = atJ n j + (fee n j + (2*(n % j)+2)) := by
  unfold atJ
  rw [sum_Ico_succ_top hj]
  omega

theorem endTime (n d : ℕ) (hd : d ≤ n) (dv : d ∣ n) :
    4 ≤ atJ n d + (if d=n then 1 else fee n d) := by
  have ge : 3 ≤ atJ n d := Nat.le_add_right _ _
  split
  · omega
  · unfold fee
    rw [Nat.mod_eq_zero_of_dvd dv,zero_mul]
    have h : 1*(n+4) ≤ (n-d)*(n+4) := Nat.mul_le_mul_right _ (by omega)
    omega

end ShiftF
