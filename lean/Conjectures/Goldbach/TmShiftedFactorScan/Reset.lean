import Conjectures.Goldbach.TmShiftedFactorScan.Tapes
open Finset
namespace ShiftF

variable {T : Machine} {b : ℤ} {f : Tape} {n : ℕ} {h k : Bool}

theorem scan (P J : ℤ) (hb : b < P) (hp : P < J) (hj : J < b+n)
    (l : T 4 false = act (!h) false 4) (turn : T 4 true = act true true 15)
    (r : T 15 (!h) = act true true 15) (m : ℕ) (hm : P+1+m=J) :
    Path T b n (4,J-1,left b f n k h P J (J-1)) (15,J,right b f n k h P J J) (m+1+m) := by
  have a (i : ℕ) (hi : i ≤ m) :
      Path T b n (4,J-1,left b f n k h P J (J-1)) (4,J-1-i,left b f n k h P J (J-1-i)) i := by
    induction i with
    | zero => simp only [Nat.cast_zero,sub_zero];apply stay
    | succ i ih =>
      apply (ih (by omega)).thenP
      have hx : P<J-1-i := by omega
      have hy : J-1-i<J := by omega
      apply one (v:=!h) (r:=false)
      · rw [readL _ _ _ _ _ P J hb hp hj _ hx hy];exact l
      · simp;omega
      · rw [show J-1-↑(i+1 : ℕ) = J-1-i-1 by omega]
        exact writeL _ _ _ _ _ P J hb hp hj _ hx hy
      · omega
      · omega
      · decide
      · intro e;exact absurd e (by decide)
  have c (i : ℕ) (hi : i ≤ m) :
      Path T b n (15,P+1,right b f n k h P J (P+1)) (15,P+1+i,right b f n k h P J (P+1+i)) i := by
    induction i with
    | zero => simp only [Nat.cast_zero,add_zero];apply stay
    | succ i ih =>
      apply (ih (by omega)).thenP
      have hx : P<P+1+i := by omega
      have hy : P+1+i<J := by omega
      apply one (v:=true) (r:=true)
      · rw [readR _ _ _ _ _ P J hb hp hj _ hx hy];exact r
      · simp;omega
      · rw [show P+1+↑(i+1 : ℕ) = P+1+i+1 by omega]
        exact writeR _ _ _ _ _ P J hb hp hj _ hx hy
      · omega
      · omega
      · decide
      · intro e;exact absurd e (by decide)
  have x := a m le_rfl
  have y := c m le_rfl
  rw [show J-1-m=P by omega] at x
  rw [hm] at y
  refine (x.thenP ?_).thenP y
  apply one (v:=true) (r:=true)
  · rw [readP _ _ _ _ _ P J hb hp hj];exact turn
  · rfl
  · exact writeP _ _ _ _ _ P J hb hp hj
  · omega
  · omega
  · decide
  · intro e;exact absurd e (by decide)

theorem reset (f : Tape)
    (hk : h = true → k = false) (a2 : T 2 true = act false true 3)
    (a10 : T 10 false = act (h || k) false 4)
    (l : T 4 false = act (!h) false 4) (turn : T 4 true = act true true 15)
    (a : T 15 false = (if h then act true true 15 else if k then act false true 3 else act true true 2))
    (u : T 15 true = (if h then act true true 2 else act true true 15))
    (j : ℕ) (jp : 0 < j) (jn : j < n) (hr : 0 < n % j) :
    Path T b n (cut b f n k j) (mark b f n (j+1)) (2*(n % j)+2) := by
  have rj := Nat.mod_lt n jp
  let P : ℤ := b + ↑(j-n % j)
  let J : ℤ := b+j
  have hb : b<P := by unfold P;omega
  have hp : P<J := by
    unfold P J
    have cc : j - n % j < j := Nat.sub_lt jp hr
    exact add_lt_add_right (Int.ofNat_lt.mpr cc) b
  have hj : J<b+n := by unfold J;omega
  have r : T 15 (!h) = act true true 15 := by cases h <;> simp_all
  have s : T 15 (h || k) = act true true (if k then 15 else 2) := by
    cases h <;> cases k <;> simp_all
  have e : T (if k then 15 else 2) (!k) = act false true 3 := by
    cases h <;> cases k <;> simp_all
  have start : Path T b n (cut b f n k j) (4,J-1,left b f n k h P J (J-1)) 1 := by
    unfold cut
    apply one (v:=h || k) (r:=false)
    · rw [readCut _ f _ k P J hb hp hj];exact a10
    · rfl
    · exact writeCut _ f _ k h P J hb hp hj
    · omega
    · omega
    · decide
    · exact fun _ => readCut _ f _ k P J hb hp hj
  have mid := scan (T:=T) (f:=f) (k:=k) P J hb hp hj l turn r (n % j - 1)
    (by unfold P J;omega)
  have x : Path T b n (15,J,right b f n k h P J J)
      ((if k then 15 else 2),J+1,put (right b f n k h P J J) J true) 1 := by
    apply one (v:=true) (r:=true)
    · rw [readJ _ f _ k h P J hb hp hj];exact s
    · rfl
    · rfl
    · omega
    · omega
    · decide
    · intro z;exact absurd z (by decide)
  rw [show 2*(n % j)+2 = 1+((n % j-1)+1+(n % j-1))+1+1 by omega]
  apply ((start.thenP mid).thenP x).thenP
  unfold mark
  apply one (v:=false) (r:=true)
  · rw [readNext _ f _ k h P J hb hp hj];exact e
  · simp;omega
  · rw [show b+↑(j+1 : ℕ) = J+1 by omega]
    exact writeNext _ f _ k h P J hb hp hj
  · omega
  · omega
  · cases k <;> decide
  · cases k <;> intro z <;> exact absurd z (by decide)

end ShiftF
