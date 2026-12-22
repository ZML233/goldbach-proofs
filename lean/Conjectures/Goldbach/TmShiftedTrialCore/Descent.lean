import Conjectures.Goldbach.TmShiftedTrialCore.Round
namespace ShiftTrial
variable {T : Table} {w : Bool}

def divMax (n : ℕ) := n/n.minFac

theorem factors {n : ℕ} (hn : 3 ≤ n) :
    1 ≤ divMax n ∧ divMax n+2 ≤ n ∧ divMax n ∣ n ∧
    (∀ d, divMax n < d → d < n → ¬d ∣ n) ∧ (n.Prime ↔ divMax n = 1) := by
  have h2 := (Nat.minFac_prime (show n ≠ 1 by omega)).two_le
  have h1 : 1 ≤ divMax n := (Nat.le_div_iff_mul_le (by omega : 0 < n.minFac)).2
    (by rw [one_mul]; exact Nat.minFac_le (by omega))
  have ht : divMax n * 2 ≤ n := (Nat.mul_le_mul_left (divMax n) h2).trans_eq
    (Nat.div_mul_cancel (Nat.minFac_dvd n))
  have hm : ∀ d, divMax n < d → d < n → ¬ d ∣ n := by
    intro d hd hd' hdv
    have hk : 2 ≤ n/d := by
      have he := Nat.div_mul_cancel hdv
      by_contra h
      have hle := Nat.mul_le_mul_right d (show n/d ≤ 1 by omega)
      omega
    have hmn := Nat.minFac_le_of_dvd hk (Nat.div_dvd_of_dvd hdv)
    have hh := Nat.div_le_div_left (a:=n) hmn (by omega)
    rw [Nat.div_div_self hdv (by omega)] at hh
    exact hd.not_ge hh
  refine ⟨h1,by omega,Nat.div_dvd_of_dvd (Nat.minFac_dvd _),hm,?_⟩
  constructor
  · intro hp
    unfold divMax
    rw [hp.minFac_eq,Nat.div_self (by omega)]
  · intro he
    exact Nat.prime_def_lt'.mpr ⟨by omega,fun d hd hd' => hm d (by omega) hd'⟩

def result (w : Bool) (n : ℕ) : C :=
  if n = 1 then (4,[true,false],[false])
  else if n.Prime then (14,w::home n,[])
  else (2,home (n-divMax n+1),O (divMax n-1) [false])

def cost (n : ℕ) := (n+2)*cap n

namespace Rules
variable (h : Rules T w)
include h

theorem onHit (n d z b a : ℕ) (hn : 3 ≤ n) (hz : z=n-d-1) (hd : d=divMax n)
    (he : d=b+a+1) (hm : d ∣ a+2) :
    P T (check z b a) (result w n) (cap n) := by
  obtain ⟨_,hu,_,_,hp⟩ := factors hn
  have hle := Nat.le_of_dvd (show 0 < a+2 by omega) hm
  unfold result
  rw [if_neg (by omega : n ≠ 1),← hd]
  cases b with
  | zero =>
    have hd1 : d ∣ 1 := (Nat.dvd_add_right (dvd_refl d)).mp
      (show d ∣ d+1 by rwa [show d+1=a+2 by omega])
    have h1 := Nat.eq_one_of_dvd_one hd1
    have ha : a=0 := by omega
    subst a
    rw [if_pos (hp.mpr (by omega)),show n=z+2 by omega]
    exact ((h.R10T (home (z+1)) [false]).join (h.R3F _ _)).pad (by unfold cap; omega)
  | succ b =>
    have hb : b=0 := by omega
    subst b
    rw [if_neg (show ¬n.Prime from fun ht => (by have := hp.mp ht; omega)),show n-d+1=z+2 by omega,show d-1=a+1 by omega]
    exact (h.R10F (home (z+1)) (O (a+1) [false])).pad (by unfold cap; omega)

theorem onMiss (n d z b a : ℕ) (hz : z=n-d-1) (hn : d ≤ n) (hd : 2 ≤ d)
    (he : d=b+a+1) (hm : ¬d ∣ a+2) :
    P T (check z b a) (start n (d-1)) (cap n) := by
  unfold start
  rw [show n-(d-1)-2=z by omega]
  match b with
  | 0 =>
    cases a with
    | zero => omega
    | succ a =>
      rw [show d-1-1=a by omega]
      exact ((h.R10T (home (z+1)) (O (a+1) [false])).join (h.next0 z a)).pad (by
        unfold cap; omega)
  | 1 => exact (hm (by rw [show a+2=d by omega])).elim
  | b+2 =>
    rw [show d-1-1=a+b+1 by omega]
    exact (h.nextLong z b a).pad (by unfold cap; omega)

theorem descent (n : ℕ) (hn : 3 ≤ n) (d : ℕ) (hd : divMax n ≤ d) (hu : d+2 ≤ n) :
    P T (start n d) (result w n) (d*cost n) := by
  obtain ⟨hp,_,hv,hm,_⟩ := factors hn
  induction d with
  | zero => omega
  | succ d ih =>
    obtain ⟨b,a,he,hh,p⟩ := h.trial n (d+1) (by omega) hu
    rw [Nat.succ_mul]
    by_cases eq : d+1 = divMax n
    · have ph := h.onHit n (d+1) (n-(d+1)-1) b a hn rfl eq he (hh.mp (eq.symm ▸ hv))
      exact (p.join ph).pad (by
        have hc : (n+1)*cap n + cap n = cost n := (Nat.succ_mul (n+1) _).symm
        omega)
    · have ph := h.onMiss n (d+1) (n-(d+1)-1) b a rfl (by omega) (by omega) he
        (fun dv => hm (d+1) (by omega) (by omega) (hh.mpr dv))
      exact ((p.join ph).join (ih (by omega) (by omega))).pad (by
        have hc : (n+1)*cap n + cap n = cost n := (Nat.succ_mul (n+1) _).symm
        omega)

end Rules
end ShiftTrial
