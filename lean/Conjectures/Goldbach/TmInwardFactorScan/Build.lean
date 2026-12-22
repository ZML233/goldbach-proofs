import Conjectures.Goldbach.TmInwardFactorScan.Connect
import Conjectures.Goldbach.TmInwardFactorScan.Trace
open Finset
namespace Inward

variable {T : Table} {r w : Bool} {b : ℤ} {f : Tape} {n j : ℕ}

theorem buildAll (L : Rules T r w) (S : Scan T r) (b : ℤ) (f : Tape) (hn : 4 ≤ n)
    (hj : 2 ≤ j) (H : ∀ k, 2 ≤ k → k < j → more n k) :
    Ready n j ∧ ∃ v : ℕ → Z, v 0 = (14,b,raw b f n) ∧
    (∀ i, 2 ≤ i → i ≤ j → v (time n i) = cp w b f n i) ∧ Run T b n (time n j) v := by
  induction j,hj using Nat.le_induction with
  | base =>
    obtain ⟨A,B⟩ := init L b f hn
    have C := B.trans (pass L S b f hn (twoReady hn))
    let v : ℕ → Z := fun i => if i = 0 then (14,b,raw b f n) else boot b f n
    have V : Run T b n 1 v := by
      intro i hi
      obtain rfl : i = 0 := by omega
      exact ⟨Or.inl rfl,A,le_rfl,by simp [v];omega⟩
    have eq : time n 2 = 1+(4+fee n 2) := by simp [time];omega
    obtain ⟨u,P,U,R⟩ := append (q := 4+fee n 2) V C
    rw [← eq] at R U
    refine ⟨twoReady hn,u,P 0 (by omega),?_,R⟩
    intro i li ui
    rwa [show i=2 by omega]
  | succ j hj ih =>
    obtain ⟨A,v,V,W,R⟩ := ih (fun i l h => H i l (by omega))
    have M := H j hj (by omega)
    have D := afterReady M
    have C := (continueScan L b f hn A M).trans (pass L S b f hn D)
    rw [← W j hj le_rfl] at C
    obtain ⟨u,P,U,F⟩ := append R C
    rw [← time_next n hj] at U F
    refine ⟨D,u,(P 0 (by omega)).trans V,?_,F⟩
    intro i li hi
    by_cases e : i=j+1
    · rw [e];exact U
    exact (P _ (later _ li (by omega))).trans (W i li (by omega))

theorem total (L : Rules T r w) (S : Scan T r) (b : ℤ) (f : Tape) (hn : 4 ≤ n) :
    ∃ d : ℕ, 2 ≤ d ∧ tgt n d ∧
      let last := time n d + (if n.Prime then 2+gap n d else 0)
      ∃ v : ℕ → Z, v 0 = (14,b,raw b f n) ∧ v last = out r w b f n d ∧
        (∀ j, 2 ≤ j → j ≤ d → v (time n j) = cp w b f n j) ∧ Run T b n last v := by
  obtain ⟨d,V,E,H⟩ := chooseEnd hn
  obtain ⟨R,v,A,B,C⟩ := buildAll L S b f hn V.1 H
  have Q := quit L b f hn R E
  rw [← B d V.1 le_rfl] at Q
  obtain ⟨u,P,U,F⟩ := append C Q
  exact ⟨d,V.1,E,u,(P 0 (by omega)).trans A,U,
    fun j l h => (P _ (later n l h)).trans (B j l h),F⟩

end Inward
