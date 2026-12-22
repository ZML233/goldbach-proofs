import Mathlib
import Conjectures.Goldbach.DswStepCellSumFive.Proof

/- For the characteristic-five stratum of the Du–Shen–Wang estimates.
   FiveGrid.window restricts the support. FiveGrid.corn clears the fixed
   denominator, and round_up checks the ceiling in the required direction.
   The 43,211 terms are summed in disjoint, kernel-checked row blocks. -/

theorem Conjectures.Goldbach.DswStepCellSumFive : (by
  classical
  exact
    let c : ℚ := 3768155/10000000
    let r : ℚ := 1416483/10000000
    let g := fun k : ℕ =>
      let t : ℚ := ((k : ℚ) + 1/2)/7200
      let m := max (365/1000) ((min (4*t-1) ((3-2*t)/5) + t + (1-2*t)/5)/2)
      if k+1 < 2700 then (⌊10000000 * (t*m-c*(t+m)+r)/(m-1/3)⌋ : ℤ) / (10000000 : ℚ) else 0
    let B := fun (i d : ℕ) =>
      if i+1 ≤ 2*d then 7200/(i : ℚ) else max (7200/(i : ℚ)) (71*7200/(125*(d : ℚ)))
    let W := fun (j i : ℕ) =>
      let d := 7200 - 2*(j+1)
      let b := 7200 - 2*(i+1)
      let F := fun (s t : ℕ) =>
        let u := (s : ℚ)/7200
        let v := (t : ℚ)/7200
        |u*v-c*(u+v)+r-g i*(v-1/3)-g j*(u-1/3)|
      ⌈(10:ℚ)^23 * 6*71 * B i d * B j b * (F i j + F (i+1) j + F i (j+1) + F (i+1) (j+1)) /
        (125 * (d:ℚ)^2 * (if i=j then 2 else 1))⌉₊
    (∑ j ∈ Finset.Ico 2400 3420, ∑ i ∈ Finset.Ico j 3420,
      if i ≤ 4*(j+1)-7200 ∧ 5*i+2*j ≤ 21600 ∧ 5*(i+1) ≥ 7200 + 3*j ∧ (14*j+8*i ≤ 64800 ∨ j+6*i ≤ 21600)
      then W j i else 0) ≤ 205892 * 10^14) := by
  exact FiveGrid.allRows

