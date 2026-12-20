import Mathlib

theorem Conjectures.Goldbach.Hpz38sCross : (by
  classical
  exact
    ∀ (A B C D T : Finset ℤ),
      (A ×ˢ B).image (fun z => z.1 + z.2) ⊆ T →
      (C ×ˢ D).image (fun z => z.1 + z.2) ⊆ T →
      (∑ t ∈ T, ((A ×ˢ B).filter (fun z => z.1+z.2=t)).card *
        ((C ×ˢ D).filter (fun z => z.1+z.2=t)).card) =
      ∑ d ∈ (A ×ˢ C).image (fun z => z.2-z.1),
        (A.filter (fun x => x+d ∈ C)).card * (B.filter (fun y => y-d ∈ D)).card) := by
  classical
  intro A B C D T hab _
  let cnt := fun t => ((C ×ˢ D).filter (fun z => z.1+z.2=t)).card
  let hits := fun d => (B.filter (fun y => y-d ∈ D)).card
  let dif := fun z : ℤ × ℤ => z.2-z.1
  have first := Finset.sum_fiberwise_of_maps_to'
    (s:=A ×ˢ B) (t:=T) (g:=fun z => z.1+z.2)
    (fun z hz => hab (Finset.mem_image_of_mem _ hz)) cnt
  have last := Finset.sum_fiberwise_of_maps_to'
    (s:=A ×ˢ C) (t:=(A ×ˢ C).image dif) (g:=dif)
    (fun z hz => Finset.mem_image_of_mem _ hz) hits
  have hk (d : ℤ) : ((A ×ˢ C).filter fun z => dif z = d).card =
      (A.filter (fun x => x+d ∈ C)).card := by
    have he (x y : ℤ) : dif (x,y) = d ↔ y = x+d := by dsimp [dif]; omega
    simp only [Finset.card_filter, Finset.sum_product, he]
    simp
  simp only [Finset.sum_const, smul_eq_mul] at first last
  simp_rw [hk] at last
  refine first.trans (Eq.trans ?_ last.symm)
  rw [Finset.sum_product, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => ?_
  have he (y z v : ℤ) : z+v=x+y ↔ v=y-(z-x) := by omega
  simp only [cnt,hits,dif,Finset.card_filter,Finset.sum_product,he]
  rw [Finset.sum_comm]
  simp
