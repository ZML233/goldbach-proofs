import Conjectures.ArxivProblems.TriangularMinusOne.AssemblyZigEnd

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical
noncomputable section

namespace Vacancy

lemma eliminate {C : ContainerData} (P : PhysicalComplex C) : False := by
  let G := gluedHomotopyDiskPlane P
  have low : 2 ≤ (gluedPlaneTri P).totalP := G.toDefectPlane.lemma_minmass
  have high : (gluedPlaneTri P).totalP ≤ 3 := totalP_le_three G (gluedPhysPlane P) rfl
  have two : (gluedPlaneTri P).totalP = 2 := by
    have aux : ∀ n : ℕ, 2 ≤ n → n ≤ 3 → n ≠ 3 → n = 2 := by
      intro n a b c; omega
    exact aux _ low high (no_three P)
  rcases prop_p2_glued P two with
    ⟨o,x,y,_,_,_,m,dx,dy,exc,d,e,h,p,_,q,g⟩ |
    ⟨x,y,u,v,xy,_,_,_,_,uv,dx,dy,du,dv,exc,e,b,c,hx,hy,_,hb,_,hc,pl,pr,_,g⟩
  · exact no_fan P o x y m dx dy exc d e h p q g
  · exact no_zig P x y u v xy uv dx dy du dv exc e b c hx hy hb hc pl pr g

lemma standard {k : ℕ} (hk : 1 ≤ k) {s : ℝ} (hs : 0 < s) {P : Finset Pt}
    (hc : P.card = Tnum k - 1)
    (sep : Set.Pairwise (P : Set Pt) (fun x y => 1 ≤ dist x y))
    (sub : (P : Set Pt) ⊆ stdTri s) : (k:ℝ) ≤ s := by
  by_cases h : 3 ≤ k
  · by_contra! e
    exact eliminate (glued_plane_of_counterexample h e hc sep sub).2
  rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl
  · have h2 : 1 < P.card := by rw [hc]; decide
    obtain ⟨a,ha,b,hb,t⟩ := Finset.one_lt_card.mp h2
    rw [Nat.cast_one]
    exact (sep ha hb t).trans (stdTri_dist_le hs.le (sub ha) (sub hb))
  · norm_num
    exact stdTri_five_pts_side_ge_two hs (hc.trans (by decide)) sep sub

theorem packing (k : ℕ) (hk : 2 ≤ k) (P : Finset Pt) (s : ℝ)
    (hc : P.card = k * (k + 1) / 2 - 1)
    (sep : Set.Pairwise (P : Set Pt) (fun x y => 1 ≤ dist x y))
    (hull : ∃ V : Finset Pt, V.card = 3 ∧ (V : Set Pt).Pairwise (fun x y => dist x y = s) ∧
      (P : Set Pt) ⊆ convexHull ℝ (V : Set Pt)) : (k:ℝ) - 1 ≤ s := by
  obtain ⟨V,hv,hp,sub⟩ := hull
  have hs : 0 < s := by
    obtain ⟨a,ha,b,hb,t⟩ := Finset.one_lt_card.mp (show 1 < V.card by omega)
    rw [← hp ha hb t]; exact dist_pos.mpr t
  obtain ⟨f,iso,inside⟩ := exists_isometry_to_stdTri hs hv hp
  have inj : Function.Injective f := by
    intro a b e; apply dist_eq_zero.mp; rw [← iso,e,dist_self]
  rw [← Nat.cast_one (R := ℝ),← Nat.cast_sub (by omega : 1 ≤ k)]
  refine standard (by omega) hs (P := P.image f) ?_ ?_ ?_
  · rw [Finset.card_image_of_injective _ inj,hc,Tnum,show k-1+1=k by omega,
      show k-1+2=k+1 by omega]
  · intro x hx y hy ne
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    rw [iso]; exact sep ha hb (fun e => ne (congrArg f e))
  · intro v hv
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
    exact inside _ (sub hx)

end Vacancy
end

end Conjectures.ArxivProblems.TriangularMinusOneAux
