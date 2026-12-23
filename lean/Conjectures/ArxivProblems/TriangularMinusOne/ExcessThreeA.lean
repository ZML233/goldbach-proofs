import Conjectures.ArxivProblems.TriangularMinusOne.ExcessLarge4

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}


/- Section 8.1. The signed bound shortens all the arms at a degree-nine
root to single edges, so the contour equations are finite tests. -/

private lemma nine_two_check (i j : Fin 6) :
    eNormSq (eSub (unitVec i) (rotEis 2 (unitVec i))) ≠
    eNormSq (eSub (unitVec j) (rotEis 1 (unitVec j))) := by
  revert i j
  decide

set_option maxHeartbeats 800000 in
private lemma nine_three_check (i j : Fin 9) (h : i < j) :
    let a := unitVec 0
    let b := unitVec (-Fin.ofNat 6 i.val)
    let c := unitVec (-Fin.ofNat 6 j.val)
    let x := eSub a (rotEis 1 a)
    let y := rotEis 1 (eSub b (rotEis 1 b))
    let z := rotEis 2 (eSub c (rotEis 1 c))
    ¬ (eAdd (eAdd x y) z = (0,0) ∧
        -eCross a (rotEis 1 a) - eCross b (rotEis 1 b) - eCross c (rotEis 1 c) +
        eCross x y = -2) := by
  revert i j
  decide

lemma no_945_spokes (G : HomotopyDiskPlane D V) {o a b : V}
    (ho : G.deg o = 9) (ha : G.deg a = 4) (hb : G.deg b = 5)
    (honly : ∀ z, G.deg z ≠ 6 → z = o ∨ z = a ∨ z = b)
    (hoa : G.toPlaneTri.adj o a) (hob : G.toPlaneTri.adj o b) : False := by
  obtain ⟨e,ev,eh⟩ := hoa
  obtain ⟨f,fv,fh⟩ := hob
  have oa : o ≠ a := fun h => by rw [h] at ho; omega
  have ob : o ≠ b := fun h => by rw [h] at ho; omega
  have ab : a ≠ b := fun h => by rw [h] at ha; omega
  have he : DartPath G.T [e] := ⟨by simp, fun ⟨_, hi⟩ => by simp at hi⟩
  have hf : DartPath G.T [f] := ⟨by simp, fun ⟨_, hi⟩ => by simp at hi⟩
  obtain ⟨r,i,_,_,_,_,hn,_⟩ := two_star_contour_eq G o a b oa ob ab honly [e] [f] he hf
    ev eh fv fh (by simp) (by simp) (by simp [ev,oa]) (by simp [fv,ob])
    (fun ⟨_, hi⟩ => by simp at hi) (fun ⟨_, hi⟩ => by simp at hi)
    (by simp [ab]) (fun h => ab (eh.symm.trans (by rw [show e = f from h,fh])))
  simp only [List.length_singleton, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    ha, hb] at hn
  exact nine_two_check i (i + -Fin.ofNat 6 4 - Fin.ofNat 6 r) hn

private lemma nine_ordered (G : HomotopyDiskPlane D V) {o a b c : V}
    (ho : G.deg o = 9) (ha : G.deg a = 5) (hb : G.deg b = 5) (hc : G.deg c = 5)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (honly : ∀ z, G.deg z ≠ 6 → z = o ∨ z = a ∨ z = b ∨ z = c)
    {e f g : D} (ev : G.T.vert e = o) (eh : G.T.head e = a)
    (fv : G.T.vert f = o) (fh : G.T.head f = b)
    (gv : G.T.vert g = o) (gh : G.T.head g = c)
    {i j : ℕ} (hi : 0 < i) (hij : i < j) (hj : j < 9)
    (hif : G.T.rotVInv^[i] e = f) (hjg : G.T.rotVInv^[j] e = g) : False := by
  have oa : o ≠ a := fun h => by rw [h] at ho; omega
  have ob : o ≠ b := fun h => by rw [h] at ho; omega
  have oc : o ≠ c := fun h => by rw [h] at ho; omega
  have arm : ∀ t, DartPath G.T [t] := fun _ => ⟨by simp, fun ⟨_, h⟩ => by simp at h⟩
  have h := three_star_contour_eq G o a b c oa ob oc ab ac bc honly [e] [f] [g]
    (arm e) (arm f) (arm g) ev eh fv fh gv gh (by simp) (by simp) (by simp)
    (by simp [ev,oa]) (by simp [fv,ob]) (by simp [gv,oc])
    (fun ⟨_, h⟩ => by simp at h) (fun ⟨_, h⟩ => by simp at h) (fun ⟨_, h⟩ => by simp at h)
    (by simp [ab]) (by simp [ac]) (by simp [bc]) i j hi hij (by rwa [ho]) hif hjg
  simp only [List.length_singleton, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    ha, hb, hc] at h
  exact nine_three_check ⟨i,by omega⟩ ⟨j,hj⟩ hij h

lemma no_9555_spokes (G : HomotopyDiskPlane D V) {o a b c : V}
    (ho : G.deg o = 9) (ha : G.deg a = 5) (hb : G.deg b = 5) (hc : G.deg c = 5)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (honly : ∀ z, G.deg z ≠ 6 → z = o ∨ z = a ∨ z = b ∨ z = c)
    (hoa : G.toPlaneTri.adj o a) (hob : G.toPlaneTri.adj o b) (hoc : G.toPlaneTri.adj o c) : False := by
  obtain ⟨e,ev,eh⟩ := hoa
  obtain ⟨f,fv,fh⟩ := hob
  obtain ⟨g,gv,gh⟩ := hoc
  obtain ⟨i,hi,hif⟩ := rotVInv_trans G.toPlaneTri e f (ev.trans fv.symm)
  obtain ⟨j,hj,hjg⟩ := rotVInv_trans G.toPlaneTri e g (ev.trans gv.symm)
  rw [ev,ho] at hi hj
  have hi0 : i ≠ 0 := by
    rintro rfl
    exact ab (eh.symm.trans ((congrArg G.T.head (show e = f from hif)).trans fh))
  have hj0 : j ≠ 0 := by
    rintro rfl
    exact ac (eh.symm.trans ((congrArg G.T.head (show e = g from hjg)).trans gh))
  have hij : i ≠ j := by
    rintro rfl
    exact bc (fh.symm.trans ((congrArg G.T.head (hif.symm.trans hjg)).trans gh))
  rcases lt_or_gt_of_ne hij with h | h
  · exact nine_ordered G ho ha hb hc ab ac bc honly ev eh fv fh gv gh (by omega) h hj hif hjg
  · exact nine_ordered G ho ha hc hb ac ab bc.symm
      (fun z hz => (honly z hz).imp_right (Or.imp_right Or.symm))
      ev eh gv gh fv fh (by omega) h hi hjg hif


lemma excess_three_neg (B : PhysPlane D V) (hp : B.toPlaneTri.totalP = 3) :
    (∃ a b, a ≠ b ∧ B.deg a = 4 ∧ B.deg b = 5 ∧ B.negVerts = {a,b}) ∨
    (∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ B.deg a = 5 ∧ B.deg b = 5 ∧ B.deg c = 5 ∧
      B.negVerts = {a,b,c}) := by
  have hsum : ∑ v ∈ B.negVerts, B.toPlaneTri.negExc v = 3 := by
    rw [← hp, B.toPlaneTri.totalP_eq_totalN]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro v _ hn
    have : ¬ B.deg v < 6 := fun h => hn (B.mem_negVerts_iff.mpr h)
    unfold PlaneTri.negExc; omega
  have h1 : ∑ _v ∈ B.negVerts, 1 ≤ ∑ v ∈ B.negVerts, B.toPlaneTri.negExc v := by
    apply Finset.sum_le_sum
    intro v hv; have := B.mem_negVerts_iff.mp hv
    unfold PlaneTri.negExc; omega
  have h2 : ∑ v ∈ B.negVerts, B.toPlaneTri.negExc v ≤ ∑ _v ∈ B.negVerts, 2 := by
    apply Finset.sum_le_sum
    intro v _; have := B.deg_ge_four v
    unfold PlaneTri.negExc; omega
  simp only [Finset.sum_const,smul_eq_mul,Nat.cast_id,mul_one] at h1 h2
  rcases (by omega : B.negVerts.card = 2 ∨ B.negVerts.card = 3) with h | h
  · left
    obtain ⟨a,b,ab,hN⟩ := Finset.card_eq_two.mp h
    have ha := B.deg_ge_four a
    have hb := B.deg_ge_four b
    rw [hN,Finset.sum_pair ab] at hsum
    unfold PlaneTri.negExc at hsum
    by_cases ha4 : B.deg a = 4
    · exact ⟨a,b,ab,ha4,by omega,hN⟩
    exact ⟨b,a,ab.symm,by omega,by omega,hN.trans (Finset.pair_comm _ _)⟩
  · right
    obtain ⟨a,b,c,ab,ac,bc,hN⟩ := Finset.card_eq_three.mp h
    have ha := B.mem_negVerts_iff.mp (show a ∈ B.negVerts by simp [hN])
    have hb := B.mem_negVerts_iff.mp (show b ∈ B.negVerts by simp [hN])
    have hc := B.mem_negVerts_iff.mp (show c ∈ B.negVerts by simp [hN])
    rw [hN,Finset.sum_insert (by simp [ab,ac]),Finset.sum_pair bc] at hsum
    unfold PlaneTri.negExc at hsum
    exact ⟨a,b,c,ab,ac,bc,by omega,by omega,by omega,hN⟩

/-- An independent set carrying all three units dominates the negative vertices. -/
lemma excess_three_dominates (B : PhysPlane D V) (I : Finset V)
    (hind : ∀ u ∈ I, ∀ v ∈ I, ¬ B.toPlaneTri.adj u v)
    (hpos : ∀ v ∈ I, 6 < B.deg v) (hsum : ∑ v ∈ I, B.toPlaneTri.defc v = 3)
    {z : V} (hz : B.deg z < 6) : ∃ v ∈ I, B.toPlaneTri.adj v z := by
  by_contra! h
  have hi : z ∉ I := fun hm => by have := hpos z hm; omega
  have hle := B.lemma_signed I {z} (by simp [hi]) hind (by
    intro v hv u hu
    rw [Finset.mem_singleton.mp hu]; exact h v hv) (by
      intro e he
      exact B.toSimplePlaneTri.oppLeft_ne_oppRight B.deg_ge_four e
        ((Finset.mem_singleton.mp he.1).trans (Finset.mem_singleton.mp he.2).symm))
  rw [hsum, Finset.sum_singleton] at hle
  unfold PlaneTri.defc at hle
  omega

theorem no_P3_deg9 (G : HomotopyDiskPlane D V) (B : PhysPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) (hp : B.toPlaneTri.totalP = 3)
    {o : V} (ho : B.deg o = 9) : False := by
  have eqd : ∀ v, G.deg v = B.deg v := fun v => congrFun (congrArg PlaneTri.deg hG) v
  have hall : ∀ z, B.deg z ≠ 6 → z = o ∨ z ∈ B.negVerts := by
    intro z hz
    by_cases he : z = o
    · exact Or.inl he
    right
    apply B.mem_negVerts_iff.mpr
    have sub : ({z,o} : Finset V) ⊆ B.suppV := by
      intro v hv
      simp only [Finset.mem_insert,Finset.mem_singleton] at hv
      apply mem_suppV_of_ne6 B.toPlaneTri
      rcases hv with h | h <;> rw [h] <;> omega
    have ht := Finset.sum_le_sum_of_subset (f := B.toPlaneTri.posExc) sub
    rw [Finset.sum_pair he] at ht
    change _ ≤ B.toPlaneTri.totalP at ht
    unfold PlaneTri.posExc at ht
    omega
  have hadj : ∀ z, B.deg z < 6 → G.toPlaneTri.adj o z := by
    intro z hz
    obtain ⟨u,hu,hu'⟩ := excess_three_dominates B {o} (by
      intro u hu v hv h
      exact p3_ne (G := B) h ((Finset.mem_singleton.mp hu).trans (Finset.mem_singleton.mp hv).symm))
      (by simp [ho]) (by simp [PlaneTri.defc,ho]) hz
    rw [Finset.mem_singleton.mp hu] at hu'
    rwa [hG]
  rcases excess_three_neg B hp with ⟨a,b,_,ha,hb,hN⟩ | ⟨a,b,c,ab,ac,bc,ha,hb,hc,hN⟩
  · exact no_945_spokes G ((eqd o).trans ho) ((eqd a).trans ha) ((eqd b).trans hb)
      (fun z hz => by simpa [hN] using hall z (by rwa [← eqd])) (hadj a (by omega)) (hadj b (by omega))
  · exact no_9555_spokes G ((eqd o).trans ho) ((eqd a).trans ha) ((eqd b).trans hb)
      ((eqd c).trans hc) ab ac bc (fun z hz => by simpa [hN] using hall z (by rwa [← eqd]))
      (hadj a (by omega)) (hadj b (by omega)) (hadj c (by omega))

end Conjectures.ArxivProblems.TriangularMinusOneAux
