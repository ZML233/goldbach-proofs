import Conjectures.ArxivProblems.TriangularMinusOne.ExcessThreeTree

/-! ### ExcessThreeTurns -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}


namespace Slit
variable {C : Finset D} {a b c : D} {v : V} {i j : ℕ}

lemma idx_ne (G : PlaneTri D V) (a : D) (hi : i < j) (hj : j < G.deg (G.T.vert a)) :
    G.T.rotVInv^[i] a ≠ G.T.rotVInv^[j] a := by
  intro he
  apply rotVInv_inj_lt G (G.T.rotVInv^[i] a) (k := j-i) (by omega)
    (by rw [vert_rotVInv_iter]; omega)
  rw [← Function.iterate_add_apply,Nat.sub_add_cancel hi.le,← he]

lemma idx_eq (G : PlaneTri D V) (a : D) (hi : i < G.deg (G.T.vert a))
    (hj : j < G.deg (G.T.vert a)) (he : G.T.rotVInv^[i] a = G.T.rotVInv^[j] a) : i = j := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h
  · exact idx_ne G a h hj he
  · exact idx_ne G a h hi he.symm

lemma at_leaf (G : PlaneTri D V) (ha : G.T.head a = v) (hv : G.deg v = i)
    (alone : ∀ d ∈ C, G.T.vert d = v → d = G.T.twin a) :
    Turn G.T C a (G.T.twin a) i := by
  have he : G.T.vert (G.T.twin a) = v := ha
  have hm : G.deg (G.T.vert (G.T.twin a)) = i := by rw [he,hv]
  refine ⟨hv ▸ G.deg_pos v,by rw [← hm, rotVInv_pow_deg],?_⟩
  intro k hk hk' hmem
  exact rotVInv_inj_lt G _ hk (by omega) (alone _ hmem (by rw [vert_rotVInv_iter,he]))

lemma at_two (G : PlaneTri D V) (ha : G.T.head a = v)
    (hi : 0 < i) (hi' : i < G.deg v) (h : G.T.rotVInv^[i] (G.T.twin a) = b)
    (both : ∀ d ∈ C, G.T.vert d = v → d = G.T.twin a ∨ d = b) :
    Turn G.T C a b i ∧ Turn G.T C (G.T.twin b) (G.T.twin a) (G.deg v - i) := by
  have he : G.T.vert (G.T.twin a) = v := ha
  have avoid : ∀ k, 0 < k → k < G.deg v → k ≠ i → G.T.rotVInv^[k] (G.T.twin a) ∉ C := by
    intro k hk hk' hn hmem
    rcases both _ hmem (by rw [vert_rotVInv_iter,he]) with hu | hu
    · exact rotVInv_inj_lt G _ hk (by rwa [he]) hu
    exact hn (idx_eq G _ (by rwa [he]) (by rwa [he]) (hu.trans h.symm))
  refine ⟨⟨hi,h,fun k hk hk' => avoid k hk (by omega) (by omega)⟩,by omega,?_,?_⟩
  · rw [G.T.twin_invol,← h,← Function.iterate_add_apply,Nat.sub_add_cancel hi'.le,← he,
      rotVInv_pow_deg]
  intro k hk hk'
  rw [G.T.twin_invol,← h,← Function.iterate_add_apply]
  exact avoid _ (by omega) (by omega) (by omega)

lemma at_three (G : PlaneTri D V) (ha : G.T.vert a = v)
    (hi : 0 < i) (hij : i < j) (hj : j < G.deg v)
    (hb : G.T.rotVInv^[i] a = b) (hc : G.T.rotVInv^[j] a = c)
    (allD : ∀ d ∈ C, G.T.vert d = v → d = a ∨ d = b ∨ d = c) :
    Turn G.T C (G.T.twin a) b i ∧ Turn G.T C (G.T.twin b) c (j-i) ∧
    Turn G.T C (G.T.twin c) a (G.deg v-j) := by
  have avoid : ∀ k, 0 < k → k < G.deg v → k ≠ i → k ≠ j → G.T.rotVInv^[k] a ∉ C := by
    intro k hk hk' h1 h2 hmem
    rcases allD _ hmem (by rw [vert_rotVInv_iter,ha]) with h | h | h
    · exact rotVInv_inj_lt G _ hk (by rwa [ha]) h
    · exact h1 (idx_eq G _ (by rwa [ha]) (by rw [ha]; omega) (h.trans hb.symm))
    exact h2 (idx_eq G _ (by rwa [ha]) (by rwa [ha]) (h.trans hc.symm))
  refine ⟨⟨hi,by rwa [G.T.twin_invol],?_⟩,⟨by omega,?_,?_⟩,by omega,?_,?_⟩
  · intro k hk hk'
    rw [G.T.twin_invol]
    exact avoid k hk (by omega) (by omega) (by omega)
  · rw [G.T.twin_invol,← hb,← Function.iterate_add_apply,Nat.sub_add_cancel hij.le,hc]
  · intro k hk hk'
    rw [G.T.twin_invol,← hb,← Function.iterate_add_apply]
    exact avoid _ (by omega) (by omega) (by omega) (by omega)
  · rw [G.T.twin_invol,← hc,← Function.iterate_add_apply,Nat.sub_add_cancel hj.le,← ha,rotVInv_pow_deg]
  · intro k hk hk'
    rw [G.T.twin_invol,← hc,← Function.iterate_add_apply]
    exact avoid _ (by omega) (by omega) (by omega) (by omega)

end Slit

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeBranches -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

namespace Slit

set_option maxHeartbeats 800000 in
lemma spokeOne (G : HomotopyDiskPlane D V) {x m y b a : V} {p q r s : D}
    (hnod : [x,m,y,b,a].Nodup)
    (honly : ∀ z, G.deg z ≠ 6 → z ∈ ({x,m,y,b,a} : Finset V))
    (dx : G.deg x = 8) (dy : G.deg y = 7) (db : G.deg b = 5)
    (hp : G.T.vert p = x) (hp' : G.T.head p = m)
    (hq : G.T.vert q = m) (hq' : G.T.head q = y)
    (hr : G.T.vert r = y) (hr' : G.T.head r = b)
    (hs : G.T.vert s = x) (hs' : G.T.head s = a)
    {i j k : ℕ}
    (hi : 0 < i) (hi' : i < G.deg m) (hiq : G.T.rotVInv^[i] (G.T.twin p) = q)
    (hj : 0 < j) (hj' : j < G.deg y) (hjr : G.T.rotVInv^[j] (G.T.twin q) = r)
    (hk : 0 < k) (hk' : k < G.deg x) (hks : G.T.rotVInv^[k] p = s)
    :
    sweep [i,j,5,7-j,G.deg m-i,k,G.deg a,8-k] 0 = ((0,0),-2) := by
  simp at hnod
  let C : Finset D := {s,G.T.twin s,r,G.T.twin r,q,G.T.twin q,p,G.T.twin p}
  let S : Finset V := {a,b,y,m,x}
  have H : Tree G.T C S := by
    have h0 := Tree.root G.T x
    have h1 := h0.leaf hp hp' (by simp) (by simp; grind)
    have h2 := h1.leaf hq hq' (by simp) (by simp; grind)
    have h3 := h2.leaf hr hr' (by simp) (by simp; grind)
    have h4 := h3.leaf hs hs' (by simp) (by simp; grind)
    exact h4
  have cov : ∀ z, G.deg z ≠ 6 → z ∈ S := by
    intro z hz
    have := honly z hz
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at this ⊢
    grind
  have tvp : G.T.vert (G.T.twin p) = m := hp'
  have thp : G.T.head (G.T.twin p) = x := by unfold DartTri.head; rw [G.T.twin_invol,hp]
  have tvq : G.T.vert (G.T.twin q) = y := hq'
  have thq : G.T.head (G.T.twin q) = m := by unfold DartTri.head; rw [G.T.twin_invol,hq]
  have tvr : G.T.vert (G.T.twin r) = b := hr'
  have thr : G.T.head (G.T.twin r) = y := by unfold DartTri.head; rw [G.T.twin_invol,hr]
  have tvs : G.T.vert (G.T.twin s) = a := hs'
  have ths : G.T.head (G.T.twin s) = x := by unfold DartTri.head; rw [G.T.twin_invol,hs]
  have outx : ∀ d ∈ C, G.T.vert d = x → d = p ∨ d = s := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outm : ∀ d ∈ C, G.T.vert d = m → d = (G.T.twin p) ∨ d = q := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outy : ∀ d ∈ C, G.T.vert d = y → d = (G.T.twin q) ∨ d = r := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outb : ∀ d ∈ C, G.T.vert d = b → d = (G.T.twin r) := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outa : ∀ d ∈ C, G.T.vert d = a → d = (G.T.twin s) := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  obtain ⟨hm1,hm2⟩ := at_two G.toPlaneTri hp' hi hi' hiq outm
  obtain ⟨hy1,hy2⟩ := at_two G.toPlaneTri hq' hj hj' hjr outy
  rw [dy] at hy2
  have hb1 := at_leaf G.toPlaneTri hr' db outb
  have ha1 := at_leaf G.toPlaneTri hs' rfl outa
  obtain ⟨hx1,hx2⟩ := at_two G.toPlaneTri (a := G.T.twin p) thp hk hk'
    (by rwa [G.T.twin_invol] : G.T.rotVInv^[k] (G.T.twin (G.T.twin p)) = s)
    (by rw [G.T.twin_invol]; exact outx)
  rw [G.T.twin_invol,dx] at hx2
  let L := [p,q,r,(G.T.twin r),(G.T.twin q),(G.T.twin p),s,(G.T.twin s)]
  have hn : L.Nodup := by
    apply List.Nodup.of_map (fun z => (G.T.vert z,G.T.head z))
    simp only [L,List.map_cons,List.map_nil,hp,hp',tvp,thp,hq,hq',tvq,thq,hr,hr',tvr,thr,hs,hs',tvs,ths,
      List.nodup_cons,List.mem_cons,List.not_mem_nil,Prod.mk.injEq,List.nodup_nil]
    clear * - hnod
    grind only
  have hc : L.toFinset = C := by
    ext d
    simp only [L,C,List.mem_toFinset,List.mem_cons,List.not_mem_nil,Finset.mem_insert,Finset.mem_singleton]
    grind only
  exact contour G H cov (a := p)
    (.cons hm1 (.cons hy1 (.cons hb1 (.cons hy2 (.cons hm2 (.cons hx1 (.cons ha1 (.cons hx2 (.nil _))))))))) hn hc

set_option maxHeartbeats 800000 in
lemma spokeTwo (G : HomotopyDiskPlane D V) {x m y b a c : V} {p q r s t : D}
    (hnod : [x,m,y,b,a,c].Nodup)
    (honly : ∀ z, G.deg z ≠ 6 → z ∈ ({x,m,y,b,a,c} : Finset V))
    (dx : G.deg x = 8) (dy : G.deg y = 7) (db : G.deg b = 5)
    (da : G.deg a = 5) (dc : G.deg c = 5)
    (hp : G.T.vert p = x) (hp' : G.T.head p = m)
    (hq : G.T.vert q = m) (hq' : G.T.head q = y)
    (hr : G.T.vert r = y) (hr' : G.T.head r = b)
    (hs : G.T.vert s = x) (hs' : G.T.head s = a)
    (ht : G.T.vert t = x) (ht' : G.T.head t = c)
    {i j k l : ℕ}
    (hi : 0 < i) (hi' : i < G.deg m) (hiq : G.T.rotVInv^[i] (G.T.twin p) = q)
    (hj : 0 < j) (hj' : j < G.deg y) (hjr : G.T.rotVInv^[j] (G.T.twin q) = r)
    (hk : 0 < k) (hk' : k < l) (hks : G.T.rotVInv^[k] p = s)
    (hl : l < G.deg x) (hlt : G.T.rotVInv^[l] p = t) :
    sweep [i,j,5,7-j,G.deg m-i,k,5,l-k,5,8-l] 0 = ((0,0),-2) := by
  simp at hnod
  let C : Finset D := {t,G.T.twin t,s,G.T.twin s,r,G.T.twin r,q,G.T.twin q,p,G.T.twin p}
  let S : Finset V := {c,a,b,y,m,x}
  have H : Tree G.T C S := by
    have h0 := Tree.root G.T x
    have h1 := h0.leaf hp hp' (by simp) (by simp; grind)
    have h2 := h1.leaf hq hq' (by simp) (by simp; grind)
    have h3 := h2.leaf hr hr' (by simp) (by simp; grind)
    have h4 := h3.leaf hs hs' (by simp) (by simp; grind)
    have h5 := h4.leaf ht ht' (by simp) (by simp; grind)
    exact h5
  have cov : ∀ z, G.deg z ≠ 6 → z ∈ S := by
    intro z hz
    have := honly z hz
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at this ⊢
    grind
  have tvp : G.T.vert (G.T.twin p) = m := hp'
  have thp : G.T.head (G.T.twin p) = x := by unfold DartTri.head; rw [G.T.twin_invol,hp]
  have tvq : G.T.vert (G.T.twin q) = y := hq'
  have thq : G.T.head (G.T.twin q) = m := by unfold DartTri.head; rw [G.T.twin_invol,hq]
  have tvr : G.T.vert (G.T.twin r) = b := hr'
  have thr : G.T.head (G.T.twin r) = y := by unfold DartTri.head; rw [G.T.twin_invol,hr]
  have tvs : G.T.vert (G.T.twin s) = a := hs'
  have ths : G.T.head (G.T.twin s) = x := by unfold DartTri.head; rw [G.T.twin_invol,hs]
  have tvt : G.T.vert (G.T.twin t) = c := ht'
  have tht : G.T.head (G.T.twin t) = x := by unfold DartTri.head; rw [G.T.twin_invol,ht]
  have outx : ∀ d ∈ C, G.T.vert d = x → d = p ∨ d = s ∨ d = t := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outm : ∀ d ∈ C, G.T.vert d = m → d = (G.T.twin p) ∨ d = q := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outy : ∀ d ∈ C, G.T.vert d = y → d = (G.T.twin q) ∨ d = r := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outb : ∀ d ∈ C, G.T.vert d = b → d = (G.T.twin r) := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outa : ∀ d ∈ C, G.T.vert d = a → d = (G.T.twin s) := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outc : ∀ d ∈ C, G.T.vert d = c → d = (G.T.twin t) := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  obtain ⟨hm1,hm2⟩ := at_two G.toPlaneTri hp' hi hi' hiq outm
  obtain ⟨hy1,hy2⟩ := at_two G.toPlaneTri hq' hj hj' hjr outy
  rw [dy] at hy2
  have hb1 := at_leaf G.toPlaneTri hr' db outb
  have ha1 := at_leaf G.toPlaneTri hs' da outa
  have hc1 := at_leaf G.toPlaneTri ht' dc outc
  obtain ⟨hx1,hx2,hx3⟩ := at_three G.toPlaneTri hp hk hk' hl hks hlt outx
  rw [dx] at hx3
  let L := [p,q,r,(G.T.twin r),(G.T.twin q),(G.T.twin p),s,(G.T.twin s),t,(G.T.twin t)]
  have hn : L.Nodup := by
    apply List.Nodup.of_map (fun z => (G.T.vert z,G.T.head z))
    simp only [L,List.map_cons,List.map_nil,hp,hp',tvp,thp,hq,hq',tvq,thq,hr,hr',tvr,thr,hs,hs',tvs,ths,ht,ht',tvt,tht,
      List.nodup_cons,List.mem_cons,List.not_mem_nil,Prod.mk.injEq,List.nodup_nil]
    clear * - hnod
    grind only
  have hc : L.toFinset = C := by
    ext d
    simp only [L,C,List.mem_toFinset,List.mem_cons,List.not_mem_nil,Finset.mem_insert,Finset.mem_singleton]
    grind only
  exact contour G H cov (a := p)
    (.cons hm1 (.cons hy1 (.cons hb1 (.cons hy2 (.cons hm2 (.cons hx1 (.cons ha1 (.cons hx2 (.cons hc1 (.cons hx3 (.nil _))))))))))) hn hc

end Slit

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeSweep -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

namespace Slit

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma sweep_one {i j m k : ℕ} (hi : 0 < i) (hi' : i < m)
    (hj : j = 1 ∨ j = 6) (hm : m = 5 ∨ m = 6) (hk : 0 < k) (hk' : k < 8) :
    sweep [i,j,5,7-j,m-i,k,10-m,8-k] 0 ≠ ((0,0),-2) := by
  have aux : ∀ (u : Fin 2) (v : Fin 2) (w : Fin 5) (t : Fin 7),
      let n := u.val + 5
      let r := v.val * 5 + 1
      let s := w.val + 1
      let z := t.val + 1
      s < n → sweep [s,r,5,7-r,n-s,z,10-n,8-z] 0 ≠ ((0,0),-2) := by decide +kernel
  obtain ⟨v,hv⟩ : ∃ v : Fin 2, v.val * 5 + 1 = j := by
    rcases hj with rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
  have h := aux ⟨m-5,by omega⟩ v ⟨i-1,by omega⟩ ⟨k-1,by omega⟩
  dsimp only at h
  rw [hv, Nat.sub_add_cancel (by omega : 5 ≤ m),Nat.sub_add_cancel hi,Nat.sub_add_cancel hk] at h
  exact h hi'

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4000 in
lemma sweep_two {i j k l : ℕ} (hi : 0 < i) (hi' : i < 6)
    (hj : j = 1 ∨ j = 6) (hk : 0 < k) (hkl : k < l) (hl : l < 8)
    (h : sweep [i,j,5,7-j,6-i,k,5,l-k,5,8-l] 0 = ((0,0),-2)) :
    (k = 1 ∧ l = 4) ∨ (k = 4 ∧ l = 7) := by
  have aux : ∀ (v : Fin 2) (w : Fin 5) (t u : Fin 7),
      let r := v.val * 5 + 1
      let s := w.val + 1
      let z := t.val + 1
      let a := u.val + 1
      z < a → sweep [s,r,5,7-r,6-s,z,5,a-z,5,8-a] 0 = ((0,0),-2) →
        (z = 1 ∧ a = 4) ∨ (z = 4 ∧ a = 7) := by decide +kernel
  obtain ⟨v,hv⟩ : ∃ v : Fin 2, v.val * 5 + 1 = j := by
    rcases hj with rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
  have H := aux v ⟨i-1,by omega⟩ ⟨k-1,by omega⟩ ⟨l-1,by omega⟩
  dsimp only at H
  rw [hv,Nat.sub_add_cancel hi,Nat.sub_add_cancel hk,Nat.sub_add_cancel (by omega : 1 ≤ l)] at H
  exact H hkl h

end Slit

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeShape -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}


lemma neg_after_five (B : PhysPlane D V) (hp : B.toPlaneTri.totalP = 3)
    {b : V} (db : B.deg b = 5) :
    (∃ a, B.deg a = 4 ∧ ∀ z, B.deg z < 6 → z = b ∨ z = a) ∨
    (∃ a c, a ≠ b ∧ c ≠ b ∧ a ≠ c ∧ B.deg a = 5 ∧ B.deg c = 5 ∧
      ∀ z, B.deg z < 6 → z = b ∨ z = a ∨ z = c) := by
  have hb := B.mem_negVerts_iff.mpr (show B.deg b < 6 by omega)
  rcases excess_three_neg B hp with ⟨a,c,_,da,dc,h⟩|⟨u,v,w,uv,uw,vw,du,dv,dw,h⟩
  · have hba : b ≠ a := by rintro rfl; omega
    simp [h,hba] at hb
    left; refine ⟨a,da,fun z hz => ?_⟩
    have := B.mem_negVerts_iff.mpr hz
    simpa [h,hb,or_comm] using this
  · have all : ∀ z, B.deg z < 6 → z = u ∨ z = v ∨ z = w := by
      intro z hz
      simpa [h] using B.mem_negVerts_iff.mpr hz
    right
    simp only [h,Finset.mem_insert,Finset.mem_singleton] at hb
    rcases hb with rfl|rfl|rfl
    · exact ⟨v,w,uv.symm,uw.symm,vw,dv,dw,all⟩
    · exact ⟨u,w,uv,vw.symm,uw,du,dw,fun z hz => by have := all z hz; tauto⟩
    · exact ⟨u,v,uw,vw,uv,du,dv,fun z hz => by have := all z hz; tauto⟩

namespace Pair87

variable {B : PhysPlane D V} {x y : V}

lemma neg_shape (P : Pair87 B x y) {m b : V} (db : B.deg b = 5)
    (mb : m ≠ b) (dm : B.deg m = 5 ∨ B.deg m = 6) :
    (∃ a, [x,m,y,b,a].Nodup ∧ B.deg a = 10 - B.deg m ∧
      ∀ z, B.deg z ≠ 6 → z ∈ ({x,m,y,b,a} : Finset V)) ∨
    (B.deg m = 6 ∧ ∃ a c, [x,m,y,b,a,c].Nodup ∧ B.deg a = 5 ∧ B.deg c = 5 ∧
      ∀ z, B.deg z ≠ 6 → z ∈ ({x,m,y,b,a,c} : Finset V)) := by
  have hx := P.dx
  have hy := P.dy
  have pos : ∀ z, 6 < B.deg z → z = x ∨ z = y := by
    intro z hz; simpa [P.pos] using B.mem_posVerts_iff.mpr hz
  rcases neg_after_five B P.hp db with ⟨a,da,all⟩|⟨a,c,ab,cb,ac,da,dc,all⟩
  · have hm : B.deg m = 6 := by
      by_contra hn
      have := all m (by omega); grind
    left; refine ⟨a,by simp; grind,by omega,?_⟩
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rcases lt_or_gt_of_ne hz with hl|hg
    · have := all z hl; tauto
    · have := pos z hg; tauto
  · rcases dm with hm|hm
    · left
      rcases all m (by omega) with he|he|he
      · exact (mb he).elim
      · subst a; refine ⟨c,by simp; grind,by omega,?_⟩
        intro z hz
        simp only [Finset.mem_insert,Finset.mem_singleton]
        rcases lt_or_gt_of_ne hz with hl|hg
        · have := all z hl; tauto
        · have := pos z hg; tauto
      · subst c; refine ⟨a,by simp; grind,by omega,?_⟩
        intro z hz
        simp only [Finset.mem_insert,Finset.mem_singleton]
        rcases lt_or_gt_of_ne hz with hl|hg
        · have := all z hl; tauto
        · have := pos z hg; tauto
    · right; refine ⟨hm,a,c,by simp; grind (splits := 25),da,dc,?_⟩
      intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton]
      rcases lt_or_gt_of_ne hz with hl|hg
      · have := all z hl; tauto
      · have := pos z hg; tauto

end Pair87

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeLocations -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}


lemma sector_index (T : PlaneTri D V) {p q : D} {x : V} (hp : T.T.vert p = x)
    (hq : T.T.vert q = x) (hn : T.T.head p ≠ T.T.head q) :
    ∃ i, 0 < i ∧ i < T.deg x ∧ T.T.rotVInv^[i] p = q := by
  obtain ⟨i,hi,h⟩ := rotVInv_trans T p q (hp.trans hq.symm)
  rw [hp] at hi
  refine ⟨i,Nat.pos_of_ne_zero ?_,hi,h⟩
  rintro rfl
  exact hn (congrArg T.T.head (show p = q from h))

namespace Pair87

variable {B : PhysPlane D V} {x y : V}

set_option maxHeartbeats 1000000 in
lemma locations (P : Pair87 B x y) (G : HomotopyDiskPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) {p r : D} {u : Fin 7}
    (hp : B.T.vert p = x) (hp' : B.T.head p = nbr7 B.T r u)
    (hr : B.T.vert r = y) (db : B.deg (B.T.head r) = 5)
    (nb : ¬ B.toPlaneTri.adj x (B.T.head r)) (hu : u = 1 ∨ u = 6) :
    ∀ z, B.deg z < 6 → B.toPlaneTri.adj x z →
      ∃ k : ℕ, (k = 1 ∨ k = 4 ∨ k = 7) ∧ B.T.head (B.T.rotVInv^[k] p) = z := by
  let b := B.T.head r
  let m := nbr7 B.T r u
  let q := B.T.twin (B.T.rotVInv^[u.val] r)
  have hq : B.T.vert q = m := rfl
  have hq' : B.T.head q = y := by
    unfold DartTri.head q; rw [B.T.twin_invol,vert_rotVInv_iter,hr]
  have hxm : B.toPlaneTri.adj x m := ⟨p,hp,hp'⟩
  have hym : B.toPlaneTri.adj y m := B.toPlaneTri.adj_symm ⟨q,hq,hq'⟩
  have mb : m ≠ b := fun h => nb (show B.toPlaneTri.adj x b by rw [← h]; exact hxm)
  have dm : B.deg m = 5 ∨ B.deg m = 6 := by
    have h4 := B.deg_ge_four m
    have h5 : B.deg m ≠ 4 := fun h => P.no_common_four m h ⟨hxm,hym⟩
    have h6 : ¬ 6 < B.deg m := by
      intro h
      have := B.mem_posVerts_iff.mpr h
      simp [P.pos,(p3_ne (G := B) hxm).symm,(p3_ne (G := B) hym).symm] at this
    omega
  obtain ⟨i,hi,hi',hiq⟩ := sector_index B.toPlaneTri (p := B.T.twin p) hp' hq
    (by unfold DartTri.head; rw [B.T.twin_invol,hp]; exact P.ne ∘ (·.trans hq'))
  let j := 7-u.val
  have hj : j = 1 ∨ j = 6 := by rcases hu with rfl|rfl <;> decide +revert
  have hjr : B.T.rotVInv^[j] (B.T.twin q) = r := by
    unfold q; rw [B.T.twin_invol,← Function.iterate_add_apply,
      show j+u.val = B.deg (B.T.vert r) by rw [hr,P.dy]; unfold j; omega]
    exact rotVInv_pow_deg B.toPlaneTri r
  have ht : G.T = B.T := congrArg PlaneTri.T hG
  have hd : G.deg = B.deg := congrArg PlaneTri.deg hG
  have dx := P.dx
  have dy := P.dy
  obtain ⟨_,_,hex⟩ := P.mass_exclusive (P.mass_ge_two G hG)
  have get : ∀ a, B.deg a < 6 → a ≠ b → a ≠ m →
      ∃ k, 0 < k ∧ k < 8 ∧ B.T.head (B.T.rotVInv^[k] p) = a := by
    intro a da ab am
    have adj : B.toPlaneTri.adj x a := by
      by_contra hn
      exact ab ((hex a da hn).trans (hex b (by unfold b; omega) nb).symm)
    obtain ⟨s,hs,hs'⟩ := adj
    obtain ⟨k,hk,hk',hks⟩ := sector_index B.toPlaneTri hp hs
      (by rw [hp',hs']; exact am.symm)
    exact ⟨k,hk,by omega,by rw [hks,hs']⟩
  rcases P.neg_shape db mb dm with ⟨a,hn,da,all⟩|⟨dm6,a,c,hn,da,dc,all⟩
  · have nd := hn
    simp at nd
    obtain ⟨k,hk,hk',hks⟩ := get a (by omega) (by grind) (by grind)
    have H := @Slit.spokeOne D V G x m y b a p q r (B.T.rotVInv^[k] p)
    rw [ht,hd] at H
    have E := H hn all dx dy db hp hp' hq hq' hr rfl (by rw [vert_rotVInv_iter,hp])
      hks hi hi' hiq (by omega : 0 < j) (by omega) hjr hk (by omega) rfl
    rw [da] at E
    exact (Slit.sweep_one hi hi' hj dm hk hk' E).elim
  · have nd := hn
    simp at nd
    obtain ⟨k,hk,hk',hks⟩ := get a (by omega) (by grind) (by grind)
    obtain ⟨l,hl,hl',hlt⟩ := get c (by omega) (by grind) (by grind)
    have ord : ∀ (v w : V) (u t : ℕ), [x,m,y,b,v,w].Nodup →
        (∀ z, B.deg z ≠ 6 → z ∈ ({x,m,y,b,v,w} : Finset V)) →
        B.deg v = 5 → B.deg w = 5 → 0 < u → u < t → t < 8 →
        B.T.head (B.T.rotVInv^[u] p) = v → B.T.head (B.T.rotVInv^[t] p) = w →
        (u = 1 ∧ t = 4) ∨ (u = 4 ∧ t = 7) := by
      intro v w u t nv av dv dw hu hut ht' hv hw
      have H := @Slit.spokeTwo D V G x m y b v w p q r (B.T.rotVInv^[u] p) (B.T.rotVInv^[t] p)
      rw [ht,hd] at H
      have E := H nv av dx dy db dv dw hp hp' hq hq' hr rfl (by rw [vert_rotVInv_iter,hp])
        hv (by rw [vert_rotVInv_iter,hp]) hw hi hi' hiq (by omega : 0 < j) (by omega)
        hjr hu hut rfl (by omega) rfl
      rw [dm6] at E
      exact Slit.sweep_two hi (hi'.trans_le (le_of_eq dm6)) hj hu hut ht' E
    have H : (k = 1 ∨ k = 4 ∨ k = 7) ∧ (l = 1 ∨ l = 4 ∨ l = 7) := by
      rcases lt_trichotomy k l with h|h|h
      · have := ord a c k l hn all da dc hk h hl' hks hlt; omega
      · rw [h,hlt] at hks; grind
      · have := ord c a l k (by simp; grind only) (by simpa [b,or_comm,or_left_comm,or_assoc] using all)
          dc da hl h hk' hlt hks
        omega
    intro z hz hx
    have mem := all z (by omega)
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with he|he|he|he|he|he
    · rw [he,dx] at hz; omega
    · rw [he,dm6] at hz; omega
    · rw [he,dy] at hz; omega
    · exact (nb (he ▸ hx)).elim
    · exact ⟨k,H.1,hks.trans he.symm⟩
    · exact ⟨l,H.2,hlt.trans he.symm⟩

end Pair87

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeRing -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}


namespace Pair87

variable {B : PhysPlane D V} {x y : V}

def r8 (i : Fin 8) : ℤ :=
  match i.val with | 0 => 0 | 1 | 4 | 7 => 2 | _ => 4

lemma r8_ineq : ∀ i : Fin 8, 0 ≤ r8 i ∧ r8 i ≤ 4 ∧ (r8 i < 2 → i = 0) ∧
    8 + r8 i - r8 (i-1) - r8 (i+1) ≤ 6 := by decide

lemma bound8 (P : Pair87 B x y) (hm : linkMass B x = 2)
    (W : V → ℤ) (wx : W x = 8) (wy : W y = 8)
    (lo : ∀ z, 0 ≤ W z) (up : ∀ z, z ≠ x → z ≠ y → W z ≤ 4)
    (low : ∀ z w, W z < 2 → W w < 2 → z = w ∨ B.toPlaneTri.adj z w)
    (valley : ∀ z w, B.toPlaneTri.adj x z → B.toPlaneTri.adj x w →
      W z < 2 → W w < 2 → z = w)
    (rad : ∀ d, B.T.vert d = x →
      8 + W (B.T.head d) - W (B.toPlaneTri.oppLeft d) - W (B.toPlaneTri.oppRight d) ≤ 6)
    (star : ∃ e, B.T.vert e = y ∧ P3StarValid 8 (fun i => W (nbr7 B.T e i)))
    (neg : ∀ z, B.deg z < 6 → W z = if B.toPlaneTri.adj x z then 2 else 0) : False := by
  apply p3_star_contra B W (fun z => z = y)
  · rintro z rfl
    obtain ⟨e,h,h'⟩ := star
    exact ⟨e,h,P.dy,by rw [wy]; exact h'⟩
  · intro d h1 h2
    have := lo (B.toPlaneTri.oppLeft d)
    have hn := B.no_loop d
    by_cases h : B.T.vert d = x
    · have := up _ (fun h' => hn (h.trans h'.symm)) h2
      rw [h,wx]; omega
    have := up _ h h1
    by_cases k : B.T.head d = x
    · rw [k,wx]; omega
    have := up _ k h2; omega
  · intro d h1 h2
    by_cases h : B.T.vert d = x
    · rw [h,wx]; exact rad d h
    by_cases k : B.T.head d = x
    · have hh := rad (B.T.twin d) k
      have ht : B.T.head (B.T.twin d) = B.T.vert d := by unfold DartTri.head; rw [B.T.twin_invol]
      rw [ht,oppLeft_twin,oppRight_twin] at hh
      rw [k,wx]; omega
    have := up _ h h1
    have := up _ k h2
    have := lo (B.toPlaneTri.oppLeft d)
    have := lo (B.toPlaneTri.oppRight d)
    by_contra! hbad
    rcases low (B.toPlaneTri.oppLeft d) (B.toPlaneTri.oppRight d) (by omega) (by omega) with e|e
    · exact B.toSimplePlaneTri.oppLeft_ne_oppRight B.deg_ge_four d e
    · exact B.toSimplePlaneTri.not_adj_oppLeft_oppRight B.deg_ge_four d e
  · intro u hu hy
    have := lo (B.wNext u)
    have := lo (B.wPrev u)
    by_cases h : u = x
    · subst u
      obtain ⟨e,hev,hep,hen,_⟩ := B.wall_three_sectors x hu
      have hn : B.wNext x ≠ B.wPrev x := fun h =>
        B.rotV_inj_lt e 3 (by decide) (by have := B.deg_ge_four (B.T.vert e); omega)
          (B.no_parallel _ _ (by simp only [Function.iterate_succ_apply',Function.iterate_zero,id_eq,B.T.vert_rotV])
            (hen.trans (h.trans hep.symm)))
      by_contra! hbad
      exact hn (valley _ _ ⟨B.T.rotV^[3] e,by
        simp only [Function.iterate_succ_apply',Function.iterate_zero,id_eq,B.T.vert_rotV,hev],hen⟩
          ⟨e,hev,hep⟩ (by omega) (by omega))
    have := up _ h hy; omega
  · rw [P.sigma W 2 neg,wx,wy,hm]; norm_num

end Pair87

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeApart -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

namespace Pair87
variable {B : PhysPlane D V} {x y : V}

set_option maxHeartbeats 2400000 in
lemma paired (P : Pair87 B x y) (G : HomotopyDiskPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) (hm : linkMass B x = 2)
    {e : D} (he : B.T.vert e = y) (db : B.deg (B.T.head e) = 5)
    (nb : ¬ B.toPlaneTri.adj x (B.T.head e)) (u v : Fin 7)
    (hu : u = 1 ∨ u = 6) (h : ∀ i, B.toPlaneTri.adj x (nbr7 B.T e i) ↔ i = u ∨ i = v)
    (w : Fin 7 → ℤ) (hw : Profile w) (hw0 : w 0 = 0) (hwu : w u = 0) (hwv : w v = 2)
    (low : ∀ i, w i < 2 → i = 0 ∨ i = u) : False := by
  let b := nbr7 B.T e
  have xu := (h u).mpr (.inl rfl)
  have xv := (h v).mpr (.inr rfl)
  obtain ⟨f,hf,rot,inj,_,opp,link⟩ := link8_of_deg8 B P.dx
  let a : Fin 8 → V := fun i => B.T.head (f i)
  obtain ⟨k,hk⟩ := (link _).mp xu
  change a k = b u at hk
  have ax : ∀ i, B.toPlaneTri.adj x (a i) := fun i => ⟨_,hf i,rfl⟩
  have byy : ∀ i, B.toPlaneTri.adj y (b i) := nbr7_adj_center' B.toSimplePlaneTri he
  have uv : u ≠ v := by intro E; rw [E,hwv] at hwu; contradiction
  have adj := p3_common_link (G := B) P.ne P.apart xu (byy u) xv (byy v)
    (fun eq => uv (nbr7_inj B.toSimplePlaneTri P.dy he eq)) P.no_common_four
  have other : b v = a (k-1) ∨ b v = a (k+1) := by
    have H := B.toSimplePlaneTri.common_nbr_of_adj_eq_opp (hf k) hk xv adj
    rw [(opp k).1,(opp k).2] at H; exact H
  let W : V → ℤ := fun z => if z = x then 8 else if z = y then 8 else
    if h : ∃ i, b i = z then w h.choose else
    if h : ∃ i, a i = z then r8 (h.choose-k) else 2
  have wx : W x = 8 := by simp [W]
  have wy : W y = 8 := by simp [W,P.ne.symm]
  have wb : ∀ i, W (b i) = w i := by
    intro i
    have n : b i ≠ x := fun E => P.apart (B.toPlaneTri.adj_symm (E ▸ byy i))
    have ex : ∃ j, b j = b i := ⟨i,rfl⟩
    unfold W; rw [ite_eq_right n,ite_eq_right (p3_ne (G := B) (byy i)).symm,
      dite_eq_left ex,nbr7_inj B.toSimplePlaneTri P.dy he ex.choose_spec]
  have wa : ∀ i, W (a i) = r8 (i-k) := by
    intro i
    by_cases ex : ∃ j, b j = a i
    · obtain ⟨j,hj⟩ := ex
      have hit := (h j).mp (by rw [show nbr7 B.T e j = a i from hj]; exact ax i)
      rw [← hj,wb]
      rcases hit with rfl|rfl
      · rw [hwu,show i = k from inj (hj.symm.trans hk.symm),sub_self]; rfl
      · rw [hwv]
        rcases other with h1|h1
        · rw [show i = k-1 from inj (hj.symm.trans h1)]
          exact (by decide : ∀ j : Fin 8, 2 = r8 (j-1-j)) k
        · rw [show i = k+1 from inj (hj.symm.trans h1)]
          exact (by decide : ∀ j : Fin 8, 2 = r8 (j+1-j)) k
    have n : a i ≠ y := fun E => P.apart (E ▸ ax i)
    have ex' : ∃ j, a j = a i := ⟨i,rfl⟩
    unfold W; rw [ite_eq_right (p3_ne (G := B) (ax i)).symm,ite_eq_right n,dite_eq_right ex,
      dite_eq_left ex',show ex'.choose = i from inj ex'.choose_spec]
  have small : ∀ z, W z < 2 → z = b 0 ∨ z = b u := by
    intro z hz
    by_cases ex : ∃ i, b i = z
    · obtain ⟨i,rfl⟩ := ex
      rw [wb] at hz; rcases low i hz with rfl|rfl <;> simp
    by_cases ex' : ∃ i, a i = z
    · obtain ⟨i,rfl⟩ := ex'
      rw [wa] at hz
      rw [sub_eq_zero.mp ((r8_ineq _).2.2.1 hz),hk]; exact .inr rfl
    unfold W at hz; rw [dite_eq_right ex,dite_eq_right ex'] at hz; split_ifs at hz <;> omega
  have bounds : ∀ z, 0 ≤ W z ∧ (z ≠ x → z ≠ y → W z ≤ 4) := by
    intro z
    unfold W; split_ifs with h1 h2 h3 h4
    · exact ⟨by decide,fun n => (n h1).elim⟩
    · exact ⟨by decide,fun _ n => (n h2).elim⟩
    · exact ⟨(hw.2.1 _).1,fun _ _ => (hw.2.1 _).2⟩
    · exact ⟨(r8_ineq _).1,fun _ _ => (r8_ineq _).2.1⟩
    · norm_num
  refine P.bound8 hm W wx wy (fun z => (bounds z).1) (fun z => (bounds z).2) ?_ ?_ ?_ ?_ ?_
  · have ad : B.toPlaneTri.adj (b 0) (b u) :=
      (nbr7_adj_iff B.toSimplePlaneTri P.dy he 0 u).mpr (by simpa using hu)
    intro z t l r
    rcases small z l with rfl|rfl <;> rcases small t r with rfl|rfl
    · exact .inl rfl
    · exact .inr ad
    · exact .inr (B.toPlaneTri.adj_symm ad)
    · exact .inl rfl
  · intro z t xz xt l r
    have nz : z ≠ b 0 := fun E => nb (show B.toPlaneTri.adj x (b 0) from E ▸ xz)
    have nt : t ≠ b 0 := fun E => nb (show B.toPlaneTri.adj x (b 0) from E ▸ xt)
    exact ((small z l).resolve_left nz).trans ((small t r).resolve_left nt).symm
  · intro d hd
    obtain ⟨i,hi⟩ := (link _).mp ⟨d,hd,rfl⟩
    rw [show d = f i from B.no_parallel _ _ (hd.trans (hf i).symm) hi.symm,(opp i).1,(opp i).2]
    change 8 + W (a i) - W (a (i-1)) - W (a (i+1)) ≤ 6
    rw [wa,wa,wa,show i-1-k = i-k-1 by abel,show i+1-k = i-k+1 by abel]
    exact (r8_ineq _).2.2.2
  · exact ⟨e,he,by rw [funext wb]; exact hw.1⟩
  · intro z dz
    by_cases xz : B.toPlaneTri.adj x z
    · rw [ite_eq_left xz]
      obtain ⟨t,ht,et⟩ := P.locations G hG (hf k) hk he db nb hu z dz xz
      rw [← et]
      rcases ht with rfl|rfl|rfl <;>
        simp only [Function.iterate_succ_apply',Function.iterate_zero,id_eq,rot]
      · exact (wa (k+1)).trans ((by decide : ∀ j : Fin 8, r8 (j+1-j) = 2) k)
      · exact (wa (k+1+1+1+1)).trans ((by decide : ∀ j : Fin 8, r8 (j+1+1+1+1-j) = 2) k)
      · exact (wa (k+1+1+1+1+1+1+1)).trans ((by decide : ∀ j : Fin 8, r8 (j+1+1+1+1+1+1+1-j) = 2) k)
    obtain ⟨d,_,un⟩ := P.mass_exclusive (by omega)
    have E : z = b 0 := (un z dz xz).trans (un _ (show B.deg (B.T.head e) < 6 by omega) nb).symm
    rw [ite_eq_right xz,E,wb,hw0]

theorem impossible (P : Pair87 B x y) (G : HomotopyDiskPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) : False := by
  obtain ⟨hm,e,he,db,nb,h|h⟩ := P.shared_edge G hG
  · exact P.paired G hG hm he db nb 1 2 (.inl rfl) h prof7W' profile_w' rfl rfl rfl (by decide)
  · exact P.paired G hG hm he db nb 6 5 (.inr rfl)
      (fun i => (h i).trans or_comm) mirrorW profile_mirror rfl rfl rfl (by decide)

end Pair87

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeFourTurns -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}


namespace Slit
variable {C : Finset D} {a b c d : D} {v : V} {i j l : ℕ}

lemma at_four (G : PlaneTri D V) (ha : G.T.vert a = v)
    (hi : 0 < i) (hij : i < j) (hjl : j < l) (hl : l < G.deg v)
    (hb : G.T.rotVInv^[i] a = b) (hc : G.T.rotVInv^[j] a = c)
    (hd : G.T.rotVInv^[l] a = d)
    (allD : ∀ e ∈ C, G.T.vert e = v → e = a ∨ e = b ∨ e = c ∨ e = d) :
    Turn G.T C (G.T.twin a) b i ∧ Turn G.T C (G.T.twin b) c (j-i) ∧
    Turn G.T C (G.T.twin c) d (l-j) ∧ Turn G.T C (G.T.twin d) a (G.deg v-l) := by
  have avoid : ∀ k, 0 < k → k < G.deg v → k ≠ i → k ≠ j → k ≠ l → G.T.rotVInv^[k] a ∉ C := by
    intro k hk hk' h1 h2 h3 hmem
    rcases allD _ hmem (by rw [vert_rotVInv_iter,ha]) with h | h | h | h
    · exact rotVInv_inj_lt G _ hk (by rwa [ha]) h
    · exact h1 (idx_eq G _ (by rwa [ha]) (by rw [ha]; omega) (h.trans hb.symm))
    · exact h2 (idx_eq G _ (by rwa [ha]) (by rw [ha]; omega) (h.trans hc.symm))
    exact h3 (idx_eq G _ (by rwa [ha]) (by rwa [ha]) (h.trans hd.symm))
  refine ⟨⟨hi,by rwa [G.T.twin_invol],?_⟩,⟨by omega,?_,?_⟩,⟨by omega,?_,?_⟩,by omega,?_,?_⟩
  · intro k hk hk'
    rw [G.T.twin_invol]
    exact avoid k hk (by omega) (by omega) (by omega) (by omega)
  · rw [G.T.twin_invol,← hb,← Function.iterate_add_apply,Nat.sub_add_cancel hij.le,hc]
  · intro k hk hk'
    rw [G.T.twin_invol,← hb,← Function.iterate_add_apply]
    exact avoid _ (by omega) (by omega) (by omega) (by omega) (by omega)
  · rw [G.T.twin_invol,← hc,← Function.iterate_add_apply,Nat.sub_add_cancel hjl.le,hd]
  · intro k hk hk'
    rw [G.T.twin_invol,← hc,← Function.iterate_add_apply]
    exact avoid _ (by omega) (by omega) (by omega) (by omega) (by omega)
  · rw [G.T.twin_invol,← hd,← Function.iterate_add_apply,Nat.sub_add_cancel hl.le,← ha,rotVInv_pow_deg]
  · intro k hk hk'
    rw [G.T.twin_invol,← hd,← Function.iterate_add_apply]
    exact avoid _ (by omega) (by omega) (by omega) (by omega) (by omega)

lemma turn0 (G : PlaneTri D V) (ha : G.T.vert a = v)
    (allD : ∀ e ∈ C, G.T.vert e = v → e = a) :
    Turn G.T C (G.T.twin a) a (G.deg v) := by
  have ht : G.T.head (G.T.twin a) = v := by unfold DartTri.head; rw [G.T.twin_invol,ha]
  have h := at_leaf G (C := C) ht rfl (by rw [G.T.twin_invol]; exact allD)
  rwa [G.T.twin_invol] at h

lemma turn1 (G : PlaneTri D V) (ha : G.T.vert a = v)
    (hi : 0 < i) (hi' : i < G.deg v) (hb : G.T.rotVInv^[i] a = b)
    (allD : ∀ e ∈ C, G.T.vert e = v → e = a ∨ e = b) :
    Turn G.T C (G.T.twin a) b i ∧ Turn G.T C (G.T.twin b) a (G.deg v-i) := by
  have ht : G.T.head (G.T.twin a) = v := by unfold DartTri.head; rw [G.T.twin_invol,ha]
  have h := at_two G (C := C) (b := b) ht hi hi' (by rwa [G.T.twin_invol])
    (by rw [G.T.twin_invol]; exact allD)
  rwa [G.T.twin_invol] at h

end Slit

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeDouble -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

namespace Slit

set_option maxHeartbeats 1200000 in
lemma tree_xxx (G : HomotopyDiskPlane D V) {x y a b : V} {p q r : D}
    (hnod : [x,y,a,b].Nodup)
    (honly : ∀ z, G.deg z ≠ 6 → z ∈ ({x,y,a,b} : Finset V))
    (hp : G.T.vert p = x) (hp' : G.T.head p = y)
    (hq : G.T.vert q = x) (hq' : G.T.head q = a)
    (hr : G.T.vert r = x) (hr' : G.T.head r = b)
    {iq ir : ℕ}
    (hox0 : 0 < iq) (hox1 : iq < ir) (hox2 : ir < G.deg x)
    (heq : G.T.rotVInv^[iq] p = q)
    (her : G.T.rotVInv^[ir] p = r) :
    sweep [G.deg y,iq,G.deg a,ir-iq,G.deg b,G.deg x-ir] 0 = ((0,0),-2) := by
  simp at hnod
  let C : Finset D := {r,(G.T.twin r),q,(G.T.twin q),p,(G.T.twin p)}
  let S : Finset V := {b,a,y,x}
  have H : Tree G.T C S := by
    have h0 := Tree.root G.T x
    have h1 := h0.leaf hp hp' (by simp) (by simp; grind)
    have h2 := h1.leaf hq hq' (by simp) (by simp; grind)
    have h3 := h2.leaf hr hr' (by simp) (by simp; grind)
    exact h3
  have cov : ∀ z, G.deg z ≠ 6 → z ∈ S := by
    intro z hz
    have := honly z hz
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at this ⊢
    grind only
  have tvp : G.T.vert (G.T.twin p) = y := hp'
  have thp : G.T.head (G.T.twin p) = x := by unfold DartTri.head; rw [G.T.twin_invol,hp]
  have tvq : G.T.vert (G.T.twin q) = a := hq'
  have thq : G.T.head (G.T.twin q) = x := by unfold DartTri.head; rw [G.T.twin_invol,hq]
  have tvr : G.T.vert (G.T.twin r) = b := hr'
  have thr : G.T.head (G.T.twin r) = x := by unfold DartTri.head; rw [G.T.twin_invol,hr]
  have outx : ∀ d ∈ C, G.T.vert d = x → d = p ∨ d = q ∨ d = r := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outy : ∀ d ∈ C, G.T.vert d = y → d = (G.T.twin p) := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outa : ∀ d ∈ C, G.T.vert d = a → d = (G.T.twin q) := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outb : ∀ d ∈ C, G.T.vert d = b → d = (G.T.twin r) := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  obtain ⟨tux0,tux1,tux2⟩ := at_three G.toPlaneTri hp hox0 hox1 hox2 heq her outx
  have tuy0 := turn0 G.toPlaneTri tvp outy
  rw [G.T.twin_invol] at tuy0
  have tua0 := turn0 G.toPlaneTri tvq outa
  rw [G.T.twin_invol] at tua0
  have tub0 := turn0 G.toPlaneTri tvr outb
  rw [G.T.twin_invol] at tub0
  let L := [p,(G.T.twin p),q,(G.T.twin q),r,(G.T.twin r)]
  have hn : L.Nodup := by
    apply List.Nodup.of_map (fun z => (G.T.vert z,G.T.head z))
    simp only [L,List.map_cons,List.map_nil,hp,hp',tvp,thp,hq,hq',tvq,thq,hr,hr',tvr,thr,
      List.nodup_cons,List.mem_cons,List.not_mem_nil,Prod.mk.injEq,List.nodup_nil]
    clear * - hnod
    grind only
  have hc : L.toFinset = C := by
    ext d
    simp only [L,C,List.mem_toFinset,List.mem_cons,List.not_mem_nil,Finset.mem_insert,Finset.mem_singleton]
    grind only
  exact contour G H cov (a := p)
    (.cons tuy0 (.cons tux0 (.cons tua0 (.cons tux1 (.cons tub0 (.cons tux2 (.nil _))))))) hn hc


set_option maxHeartbeats 1200000 in
lemma tree_xxy (G : HomotopyDiskPlane D V) {x y a b : V} {p q r : D}
    (hnod : [x,y,a,b].Nodup)
    (honly : ∀ z, G.deg z ≠ 6 → z ∈ ({x,y,a,b} : Finset V))
    (hp : G.T.vert p = x) (hp' : G.T.head p = y)
    (hq : G.T.vert q = x) (hq' : G.T.head q = a)
    (hr : G.T.vert r = y) (hr' : G.T.head r = b)
    {iq ir : ℕ}
    (hox0 : 0 < iq) (hox1 : iq < G.deg x) (hoy0 : 0 < ir) (hoy1 : ir < G.deg y)
    (heq : G.T.rotVInv^[iq] p = q)
    (her : G.T.rotVInv^[ir] (G.T.twin p) = r) :
    sweep [ir,G.deg b,G.deg y-ir,iq,G.deg a,G.deg x-iq] 0 = ((0,0),-2) := by
  simp at hnod
  let C : Finset D := {r,(G.T.twin r),q,(G.T.twin q),p,(G.T.twin p)}
  let S : Finset V := {b,a,y,x}
  have H : Tree G.T C S := by
    have h0 := Tree.root G.T x
    have h1 := h0.leaf hp hp' (by simp) (by simp; grind)
    have h2 := h1.leaf hq hq' (by simp) (by simp; grind)
    have h3 := h2.leaf hr hr' (by simp) (by simp; grind)
    exact h3
  have cov : ∀ z, G.deg z ≠ 6 → z ∈ S := by
    intro z hz
    have := honly z hz
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at this ⊢
    grind only
  have tvp : G.T.vert (G.T.twin p) = y := hp'
  have thp : G.T.head (G.T.twin p) = x := by unfold DartTri.head; rw [G.T.twin_invol,hp]
  have tvq : G.T.vert (G.T.twin q) = a := hq'
  have thq : G.T.head (G.T.twin q) = x := by unfold DartTri.head; rw [G.T.twin_invol,hq]
  have tvr : G.T.vert (G.T.twin r) = b := hr'
  have thr : G.T.head (G.T.twin r) = y := by unfold DartTri.head; rw [G.T.twin_invol,hr]
  have outx : ∀ d ∈ C, G.T.vert d = x → d = p ∨ d = q := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outy : ∀ d ∈ C, G.T.vert d = y → d = (G.T.twin p) ∨ d = r := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outa : ∀ d ∈ C, G.T.vert d = a → d = (G.T.twin q) := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outb : ∀ d ∈ C, G.T.vert d = b → d = (G.T.twin r) := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  obtain ⟨tux0,tux1⟩ := turn1 G.toPlaneTri hp hox0 hox1 heq outx
  obtain ⟨tuy0,tuy1⟩ := turn1 G.toPlaneTri tvp hoy0 hoy1 her outy
  rw [G.T.twin_invol] at tuy0
  have tua0 := turn0 G.toPlaneTri tvq outa
  rw [G.T.twin_invol] at tua0
  have tub0 := turn0 G.toPlaneTri tvr outb
  rw [G.T.twin_invol] at tub0
  let L := [p,r,(G.T.twin r),(G.T.twin p),q,(G.T.twin q)]
  have hn : L.Nodup := by
    apply List.Nodup.of_map (fun z => (G.T.vert z,G.T.head z))
    simp only [L,List.map_cons,List.map_nil,hp,hp',tvp,thp,hq,hq',tvq,thq,hr,hr',tvr,thr,
      List.nodup_cons,List.mem_cons,List.not_mem_nil,Prod.mk.injEq,List.nodup_nil]
    clear * - hnod
    grind only
  have hc : L.toFinset = C := by
    ext d
    simp only [L,C,List.mem_toFinset,List.mem_cons,List.not_mem_nil,Finset.mem_insert,Finset.mem_singleton]
    grind only
  exact contour G H cov (a := p)
    (.cons tuy0 (.cons tub0 (.cons tuy1 (.cons tux0 (.cons tua0 (.cons tux1 (.nil _))))))) hn hc


set_option maxHeartbeats 1200000 in
lemma tree_xyy (G : HomotopyDiskPlane D V) {x y a b : V} {p q r : D}
    (hnod : [x,y,a,b].Nodup)
    (honly : ∀ z, G.deg z ≠ 6 → z ∈ ({x,y,a,b} : Finset V))
    (hp : G.T.vert p = x) (hp' : G.T.head p = y)
    (hq : G.T.vert q = y) (hq' : G.T.head q = a)
    (hr : G.T.vert r = y) (hr' : G.T.head r = b)
    {iq ir : ℕ}
    (hoy0 : 0 < iq) (hoy1 : iq < ir) (hoy2 : ir < G.deg y)
    (heq : G.T.rotVInv^[iq] (G.T.twin p) = q)
    (her : G.T.rotVInv^[ir] (G.T.twin p) = r) :
    sweep [iq,G.deg a,ir-iq,G.deg b,G.deg y-ir,G.deg x] 0 = ((0,0),-2) := by
  simp at hnod
  let C : Finset D := {r,(G.T.twin r),q,(G.T.twin q),p,(G.T.twin p)}
  let S : Finset V := {b,a,y,x}
  have H : Tree G.T C S := by
    have h0 := Tree.root G.T x
    have h1 := h0.leaf hp hp' (by simp) (by simp; grind)
    have h2 := h1.leaf hq hq' (by simp) (by simp; grind)
    have h3 := h2.leaf hr hr' (by simp) (by simp; grind)
    exact h3
  have cov : ∀ z, G.deg z ≠ 6 → z ∈ S := by
    intro z hz
    have := honly z hz
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at this ⊢
    grind only
  have tvp : G.T.vert (G.T.twin p) = y := hp'
  have thp : G.T.head (G.T.twin p) = x := by unfold DartTri.head; rw [G.T.twin_invol,hp]
  have tvq : G.T.vert (G.T.twin q) = a := hq'
  have thq : G.T.head (G.T.twin q) = y := by unfold DartTri.head; rw [G.T.twin_invol,hq]
  have tvr : G.T.vert (G.T.twin r) = b := hr'
  have thr : G.T.head (G.T.twin r) = y := by unfold DartTri.head; rw [G.T.twin_invol,hr]
  have outx : ∀ d ∈ C, G.T.vert d = x → d = p := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outy : ∀ d ∈ C, G.T.vert d = y → d = (G.T.twin p) ∨ d = q ∨ d = r := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outa : ∀ d ∈ C, G.T.vert d = a → d = (G.T.twin q) := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outb : ∀ d ∈ C, G.T.vert d = b → d = (G.T.twin r) := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have tux0 := turn0 G.toPlaneTri hp outx
  obtain ⟨tuy0,tuy1,tuy2⟩ := at_three G.toPlaneTri tvp hoy0 hoy1 hoy2 heq her outy
  rw [G.T.twin_invol] at tuy0
  have tua0 := turn0 G.toPlaneTri tvq outa
  rw [G.T.twin_invol] at tua0
  have tub0 := turn0 G.toPlaneTri tvr outb
  rw [G.T.twin_invol] at tub0
  let L := [p,q,(G.T.twin q),r,(G.T.twin r),(G.T.twin p)]
  have hn : L.Nodup := by
    apply List.Nodup.of_map (fun z => (G.T.vert z,G.T.head z))
    simp only [L,List.map_cons,List.map_nil,hp,hp',tvp,thp,hq,hq',tvq,thq,hr,hr',tvr,thr,
      List.nodup_cons,List.mem_cons,List.not_mem_nil,Prod.mk.injEq,List.nodup_nil]
    clear * - hnod
    grind only
  have hc : L.toFinset = C := by
    ext d
    simp only [L,C,List.mem_toFinset,List.mem_cons,List.not_mem_nil,Finset.mem_insert,Finset.mem_singleton]
    grind only
  exact contour G H cov (a := p)
    (.cons tuy0 (.cons tua0 (.cons tuy1 (.cons tub0 (.cons tuy2 (.cons tux0 (.nil _))))))) hn hc


set_option maxHeartbeats 1200000 in
lemma tree_xxxx (G : HomotopyDiskPlane D V) {x y a b c : V} {p q r s : D}
    (hnod : [x,y,a,b,c].Nodup)
    (honly : ∀ z, G.deg z ≠ 6 → z ∈ ({x,y,a,b,c} : Finset V))
    (hp : G.T.vert p = x) (hp' : G.T.head p = y)
    (hq : G.T.vert q = x) (hq' : G.T.head q = a)
    (hr : G.T.vert r = x) (hr' : G.T.head r = b)
    (hs : G.T.vert s = x) (hs' : G.T.head s = c)
    {iq ir is : ℕ}
    (hox0 : 0 < iq) (hox1 : iq < ir) (hox2 : ir < is) (hox3 : is < G.deg x)
    (heq : G.T.rotVInv^[iq] p = q)
    (her : G.T.rotVInv^[ir] p = r)
    (hes : G.T.rotVInv^[is] p = s) :
    sweep [G.deg y,iq,G.deg a,ir-iq,G.deg b,is-ir,G.deg c,G.deg x-is] 0 = ((0,0),-2) := by
  simp at hnod
  let C : Finset D := {s,(G.T.twin s),r,(G.T.twin r),q,(G.T.twin q),p,(G.T.twin p)}
  let S : Finset V := {c,b,a,y,x}
  have H : Tree G.T C S := by
    have h0 := Tree.root G.T x
    have h1 := h0.leaf hp hp' (by simp) (by simp; grind)
    have h2 := h1.leaf hq hq' (by simp) (by simp; grind)
    have h3 := h2.leaf hr hr' (by simp) (by simp; grind)
    have h4 := h3.leaf hs hs' (by simp) (by simp; grind)
    exact h4
  have cov : ∀ z, G.deg z ≠ 6 → z ∈ S := by
    intro z hz
    have := honly z hz
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at this ⊢
    grind only
  have tvp : G.T.vert (G.T.twin p) = y := hp'
  have thp : G.T.head (G.T.twin p) = x := by unfold DartTri.head; rw [G.T.twin_invol,hp]
  have tvq : G.T.vert (G.T.twin q) = a := hq'
  have thq : G.T.head (G.T.twin q) = x := by unfold DartTri.head; rw [G.T.twin_invol,hq]
  have tvr : G.T.vert (G.T.twin r) = b := hr'
  have thr : G.T.head (G.T.twin r) = x := by unfold DartTri.head; rw [G.T.twin_invol,hr]
  have tvs : G.T.vert (G.T.twin s) = c := hs'
  have ths : G.T.head (G.T.twin s) = x := by unfold DartTri.head; rw [G.T.twin_invol,hs]
  have outx : ∀ d ∈ C, G.T.vert d = x → d = p ∨ d = q ∨ d = r ∨ d = s := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outy : ∀ d ∈ C, G.T.vert d = y → d = (G.T.twin p) := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outa : ∀ d ∈ C, G.T.vert d = a → d = (G.T.twin q) := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outb : ∀ d ∈ C, G.T.vert d = b → d = (G.T.twin r) := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outc : ∀ d ∈ C, G.T.vert d = c → d = (G.T.twin s) := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  obtain ⟨tux0,tux1,tux2,tux3⟩ := at_four G.toPlaneTri hp hox0 hox1 hox2 hox3 heq her hes outx
  have tuy0 := turn0 G.toPlaneTri tvp outy
  rw [G.T.twin_invol] at tuy0
  have tua0 := turn0 G.toPlaneTri tvq outa
  rw [G.T.twin_invol] at tua0
  have tub0 := turn0 G.toPlaneTri tvr outb
  rw [G.T.twin_invol] at tub0
  have tuc0 := turn0 G.toPlaneTri tvs outc
  rw [G.T.twin_invol] at tuc0
  let L := [p,(G.T.twin p),q,(G.T.twin q),r,(G.T.twin r),s,(G.T.twin s)]
  have hn : L.Nodup := by
    apply List.Nodup.of_map (fun z => (G.T.vert z,G.T.head z))
    simp only [L,List.map_cons,List.map_nil,hp,hp',tvp,thp,hq,hq',tvq,thq,hr,hr',tvr,thr,hs,hs',tvs,ths,
      List.nodup_cons,List.mem_cons,List.not_mem_nil,Prod.mk.injEq,List.nodup_nil]
    clear * - hnod
    grind only
  have hc : L.toFinset = C := by
    ext d
    simp only [L,C,List.mem_toFinset,List.mem_cons,List.not_mem_nil,Finset.mem_insert,Finset.mem_singleton]
    grind only
  exact contour G H cov (a := p)
    (.cons tuy0 (.cons tux0 (.cons tua0 (.cons tux1 (.cons tub0 (.cons tux2 (.cons tuc0 (.cons tux3 (.nil _))))))))) hn hc


set_option maxHeartbeats 1200000 in
lemma tree_xxxy (G : HomotopyDiskPlane D V) {x y a b c : V} {p q r s : D}
    (hnod : [x,y,a,b,c].Nodup)
    (honly : ∀ z, G.deg z ≠ 6 → z ∈ ({x,y,a,b,c} : Finset V))
    (hp : G.T.vert p = x) (hp' : G.T.head p = y)
    (hq : G.T.vert q = x) (hq' : G.T.head q = a)
    (hr : G.T.vert r = x) (hr' : G.T.head r = b)
    (hs : G.T.vert s = y) (hs' : G.T.head s = c)
    {iq ir is : ℕ}
    (hox0 : 0 < iq) (hox1 : iq < ir) (hox2 : ir < G.deg x) (hoy0 : 0 < is) (hoy1 : is < G.deg y)
    (heq : G.T.rotVInv^[iq] p = q)
    (her : G.T.rotVInv^[ir] p = r)
    (hes : G.T.rotVInv^[is] (G.T.twin p) = s) :
    sweep [is,G.deg c,G.deg y-is,iq,G.deg a,ir-iq,G.deg b,G.deg x-ir] 0 = ((0,0),-2) := by
  simp at hnod
  let C : Finset D := {s,(G.T.twin s),r,(G.T.twin r),q,(G.T.twin q),p,(G.T.twin p)}
  let S : Finset V := {c,b,a,y,x}
  have H : Tree G.T C S := by
    have h0 := Tree.root G.T x
    have h1 := h0.leaf hp hp' (by simp) (by simp; grind)
    have h2 := h1.leaf hq hq' (by simp) (by simp; grind)
    have h3 := h2.leaf hr hr' (by simp) (by simp; grind)
    have h4 := h3.leaf hs hs' (by simp) (by simp; grind)
    exact h4
  have cov : ∀ z, G.deg z ≠ 6 → z ∈ S := by
    intro z hz
    have := honly z hz
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at this ⊢
    grind only
  have tvp : G.T.vert (G.T.twin p) = y := hp'
  have thp : G.T.head (G.T.twin p) = x := by unfold DartTri.head; rw [G.T.twin_invol,hp]
  have tvq : G.T.vert (G.T.twin q) = a := hq'
  have thq : G.T.head (G.T.twin q) = x := by unfold DartTri.head; rw [G.T.twin_invol,hq]
  have tvr : G.T.vert (G.T.twin r) = b := hr'
  have thr : G.T.head (G.T.twin r) = x := by unfold DartTri.head; rw [G.T.twin_invol,hr]
  have tvs : G.T.vert (G.T.twin s) = c := hs'
  have ths : G.T.head (G.T.twin s) = y := by unfold DartTri.head; rw [G.T.twin_invol,hs]
  have outx : ∀ d ∈ C, G.T.vert d = x → d = p ∨ d = q ∨ d = r := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outy : ∀ d ∈ C, G.T.vert d = y → d = (G.T.twin p) ∨ d = s := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outa : ∀ d ∈ C, G.T.vert d = a → d = (G.T.twin q) := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outb : ∀ d ∈ C, G.T.vert d = b → d = (G.T.twin r) := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outc : ∀ d ∈ C, G.T.vert d = c → d = (G.T.twin s) := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  obtain ⟨tux0,tux1,tux2⟩ := at_three G.toPlaneTri hp hox0 hox1 hox2 heq her outx
  obtain ⟨tuy0,tuy1⟩ := turn1 G.toPlaneTri tvp hoy0 hoy1 hes outy
  rw [G.T.twin_invol] at tuy0
  have tua0 := turn0 G.toPlaneTri tvq outa
  rw [G.T.twin_invol] at tua0
  have tub0 := turn0 G.toPlaneTri tvr outb
  rw [G.T.twin_invol] at tub0
  have tuc0 := turn0 G.toPlaneTri tvs outc
  rw [G.T.twin_invol] at tuc0
  let L := [p,s,(G.T.twin s),(G.T.twin p),q,(G.T.twin q),r,(G.T.twin r)]
  have hn : L.Nodup := by
    apply List.Nodup.of_map (fun z => (G.T.vert z,G.T.head z))
    simp only [L,List.map_cons,List.map_nil,hp,hp',tvp,thp,hq,hq',tvq,thq,hr,hr',tvr,thr,hs,hs',tvs,ths,
      List.nodup_cons,List.mem_cons,List.not_mem_nil,Prod.mk.injEq,List.nodup_nil]
    clear * - hnod
    grind only
  have hc : L.toFinset = C := by
    ext d
    simp only [L,C,List.mem_toFinset,List.mem_cons,List.not_mem_nil,Finset.mem_insert,Finset.mem_singleton]
    grind only
  exact contour G H cov (a := p)
    (.cons tuy0 (.cons tuc0 (.cons tuy1 (.cons tux0 (.cons tua0 (.cons tux1 (.cons tub0 (.cons tux2 (.nil _))))))))) hn hc


set_option maxHeartbeats 1200000 in
lemma tree_xxyy (G : HomotopyDiskPlane D V) {x y a b c : V} {p q r s : D}
    (hnod : [x,y,a,b,c].Nodup)
    (honly : ∀ z, G.deg z ≠ 6 → z ∈ ({x,y,a,b,c} : Finset V))
    (hp : G.T.vert p = x) (hp' : G.T.head p = y)
    (hq : G.T.vert q = x) (hq' : G.T.head q = a)
    (hr : G.T.vert r = y) (hr' : G.T.head r = b)
    (hs : G.T.vert s = y) (hs' : G.T.head s = c)
    {iq ir is : ℕ}
    (hox0 : 0 < iq) (hox1 : iq < G.deg x) (hoy0 : 0 < ir) (hoy1 : ir < is) (hoy2 : is < G.deg y)
    (heq : G.T.rotVInv^[iq] p = q)
    (her : G.T.rotVInv^[ir] (G.T.twin p) = r)
    (hes : G.T.rotVInv^[is] (G.T.twin p) = s) :
    sweep [ir,G.deg b,is-ir,G.deg c,G.deg y-is,iq,G.deg a,G.deg x-iq] 0 = ((0,0),-2) := by
  simp at hnod
  let C : Finset D := {s,(G.T.twin s),r,(G.T.twin r),q,(G.T.twin q),p,(G.T.twin p)}
  let S : Finset V := {c,b,a,y,x}
  have H : Tree G.T C S := by
    have h0 := Tree.root G.T x
    have h1 := h0.leaf hp hp' (by simp) (by simp; grind)
    have h2 := h1.leaf hq hq' (by simp) (by simp; grind)
    have h3 := h2.leaf hr hr' (by simp) (by simp; grind)
    have h4 := h3.leaf hs hs' (by simp) (by simp; grind)
    exact h4
  have cov : ∀ z, G.deg z ≠ 6 → z ∈ S := by
    intro z hz
    have := honly z hz
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at this ⊢
    grind only
  have tvp : G.T.vert (G.T.twin p) = y := hp'
  have thp : G.T.head (G.T.twin p) = x := by unfold DartTri.head; rw [G.T.twin_invol,hp]
  have tvq : G.T.vert (G.T.twin q) = a := hq'
  have thq : G.T.head (G.T.twin q) = x := by unfold DartTri.head; rw [G.T.twin_invol,hq]
  have tvr : G.T.vert (G.T.twin r) = b := hr'
  have thr : G.T.head (G.T.twin r) = y := by unfold DartTri.head; rw [G.T.twin_invol,hr]
  have tvs : G.T.vert (G.T.twin s) = c := hs'
  have ths : G.T.head (G.T.twin s) = y := by unfold DartTri.head; rw [G.T.twin_invol,hs]
  have outx : ∀ d ∈ C, G.T.vert d = x → d = p ∨ d = q := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outy : ∀ d ∈ C, G.T.vert d = y → d = (G.T.twin p) ∨ d = r ∨ d = s := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outa : ∀ d ∈ C, G.T.vert d = a → d = (G.T.twin q) := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outb : ∀ d ∈ C, G.T.vert d = b → d = (G.T.twin r) := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outc : ∀ d ∈ C, G.T.vert d = c → d = (G.T.twin s) := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  obtain ⟨tux0,tux1⟩ := turn1 G.toPlaneTri hp hox0 hox1 heq outx
  obtain ⟨tuy0,tuy1,tuy2⟩ := at_three G.toPlaneTri tvp hoy0 hoy1 hoy2 her hes outy
  rw [G.T.twin_invol] at tuy0
  have tua0 := turn0 G.toPlaneTri tvq outa
  rw [G.T.twin_invol] at tua0
  have tub0 := turn0 G.toPlaneTri tvr outb
  rw [G.T.twin_invol] at tub0
  have tuc0 := turn0 G.toPlaneTri tvs outc
  rw [G.T.twin_invol] at tuc0
  let L := [p,r,(G.T.twin r),s,(G.T.twin s),(G.T.twin p),q,(G.T.twin q)]
  have hn : L.Nodup := by
    apply List.Nodup.of_map (fun z => (G.T.vert z,G.T.head z))
    simp only [L,List.map_cons,List.map_nil,hp,hp',tvp,thp,hq,hq',tvq,thq,hr,hr',tvr,thr,hs,hs',tvs,ths,
      List.nodup_cons,List.mem_cons,List.not_mem_nil,Prod.mk.injEq,List.nodup_nil]
    clear * - hnod
    grind only
  have hc : L.toFinset = C := by
    ext d
    simp only [L,C,List.mem_toFinset,List.mem_cons,List.not_mem_nil,Finset.mem_insert,Finset.mem_singleton]
    grind only
  exact contour G H cov (a := p)
    (.cons tuy0 (.cons tub0 (.cons tuy1 (.cons tuc0 (.cons tuy2 (.cons tux0 (.cons tua0 (.cons tux1 (.nil _))))))))) hn hc


set_option maxHeartbeats 1200000 in
lemma tree_xyyy (G : HomotopyDiskPlane D V) {x y a b c : V} {p q r s : D}
    (hnod : [x,y,a,b,c].Nodup)
    (honly : ∀ z, G.deg z ≠ 6 → z ∈ ({x,y,a,b,c} : Finset V))
    (hp : G.T.vert p = x) (hp' : G.T.head p = y)
    (hq : G.T.vert q = y) (hq' : G.T.head q = a)
    (hr : G.T.vert r = y) (hr' : G.T.head r = b)
    (hs : G.T.vert s = y) (hs' : G.T.head s = c)
    {iq ir is : ℕ}
    (hoy0 : 0 < iq) (hoy1 : iq < ir) (hoy2 : ir < is) (hoy3 : is < G.deg y)
    (heq : G.T.rotVInv^[iq] (G.T.twin p) = q)
    (her : G.T.rotVInv^[ir] (G.T.twin p) = r)
    (hes : G.T.rotVInv^[is] (G.T.twin p) = s) :
    sweep [iq,G.deg a,ir-iq,G.deg b,is-ir,G.deg c,G.deg y-is,G.deg x] 0 = ((0,0),-2) := by
  simp at hnod
  let C : Finset D := {s,(G.T.twin s),r,(G.T.twin r),q,(G.T.twin q),p,(G.T.twin p)}
  let S : Finset V := {c,b,a,y,x}
  have H : Tree G.T C S := by
    have h0 := Tree.root G.T x
    have h1 := h0.leaf hp hp' (by simp) (by simp; grind)
    have h2 := h1.leaf hq hq' (by simp) (by simp; grind)
    have h3 := h2.leaf hr hr' (by simp) (by simp; grind)
    have h4 := h3.leaf hs hs' (by simp) (by simp; grind)
    exact h4
  have cov : ∀ z, G.deg z ≠ 6 → z ∈ S := by
    intro z hz
    have := honly z hz
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at this ⊢
    grind only
  have tvp : G.T.vert (G.T.twin p) = y := hp'
  have thp : G.T.head (G.T.twin p) = x := by unfold DartTri.head; rw [G.T.twin_invol,hp]
  have tvq : G.T.vert (G.T.twin q) = a := hq'
  have thq : G.T.head (G.T.twin q) = y := by unfold DartTri.head; rw [G.T.twin_invol,hq]
  have tvr : G.T.vert (G.T.twin r) = b := hr'
  have thr : G.T.head (G.T.twin r) = y := by unfold DartTri.head; rw [G.T.twin_invol,hr]
  have tvs : G.T.vert (G.T.twin s) = c := hs'
  have ths : G.T.head (G.T.twin s) = y := by unfold DartTri.head; rw [G.T.twin_invol,hs]
  have outx : ∀ d ∈ C, G.T.vert d = x → d = p := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outy : ∀ d ∈ C, G.T.vert d = y → d = (G.T.twin p) ∨ d = q ∨ d = r ∨ d = s := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outa : ∀ d ∈ C, G.T.vert d = a → d = (G.T.twin q) := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outb : ∀ d ∈ C, G.T.vert d = b → d = (G.T.twin r) := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have outc : ∀ d ∈ C, G.T.vert d = c → d = (G.T.twin s) := by
    simp only [C,Finset.mem_insert,Finset.mem_singleton]; grind only
  have tux0 := turn0 G.toPlaneTri hp outx
  obtain ⟨tuy0,tuy1,tuy2,tuy3⟩ := at_four G.toPlaneTri tvp hoy0 hoy1 hoy2 hoy3 heq her hes outy
  rw [G.T.twin_invol] at tuy0
  have tua0 := turn0 G.toPlaneTri tvq outa
  rw [G.T.twin_invol] at tua0
  have tub0 := turn0 G.toPlaneTri tvr outb
  rw [G.T.twin_invol] at tub0
  have tuc0 := turn0 G.toPlaneTri tvs outc
  rw [G.T.twin_invol] at tuc0
  let L := [p,q,(G.T.twin q),r,(G.T.twin r),s,(G.T.twin s),(G.T.twin p)]
  have hn : L.Nodup := by
    apply List.Nodup.of_map (fun z => (G.T.vert z,G.T.head z))
    simp only [L,List.map_cons,List.map_nil,hp,hp',tvp,thp,hq,hq',tvq,thq,hr,hr',tvr,thr,hs,hs',tvs,ths,
      List.nodup_cons,List.mem_cons,List.not_mem_nil,Prod.mk.injEq,List.nodup_nil]
    clear * - hnod
    grind only
  have hc : L.toFinset = C := by
    ext d
    simp only [L,C,List.mem_toFinset,List.mem_cons,List.not_mem_nil,Finset.mem_insert,Finset.mem_singleton]
    grind only
  exact contour G H cov (a := p)
    (.cons tuy0 (.cons tua0 (.cons tuy1 (.cons tub0 (.cons tuy2 (.cons tuc0 (.cons tuy3 (.cons tux0 (.nil _))))))))) hn hc

end Slit

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeDoubleCheck -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

namespace Slit

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
lemma reject_xxx (G : HomotopyDiskPlane D V) {p : D} {x y a b : V}
    (hp : G.T.vert p = x) (hp' : G.T.head p = y)
    (dx : G.deg x = 8) (dy : G.deg y = 7)
    (hn : [x,y,a,b].Nodup)
    (all : ∀ z, G.deg z ≠ 6 → z ∈ ({x,y,a,b} : Finset V))
    (dd : 4 ≤ G.deg a ∧ G.deg a ≤ 5 ∧ G.deg a + G.deg b = 9)
    {iq ir : ℕ}
    (hox0 : 0 < iq) (hox1 : iq < ir) (hox2 : ir < G.deg x)
    (ha : G.T.head (G.T.rotVInv^[iq] p) = a)
    (hb : G.T.head (G.T.rotVInv^[ir] p) = b) : False := by
  have H := tree_xxx G hn all hp hp'
    (q := (G.T.rotVInv^[iq] p)) (by rw [vert_rotVInv_iter]; exact hp) ha
    (r := (G.T.rotVInv^[ir] p)) (by rw [vert_rotVInv_iter]; exact hp) hb
    hox0 hox1 hox2 rfl rfl
  have aux : ∀ (t : Fin 2) (iq : Fin 7) (ir : Fin 7),
      (iq.val+1) < (ir.val+1) → sweep [7,(iq.val+1),(4+t.val),(ir.val+1)-(iq.val+1),(5-t.val),8-(ir.val+1)] 0 ≠ ((0,0),-2) := by decide +kernel
  have h := aux ⟨G.deg a-4,by omega⟩ ⟨iq-1,by omega⟩ ⟨ir-1,by omega⟩
  dsimp only at h
  rw [Nat.sub_add_cancel (by omega : 1 ≤ iq),Nat.sub_add_cancel (by omega : 1 ≤ ir),
    show 4+(G.deg a-4) = G.deg a by omega, show 5-(G.deg a-4) = G.deg b by omega] at h
  rw [dx,dy] at H
  exact h (by omega) H


set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
lemma reject_xxy (G : HomotopyDiskPlane D V) {p : D} {x y a b : V}
    (hp : G.T.vert p = x) (hp' : G.T.head p = y)
    (dx : G.deg x = 8) (dy : G.deg y = 7)
    (hn : [x,y,a,b].Nodup)
    (all : ∀ z, G.deg z ≠ 6 → z ∈ ({x,y,a,b} : Finset V))
    (dd : 4 ≤ G.deg a ∧ G.deg a ≤ 5 ∧ G.deg a + G.deg b = 9)
    {iq ir : ℕ}
    (hox0 : 0 < iq) (hox1 : iq < G.deg x) (hoy0 : 0 < ir) (hoy1 : ir < G.deg y)
    (ha : G.T.head (G.T.rotVInv^[iq] p) = a)
    (hb : G.T.head (G.T.rotVInv^[ir] (G.T.twin p)) = b) : False := by
  have H := tree_xxy G hn all hp hp'
    (q := (G.T.rotVInv^[iq] p)) (by rw [vert_rotVInv_iter]; exact hp) ha
    (r := (G.T.rotVInv^[ir] (G.T.twin p))) (by rw [vert_rotVInv_iter]; exact hp') hb
    hox0 hox1 hoy0 hoy1 rfl rfl
  have aux : ∀ (t : Fin 2) (iq : Fin 7) (ir : Fin 6),
      sweep [(ir.val+1),(5-t.val),7-(ir.val+1),(iq.val+1),(4+t.val),8-(iq.val+1)] 0 ≠ ((0,0),-2) := by decide +kernel
  have h := aux ⟨G.deg a-4,by omega⟩ ⟨iq-1,by omega⟩ ⟨ir-1,by omega⟩
  dsimp only at h
  rw [Nat.sub_add_cancel (by omega : 1 ≤ iq),Nat.sub_add_cancel (by omega : 1 ≤ ir),
    show 4+(G.deg a-4) = G.deg a by omega, show 5-(G.deg a-4) = G.deg b by omega] at h
  rw [dx,dy] at H
  exact h  H


set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
lemma reject_xyy (G : HomotopyDiskPlane D V) {p : D} {x y a b : V}
    (hp : G.T.vert p = x) (hp' : G.T.head p = y)
    (dx : G.deg x = 8) (dy : G.deg y = 7)
    (hn : [x,y,a,b].Nodup)
    (all : ∀ z, G.deg z ≠ 6 → z ∈ ({x,y,a,b} : Finset V))
    (dd : 4 ≤ G.deg a ∧ G.deg a ≤ 5 ∧ G.deg a + G.deg b = 9)
    {iq ir : ℕ}
    (hoy0 : 0 < iq) (hoy1 : iq < ir) (hoy2 : ir < G.deg y)
    (ha : G.T.head (G.T.rotVInv^[iq] (G.T.twin p)) = a)
    (hb : G.T.head (G.T.rotVInv^[ir] (G.T.twin p)) = b) : False := by
  have H := tree_xyy G hn all hp hp'
    (q := (G.T.rotVInv^[iq] (G.T.twin p))) (by rw [vert_rotVInv_iter]; exact hp') ha
    (r := (G.T.rotVInv^[ir] (G.T.twin p))) (by rw [vert_rotVInv_iter]; exact hp') hb
    hoy0 hoy1 hoy2 rfl rfl
  have aux : ∀ (t : Fin 2) (iq : Fin 6) (ir : Fin 6),
      (iq.val+1) < (ir.val+1) → sweep [(iq.val+1),(4+t.val),(ir.val+1)-(iq.val+1),(5-t.val),7-(ir.val+1),8] 0 ≠ ((0,0),-2) := by decide +kernel
  have h := aux ⟨G.deg a-4,by omega⟩ ⟨iq-1,by omega⟩ ⟨ir-1,by omega⟩
  dsimp only at h
  rw [Nat.sub_add_cancel (by omega : 1 ≤ iq),Nat.sub_add_cancel (by omega : 1 ≤ ir),
    show 4+(G.deg a-4) = G.deg a by omega, show 5-(G.deg a-4) = G.deg b by omega] at h
  rw [dx,dy] at H
  exact h (by omega) H


set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
lemma reject_xxxx (G : HomotopyDiskPlane D V) {p : D} {x y a b c : V}
    (hp : G.T.vert p = x) (hp' : G.T.head p = y)
    (dx : G.deg x = 8) (dy : G.deg y = 7)
    (hn : [x,y,a,b,c].Nodup)
    (all : ∀ z, G.deg z ≠ 6 → z ∈ ({x,y,a,b,c} : Finset V))
    (dd : G.deg a = 5 ∧ G.deg b = 5 ∧ G.deg c = 5)
    {iq ir is : ℕ}
    (hox0 : 0 < iq) (hox1 : iq < ir) (hox2 : ir < is) (hox3 : is < G.deg x)
    (ha : G.T.head (G.T.rotVInv^[iq] p) = a)
    (hb : G.T.head (G.T.rotVInv^[ir] p) = b)
    (hc : G.T.head (G.T.rotVInv^[is] p) = c) : False := by
  have H := tree_xxxx G hn all hp hp'
    (q := (G.T.rotVInv^[iq] p)) (by rw [vert_rotVInv_iter]; exact hp) ha
    (r := (G.T.rotVInv^[ir] p)) (by rw [vert_rotVInv_iter]; exact hp) hb
    (s := (G.T.rotVInv^[is] p)) (by rw [vert_rotVInv_iter]; exact hp) hc
    hox0 hox1 hox2 hox3 rfl rfl rfl
  have aux : ∀ (iq : Fin 7) (ir : Fin 7) (is : Fin 7),
      (iq.val+1) < (ir.val+1) → (ir.val+1) < (is.val+1) → sweep [7,(iq.val+1),5,(ir.val+1)-(iq.val+1),5,(is.val+1)-(ir.val+1),5,8-(is.val+1)] 0 ≠ ((0,0),-2) := by decide +kernel
  have h := aux ⟨iq-1,by omega⟩ ⟨ir-1,by omega⟩ ⟨is-1,by omega⟩
  dsimp only at h
  rw [Nat.sub_add_cancel (by omega : 1 ≤ iq),Nat.sub_add_cancel (by omega : 1 ≤ ir),Nat.sub_add_cancel (by omega : 1 ≤ is)] at h
  rw [dx,dy,dd.1,dd.2.1,dd.2.2] at H
  exact h (by omega) (by omega) H


set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
lemma reject_xxxy (G : HomotopyDiskPlane D V) {p : D} {x y a b c : V}
    (hp : G.T.vert p = x) (hp' : G.T.head p = y)
    (dx : G.deg x = 8) (dy : G.deg y = 7)
    (hn : [x,y,a,b,c].Nodup)
    (all : ∀ z, G.deg z ≠ 6 → z ∈ ({x,y,a,b,c} : Finset V))
    (dd : G.deg a = 5 ∧ G.deg b = 5 ∧ G.deg c = 5)
    {iq ir is : ℕ}
    (hox0 : 0 < iq) (hox1 : iq < ir) (hox2 : ir < G.deg x) (hoy0 : 0 < is) (hoy1 : is < G.deg y)
    (ha : G.T.head (G.T.rotVInv^[iq] p) = a)
    (hb : G.T.head (G.T.rotVInv^[ir] p) = b)
    (hc : G.T.head (G.T.rotVInv^[is] (G.T.twin p)) = c) : False := by
  have H := tree_xxxy G hn all hp hp'
    (q := (G.T.rotVInv^[iq] p)) (by rw [vert_rotVInv_iter]; exact hp) ha
    (r := (G.T.rotVInv^[ir] p)) (by rw [vert_rotVInv_iter]; exact hp) hb
    (s := (G.T.rotVInv^[is] (G.T.twin p))) (by rw [vert_rotVInv_iter]; exact hp') hc
    hox0 hox1 hox2 hoy0 hoy1 rfl rfl rfl
  have aux : ∀ (iq : Fin 7) (ir : Fin 7) (is : Fin 6),
      (iq.val+1) < (ir.val+1) → sweep [(is.val+1),5,7-(is.val+1),(iq.val+1),5,(ir.val+1)-(iq.val+1),5,8-(ir.val+1)] 0 ≠ ((0,0),-2) := by decide +kernel
  have h := aux ⟨iq-1,by omega⟩ ⟨ir-1,by omega⟩ ⟨is-1,by omega⟩
  dsimp only at h
  rw [Nat.sub_add_cancel (by omega : 1 ≤ iq),Nat.sub_add_cancel (by omega : 1 ≤ ir),Nat.sub_add_cancel (by omega : 1 ≤ is)] at h
  rw [dx,dy,dd.1,dd.2.1,dd.2.2] at H
  exact h (by omega) H


set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
lemma reject_xxyy (G : HomotopyDiskPlane D V) {p : D} {x y a b c : V}
    (hp : G.T.vert p = x) (hp' : G.T.head p = y)
    (dx : G.deg x = 8) (dy : G.deg y = 7)
    (hn : [x,y,a,b,c].Nodup)
    (all : ∀ z, G.deg z ≠ 6 → z ∈ ({x,y,a,b,c} : Finset V))
    (dd : G.deg a = 5 ∧ G.deg b = 5 ∧ G.deg c = 5)
    {iq ir is : ℕ}
    (hox0 : 0 < iq) (hox1 : iq < G.deg x) (hoy0 : 0 < ir) (hoy1 : ir < is) (hoy2 : is < G.deg y)
    (ha : G.T.head (G.T.rotVInv^[iq] p) = a)
    (hb : G.T.head (G.T.rotVInv^[ir] (G.T.twin p)) = b)
    (hc : G.T.head (G.T.rotVInv^[is] (G.T.twin p)) = c) : False := by
  have H := tree_xxyy G hn all hp hp'
    (q := (G.T.rotVInv^[iq] p)) (by rw [vert_rotVInv_iter]; exact hp) ha
    (r := (G.T.rotVInv^[ir] (G.T.twin p))) (by rw [vert_rotVInv_iter]; exact hp') hb
    (s := (G.T.rotVInv^[is] (G.T.twin p))) (by rw [vert_rotVInv_iter]; exact hp') hc
    hox0 hox1 hoy0 hoy1 hoy2 rfl rfl rfl
  have aux : ∀ (iq : Fin 7) (ir : Fin 6) (is : Fin 6),
      (ir.val+1) < (is.val+1) → sweep [(ir.val+1),5,(is.val+1)-(ir.val+1),5,7-(is.val+1),(iq.val+1),5,8-(iq.val+1)] 0 ≠ ((0,0),-2) := by decide +kernel
  have h := aux ⟨iq-1,by omega⟩ ⟨ir-1,by omega⟩ ⟨is-1,by omega⟩
  dsimp only at h
  rw [Nat.sub_add_cancel (by omega : 1 ≤ iq),Nat.sub_add_cancel (by omega : 1 ≤ ir),Nat.sub_add_cancel (by omega : 1 ≤ is)] at h
  rw [dx,dy,dd.1,dd.2.1,dd.2.2] at H
  exact h (by omega) H


set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
lemma reject_xyyy (G : HomotopyDiskPlane D V) {p : D} {x y a b c : V}
    (hp : G.T.vert p = x) (hp' : G.T.head p = y)
    (dx : G.deg x = 8) (dy : G.deg y = 7)
    (hn : [x,y,a,b,c].Nodup)
    (all : ∀ z, G.deg z ≠ 6 → z ∈ ({x,y,a,b,c} : Finset V))
    (dd : G.deg a = 5 ∧ G.deg b = 5 ∧ G.deg c = 5)
    {iq ir is : ℕ}
    (hoy0 : 0 < iq) (hoy1 : iq < ir) (hoy2 : ir < is) (hoy3 : is < G.deg y)
    (ha : G.T.head (G.T.rotVInv^[iq] (G.T.twin p)) = a)
    (hb : G.T.head (G.T.rotVInv^[ir] (G.T.twin p)) = b)
    (hc : G.T.head (G.T.rotVInv^[is] (G.T.twin p)) = c) : False := by
  have H := tree_xyyy G hn all hp hp'
    (q := (G.T.rotVInv^[iq] (G.T.twin p))) (by rw [vert_rotVInv_iter]; exact hp') ha
    (r := (G.T.rotVInv^[ir] (G.T.twin p))) (by rw [vert_rotVInv_iter]; exact hp') hb
    (s := (G.T.rotVInv^[is] (G.T.twin p))) (by rw [vert_rotVInv_iter]; exact hp') hc
    hoy0 hoy1 hoy2 hoy3 rfl rfl rfl
  have aux : ∀ (iq : Fin 6) (ir : Fin 6) (is : Fin 6),
      (iq.val+1) < (ir.val+1) → (ir.val+1) < (is.val+1) → sweep [(iq.val+1),5,(ir.val+1)-(iq.val+1),5,(is.val+1)-(ir.val+1),5,7-(is.val+1),8] 0 ≠ ((0,0),-2) := by decide +kernel
  have h := aux ⟨iq-1,by omega⟩ ⟨ir-1,by omega⟩ ⟨is-1,by omega⟩
  dsimp only at h
  rw [Nat.sub_add_cancel (by omega : 1 ≤ iq),Nat.sub_add_cancel (by omega : 1 ≤ ir),Nat.sub_add_cancel (by omega : 1 ≤ is)] at h
  rw [dx,dy,dd.1,dd.2.1,dd.2.2] at H
  exact h (by omega) (by omega) H

end Slit

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeDoubleSort -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}


namespace Slit
lemma leaf_slot (G : PlaneTri D V) {p : D} {x y a : V}
    (hp : G.T.vert p = x) (hp' : G.T.head p = y) (ha : G.adj x a ∨ G.adj y a)
    (hxa : x ≠ a) (hya : y ≠ a) :
    (∃ i, 0 < i ∧ i < G.deg x ∧ G.T.head (G.T.rotVInv^[i] p) = a) ∨
    (∃ i, 0 < i ∧ i < G.deg y ∧ G.T.head (G.T.rotVInv^[i] (G.T.twin p)) = a) := by
  rcases ha with ⟨d,hd,hd'⟩|⟨d,hd,hd'⟩
  · obtain ⟨i,h,h',eq⟩ := sector_index G hp hd (by rw [hp',hd']; exact hya)
    exact .inl ⟨i,h,h',by rw [eq,hd']⟩
  · obtain ⟨i,h,h',eq⟩ := sector_index G (p := G.T.twin p) hp' hd
      (by rw [hd']; unfold DartTri.head; rw [G.T.twin_invol,hp]; exact hxa)
    exact .inr ⟨i,h,h',by rw [eq,hd']⟩

set_option maxHeartbeats 2400000 in
lemma double2 (G : HomotopyDiskPlane D V) {p : D} {x y a b : V}
    (hp : G.T.vert p = x) (hp' : G.T.head p = y)
    (dx : G.deg x = 8) (dy : G.deg y = 7)
    (hn : [x,y,a,b].Nodup)
    (all : ∀ z, G.deg z ≠ 6 → z ∈ ({x,y,a,b} : Finset V))
    (dd : G.deg a = 4 ∧ G.deg b = 5)
    (cov : ∀ z, G.deg z < 6 → G.toPlaneTri.adj x z ∨ G.toPlaneTri.adj y z) : False := by
  simp at hn
  obtain Ha|Ha := leaf_slot G.toPlaneTri hp hp' (cov a (by omega)) (by grind only) (by grind only)
  all_goals obtain Hb|Hb := leaf_slot G.toPlaneTri hp hp' (cov b (by omega)) (by grind only) (by grind only)
  · obtain ⟨ia,ha,ka,ea⟩ := Ha
    obtain ⟨ib,hb,kb,eb⟩ := Hb
    have nab : ia ≠ ib := by intro h; rw [h,eb] at ea; grind only
    have order : (ia < ib) ∨ (ib < ia) := by omega
    rcases order with h0|h1
    · exact reject_xxx G (a := a) (b := b) hp hp' dx dy
        (by simp; grind only) (by intro z hz; have := all z hz; simp only [Finset.mem_insert,Finset.mem_singleton] at this ⊢; grind only)
        (by omega) (by omega) (by omega) (by omega) ea eb
    · exact reject_xxx G (a := b) (b := a) hp hp' dx dy
        (by simp; grind only) (by intro z hz; have := all z hz; simp only [Finset.mem_insert,Finset.mem_singleton] at this ⊢; grind only)
        (by omega) (by omega) (by omega) (by omega) eb ea
  · obtain ⟨ia,ha,ka,ea⟩ := Ha
    obtain ⟨ib,hb,kb,eb⟩ := Hb
    exact reject_xxy G (a := a) (b := b) hp hp' dx dy
        (by simp; grind only) (by intro z hz; have := all z hz; simp only [Finset.mem_insert,Finset.mem_singleton] at this ⊢; grind only)
        (by omega) (by omega) (by omega) (by omega) (by omega) ea eb
  · obtain ⟨ia,ha,ka,ea⟩ := Ha
    obtain ⟨ib,hb,kb,eb⟩ := Hb
    exact reject_xxy G (a := b) (b := a) hp hp' dx dy
        (by simp; grind only) (by intro z hz; have := all z hz; simp only [Finset.mem_insert,Finset.mem_singleton] at this ⊢; grind only)
        (by omega) (by omega) (by omega) (by omega) (by omega) eb ea
  · obtain ⟨ia,ha,ka,ea⟩ := Ha
    obtain ⟨ib,hb,kb,eb⟩ := Hb
    have nab : ia ≠ ib := by intro h; rw [h,eb] at ea; grind only
    have order : (ia < ib) ∨ (ib < ia) := by omega
    rcases order with h0|h1
    · exact reject_xyy G (a := a) (b := b) hp hp' dx dy
        (by simp; grind only) (by intro z hz; have := all z hz; simp only [Finset.mem_insert,Finset.mem_singleton] at this ⊢; grind only)
        (by omega) (by omega) (by omega) (by omega) ea eb
    · exact reject_xyy G (a := b) (b := a) hp hp' dx dy
        (by simp; grind only) (by intro z hz; have := all z hz; simp only [Finset.mem_insert,Finset.mem_singleton] at this ⊢; grind only)
        (by omega) (by omega) (by omega) (by omega) eb ea


set_option maxHeartbeats 2400000 in
lemma double3 (G : HomotopyDiskPlane D V) {p : D} {x y a b c : V}
    (hp : G.T.vert p = x) (hp' : G.T.head p = y)
    (dx : G.deg x = 8) (dy : G.deg y = 7)
    (hn : [x,y,a,b,c].Nodup)
    (all : ∀ z, G.deg z ≠ 6 → z ∈ ({x,y,a,b,c} : Finset V))
    (dd : G.deg a = 5 ∧ G.deg b = 5 ∧ G.deg c = 5)
    (cov : ∀ z, G.deg z < 6 → G.toPlaneTri.adj x z ∨ G.toPlaneTri.adj y z) : False := by
  simp at hn
  obtain Ha|Ha := leaf_slot G.toPlaneTri hp hp' (cov a (by omega)) (by grind only) (by grind only)
  all_goals obtain Hb|Hb := leaf_slot G.toPlaneTri hp hp' (cov b (by omega)) (by grind only) (by grind only)
  all_goals obtain Hc|Hc := leaf_slot G.toPlaneTri hp hp' (cov c (by omega)) (by grind only) (by grind only)
  · obtain ⟨ia,ha,ka,ea⟩ := Ha
    obtain ⟨ib,hb,kb,eb⟩ := Hb
    obtain ⟨ic,hc,kc,ec⟩ := Hc
    have nab : ia ≠ ib := by intro h; rw [h,eb] at ea; grind only
    have nac : ia ≠ ic := by intro h; rw [h,ec] at ea; grind only
    have nbc : ib ≠ ic := by intro h; rw [h,ec] at eb; grind only
    have order : (ia < ib ∧ ib < ic) ∨ (ia < ic ∧ ic < ib) ∨ (ib < ia ∧ ia < ic) ∨ (ib < ic ∧ ic < ia) ∨ (ic < ia ∧ ia < ib) ∨ (ic < ib ∧ ib < ia) := by omega
    rcases order with h0|h1|h2|h3|h4|h5
    · exact reject_xxxx G (a := a) (b := b) (c := c) hp hp' dx dy
        (by simp; grind only) (by intro z hz; have := all z hz; simp only [Finset.mem_insert,Finset.mem_singleton] at this ⊢; grind only)
        (by omega) (by omega) (by omega) (by omega) (by omega) ea eb ec
    · exact reject_xxxx G (a := a) (b := c) (c := b) hp hp' dx dy
        (by simp; grind only) (by intro z hz; have := all z hz; simp only [Finset.mem_insert,Finset.mem_singleton] at this ⊢; grind only)
        (by omega) (by omega) (by omega) (by omega) (by omega) ea ec eb
    · exact reject_xxxx G (a := b) (b := a) (c := c) hp hp' dx dy
        (by simp; grind only) (by intro z hz; have := all z hz; simp only [Finset.mem_insert,Finset.mem_singleton] at this ⊢; grind only)
        (by omega) (by omega) (by omega) (by omega) (by omega) eb ea ec
    · exact reject_xxxx G (a := b) (b := c) (c := a) hp hp' dx dy
        (by simp; grind only) (by intro z hz; have := all z hz; simp only [Finset.mem_insert,Finset.mem_singleton] at this ⊢; grind only)
        (by omega) (by omega) (by omega) (by omega) (by omega) eb ec ea
    · exact reject_xxxx G (a := c) (b := a) (c := b) hp hp' dx dy
        (by simp; grind only) (by intro z hz; have := all z hz; simp only [Finset.mem_insert,Finset.mem_singleton] at this ⊢; grind only)
        (by omega) (by omega) (by omega) (by omega) (by omega) ec ea eb
    · exact reject_xxxx G (a := c) (b := b) (c := a) hp hp' dx dy
        (by simp; grind only) (by intro z hz; have := all z hz; simp only [Finset.mem_insert,Finset.mem_singleton] at this ⊢; grind only)
        (by omega) (by omega) (by omega) (by omega) (by omega) ec eb ea
  · obtain ⟨ia,ha,ka,ea⟩ := Ha
    obtain ⟨ib,hb,kb,eb⟩ := Hb
    obtain ⟨ic,hc,kc,ec⟩ := Hc
    have nab : ia ≠ ib := by intro h; rw [h,eb] at ea; grind only
    have order : (ia < ib) ∨ (ib < ia) := by omega
    rcases order with h0|h1
    · exact reject_xxxy G (a := a) (b := b) (c := c) hp hp' dx dy
        (by simp; grind only) (by intro z hz; have := all z hz; simp only [Finset.mem_insert,Finset.mem_singleton] at this ⊢; grind only)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ea eb ec
    · exact reject_xxxy G (a := b) (b := a) (c := c) hp hp' dx dy
        (by simp; grind only) (by intro z hz; have := all z hz; simp only [Finset.mem_insert,Finset.mem_singleton] at this ⊢; grind only)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) eb ea ec
  · obtain ⟨ia,ha,ka,ea⟩ := Ha
    obtain ⟨ib,hb,kb,eb⟩ := Hb
    obtain ⟨ic,hc,kc,ec⟩ := Hc
    have nac : ia ≠ ic := by intro h; rw [h,ec] at ea; grind only
    have order : (ia < ic) ∨ (ic < ia) := by omega
    rcases order with h0|h1
    · exact reject_xxxy G (a := a) (b := c) (c := b) hp hp' dx dy
        (by simp; grind only) (by intro z hz; have := all z hz; simp only [Finset.mem_insert,Finset.mem_singleton] at this ⊢; grind only)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ea ec eb
    · exact reject_xxxy G (a := c) (b := a) (c := b) hp hp' dx dy
        (by simp; grind only) (by intro z hz; have := all z hz; simp only [Finset.mem_insert,Finset.mem_singleton] at this ⊢; grind only)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ec ea eb
  · obtain ⟨ia,ha,ka,ea⟩ := Ha
    obtain ⟨ib,hb,kb,eb⟩ := Hb
    obtain ⟨ic,hc,kc,ec⟩ := Hc
    have nbc : ib ≠ ic := by intro h; rw [h,ec] at eb; grind only
    have order : (ib < ic) ∨ (ic < ib) := by omega
    rcases order with h0|h1
    · exact reject_xxyy G (a := a) (b := b) (c := c) hp hp' dx dy
        (by simp; grind only) (by intro z hz; have := all z hz; simp only [Finset.mem_insert,Finset.mem_singleton] at this ⊢; grind only)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ea eb ec
    · exact reject_xxyy G (a := a) (b := c) (c := b) hp hp' dx dy
        (by simp; grind only) (by intro z hz; have := all z hz; simp only [Finset.mem_insert,Finset.mem_singleton] at this ⊢; grind only)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ea ec eb
  · obtain ⟨ia,ha,ka,ea⟩ := Ha
    obtain ⟨ib,hb,kb,eb⟩ := Hb
    obtain ⟨ic,hc,kc,ec⟩ := Hc
    have nbc : ib ≠ ic := by intro h; rw [h,ec] at eb; grind only
    have order : (ib < ic) ∨ (ic < ib) := by omega
    rcases order with h0|h1
    · exact reject_xxxy G (a := b) (b := c) (c := a) hp hp' dx dy
        (by simp; grind only) (by intro z hz; have := all z hz; simp only [Finset.mem_insert,Finset.mem_singleton] at this ⊢; grind only)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) eb ec ea
    · exact reject_xxxy G (a := c) (b := b) (c := a) hp hp' dx dy
        (by simp; grind only) (by intro z hz; have := all z hz; simp only [Finset.mem_insert,Finset.mem_singleton] at this ⊢; grind only)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ec eb ea
  · obtain ⟨ia,ha,ka,ea⟩ := Ha
    obtain ⟨ib,hb,kb,eb⟩ := Hb
    obtain ⟨ic,hc,kc,ec⟩ := Hc
    have nac : ia ≠ ic := by intro h; rw [h,ec] at ea; grind only
    have order : (ia < ic) ∨ (ic < ia) := by omega
    rcases order with h0|h1
    · exact reject_xxyy G (a := b) (b := a) (c := c) hp hp' dx dy
        (by simp; grind only) (by intro z hz; have := all z hz; simp only [Finset.mem_insert,Finset.mem_singleton] at this ⊢; grind only)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) eb ea ec
    · exact reject_xxyy G (a := b) (b := c) (c := a) hp hp' dx dy
        (by simp; grind only) (by intro z hz; have := all z hz; simp only [Finset.mem_insert,Finset.mem_singleton] at this ⊢; grind only)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) eb ec ea
  · obtain ⟨ia,ha,ka,ea⟩ := Ha
    obtain ⟨ib,hb,kb,eb⟩ := Hb
    obtain ⟨ic,hc,kc,ec⟩ := Hc
    have nab : ia ≠ ib := by intro h; rw [h,eb] at ea; grind only
    have order : (ia < ib) ∨ (ib < ia) := by omega
    rcases order with h0|h1
    · exact reject_xxyy G (a := c) (b := a) (c := b) hp hp' dx dy
        (by simp; grind only) (by intro z hz; have := all z hz; simp only [Finset.mem_insert,Finset.mem_singleton] at this ⊢; grind only)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ec ea eb
    · exact reject_xxyy G (a := c) (b := b) (c := a) hp hp' dx dy
        (by simp; grind only) (by intro z hz; have := all z hz; simp only [Finset.mem_insert,Finset.mem_singleton] at this ⊢; grind only)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ec eb ea
  · obtain ⟨ia,ha,ka,ea⟩ := Ha
    obtain ⟨ib,hb,kb,eb⟩ := Hb
    obtain ⟨ic,hc,kc,ec⟩ := Hc
    have nab : ia ≠ ib := by intro h; rw [h,eb] at ea; grind only
    have nac : ia ≠ ic := by intro h; rw [h,ec] at ea; grind only
    have nbc : ib ≠ ic := by intro h; rw [h,ec] at eb; grind only
    have order : (ia < ib ∧ ib < ic) ∨ (ia < ic ∧ ic < ib) ∨ (ib < ia ∧ ia < ic) ∨ (ib < ic ∧ ic < ia) ∨ (ic < ia ∧ ia < ib) ∨ (ic < ib ∧ ib < ia) := by omega
    rcases order with h0|h1|h2|h3|h4|h5
    · exact reject_xyyy G (a := a) (b := b) (c := c) hp hp' dx dy
        (by simp; grind only) (by intro z hz; have := all z hz; simp only [Finset.mem_insert,Finset.mem_singleton] at this ⊢; grind only)
        (by omega) (by omega) (by omega) (by omega) (by omega) ea eb ec
    · exact reject_xyyy G (a := a) (b := c) (c := b) hp hp' dx dy
        (by simp; grind only) (by intro z hz; have := all z hz; simp only [Finset.mem_insert,Finset.mem_singleton] at this ⊢; grind only)
        (by omega) (by omega) (by omega) (by omega) (by omega) ea ec eb
    · exact reject_xyyy G (a := b) (b := a) (c := c) hp hp' dx dy
        (by simp; grind only) (by intro z hz; have := all z hz; simp only [Finset.mem_insert,Finset.mem_singleton] at this ⊢; grind only)
        (by omega) (by omega) (by omega) (by omega) (by omega) eb ea ec
    · exact reject_xyyy G (a := b) (b := c) (c := a) hp hp' dx dy
        (by simp; grind only) (by intro z hz; have := all z hz; simp only [Finset.mem_insert,Finset.mem_singleton] at this ⊢; grind only)
        (by omega) (by omega) (by omega) (by omega) (by omega) eb ec ea
    · exact reject_xyyy G (a := c) (b := a) (c := b) hp hp' dx dy
        (by simp; grind only) (by intro z hz; have := all z hz; simp only [Finset.mem_insert,Finset.mem_singleton] at this ⊢; grind only)
        (by omega) (by omega) (by omega) (by omega) (by omega) ec ea eb
    · exact reject_xyyy G (a := c) (b := b) (c := a) hp hp' dx dy
        (by simp; grind only) (by intro z hz; have := all z hz; simp only [Finset.mem_insert,Finset.mem_singleton] at this ⊢; grind only)
        (by omega) (by omega) (by omega) (by omega) (by omega) ec eb ea

end Slit

end Conjectures.ArxivProblems.TriangularMinusOneAux
