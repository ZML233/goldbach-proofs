import Conjectures.ArxivProblems.TriangularMinusOne.ExcessThreeConnected

/-! ### ExcessThreeBranch -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

namespace Slit

variable {T : DartTri D V} {C : Finset D} {a b c d : D}
    {L M N : List D} {l m n : List ℕ}

def Out (T : DartTri D V) (C : Finset D) (a : D) (L : List D) : Prop :=
  ∀ e ∈ C, T.vert e = T.head a → e = T.twin a ∨ e ∈ L

def Branch (T : DartTri D V) (C : Finset D) (a : D) (L : List D) (l : List ℕ) : Prop :=
  ∃ P, Trace T C a (T.twin a) P l ∧ (P ++ [T.twin a]).Perm (both T L)

lemma Branch.step {z : D} {k : ℕ} {P : List D}
    (h : Branch T C a L l) (turn : Turn T C (T.twin a) b k)
    (tail : Trace T C b z P m) :
    ∃ Q, Trace T C a z Q (l ++ (k::m)) ∧ Q.Perm (both T L ++ P) := by
  obtain ⟨R,r,s⟩ := h
  refine ⟨_,r.append (.cons turn tail),?_⟩
  simpa only [List.append_assoc,List.singleton_append] using s.append_right P

lemma Branch.finish {k : ℕ} {P : List D}
    (h : Turn T C a b k) (tail : Trace T C b (T.twin a) P l) (perm : P.Perm (both T L)) :
    Branch T C a (a::L) (k::l) := by
  refine ⟨_,.cons h tail,?_⟩
  have E : (P ++ [T.twin a]).Perm (T.twin a :: P) := by
    simpa using (List.perm_middle : (P ++ [T.twin a]).Perm (T.twin a :: (P ++ [])))
  exact List.Perm.cons _ (E.trans (List.Perm.cons _ perm))

lemma Branch.leaf (G : PlaneTri D V) (out : Out G.T C a []) :
    Branch G.T C a [a] [G.deg (G.T.head a)] := by
  have t := at_leaf G (C := C) (a := a) rfl rfl (by simpa [Out] using out)
  exact ⟨_,.cons t (.nil _),List.Perm.refl _⟩

lemma Branch.one (G : PlaneTri D V) {i : ℕ} (out : Out G.T C a [b])
    (i0 : 0 < i) (im : i < G.deg (G.T.head a))
    (e : G.T.rotVInv^[i] (G.T.twin a) = b) (hb : Branch G.T C b L l) :
    Branch G.T C a (a::L) (i::(l ++ [G.deg (G.T.head a)-i])) := by
  obtain ⟨t,u⟩ := at_two G (C := C) (a := a) rfl i0 im e (by simpa [Out] using out)
  obtain ⟨P,p,h⟩ := hb.step u (.nil _)
  exact Branch.finish t p (by simpa using h)

lemma Branch.two (G : PlaneTri D V) {i j : ℕ} (out : Out G.T C a [b,c])
    (i0 : 0 < i) (ij : i < j) (jm : j < G.deg (G.T.head a))
    (e : G.T.rotVInv^[i] (G.T.twin a) = b) (f : G.T.rotVInv^[j] (G.T.twin a) = c)
    (hb : Branch G.T C b L l) (hc : Branch G.T C c M m) :
    Branch G.T C a (a::(L ++ M)) (i::(l ++ (j-i)::(m ++ [G.deg (G.T.head a)-j]))) := by
  obtain ⟨t,u,v⟩ := at_three G (C := C) (a := G.T.twin a)
    (show G.T.vert (G.T.twin a) = G.T.head a from rfl) i0 ij jm e f (by simpa [Out] using out)
  rw [G.T.twin_invol] at t
  obtain ⟨P,p,h⟩ := hc.step v (.nil _)
  obtain ⟨Q,q,k⟩ := hb.step u p
  apply Branch.finish t q
  simpa only [both,List.flatMap_append,List.append_nil] using k.trans (List.Perm.append_left _ h)

lemma Branch.three (G : PlaneTri D V) {i j k : ℕ} (out : Out G.T C a [b,c,d])
    (i0 : 0 < i) (ij : i < j) (jk : j < k) (km : k < G.deg (G.T.head a))
    (e : G.T.rotVInv^[i] (G.T.twin a) = b) (f : G.T.rotVInv^[j] (G.T.twin a) = c)
    (g : G.T.rotVInv^[k] (G.T.twin a) = d)
    (hb : Branch G.T C b L l) (hc : Branch G.T C c M m) (hd : Branch G.T C d N n) :
    Branch G.T C a (a::(L ++ (M ++ N)))
      (i::(l ++ (j-i)::(m ++ (k-j)::(n ++ [G.deg (G.T.head a)-k])))) := by
  obtain ⟨t,u,v,w⟩ := at_four G (C := C) (a := G.T.twin a)
    (show G.T.vert (G.T.twin a) = G.T.head a from rfl) i0 ij jk km e f g (by simpa [Out] using out)
  rw [G.T.twin_invol] at t
  obtain ⟨P,p,h⟩ := hd.step w (.nil _)
  obtain ⟨Q,q,s⟩ := hc.step v p
  obtain ⟨R,r,o⟩ := hb.step u q
  apply Branch.finish t r
  simpa only [both,List.flatMap_append,List.append_nil] using
    o.trans (List.Perm.append_left _ (s.trans (List.Perm.append_left _ h)))

end Slit

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeBranchRing -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

namespace Slit

variable {T : DartTri D V} {C : Finset D} {S : Finset V}

def pick {α : Type*} (j : Seven) (A : List α) (i : Seven) := if i = j then A else []

lemma pick_all {α : Type*} (j : Seven) (A : List α) : run7 (pick j A) = A := by
  fin_cases j <;> simp [run7_eq,pick]

lemma perm_run {α : Type*} (U W : Seven → List α) :
    (run7 fun i => U i ++ W i).Perm (run7 U ++ run7 W) := by
  unfold run7
  induction List.finRange 7 with
  | nil => simp
  | cons i L ih =>
    simp only [List.flatMap_cons]
    have sw : ∀ a b c d : List α, ((a ++ b) ++ (c ++ d)).Perm ((a ++ c) ++ (b ++ d)) := by
      intro a b c d
      rw [List.append_assoc,List.append_assoc a c,← List.append_assoc b,← List.append_assoc c]
      exact List.Perm.append_left _ (List.perm_append_comm.append_right _)
    exact (List.Perm.append_left _ ih).trans (sw _ _ _ _)

def limbs (f : Seven → D) (j : Seven) (A B : List D) (i : Seven) :=
  f i :: (pick 0 A i ++ pick j B i)

lemma limbs_perm (f : Seven → D) (j : Seven) (A B : List D) :
    (run7 (limbs f j A B)).Perm ((A ++ B) ++ (List.finRange 7).map f) := by
  have h := perm_run (fun i => [f i]) (fun i => pick 0 A i ++ pick j B i)
  have k := perm_run (pick 0 A) (pick j B)
  rw [pick_all,pick_all] at k
  have e : run7 (fun i => [f i]) = (List.finRange 7).map f := by
    unfold run7
    induction List.finRange 7 <;> simp_all only [List.flatMap_nil,List.map_nil,List.flatMap_cons,List.map_cons,List.singleton_append]
  rw [e] at h
  exact h.trans ((List.Perm.append_left _ k).trans List.perm_append_comm)

lemma Branch.ring (G : HomotopyDiskPlane D V) (H : Tree G.T C S)
    (exc : ∀ v, G.deg v ≠ 6 → v ∈ S)
    (f : Seven → D) (rot : ∀ i, G.T.rotVInv (f i) = f (i+1))
    (L : Seven → List D) (steps : Seven → List ℕ) (M : List D)
    (perm : (run7 L).Perm M)
    (nod : (both G.T M).Nodup) (eq : (both G.T M).toFinset = C)
    (h : ∀ i, Branch G.T C (f i) (L i) (steps i)) :
    sweep (run7 fun i => steps i ++ [1]) 0 = ((0,0),-2) := by
  have turn : ∀ i, Turn G.T C (G.T.twin (f i)) (f (i+1)) 1 :=
    fun i => ⟨by decide,by rw [G.T.twin_invol]; exact rot i,fun j h k => by omega⟩
  choose P tr pp using fun i => (h i).step (turn i) (.nil _)
  have per : (run7 P).Perm (both G.T (run7 L)) := by
    unfold run7
    induction List.finRange 7 with
    | nil => simp [both]
    | cons i U ih =>
      simp only [List.flatMap_cons,both,List.flatMap_append]
      exact (show (P i).Perm (both G.T (L i)) by simpa using pp i).append ih
  have final : (run7 P).Perm (both G.T M) := per.trans (perm.flatMap_right _)
  refine contour G H exc (trace7 tr) (final.nodup_iff.mpr nod) ?_
  rw [← eq]; ext d; simp only [List.mem_toFinset,final.mem_iff]

end Slit

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeBranchTree -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

namespace Slit

variable {T : DartTri D V} {C : Finset D} {S : Finset V}

variable {L : List D}

lemma grow_layer (H : Tree T (both T L).toFinset S) (nod : (both T L).Nodup)
    (M : List D) (fresh : (M.map T.head).Nodup)
    (src : ∀ d ∈ M, T.vert d ∈ S) (off : ∀ d ∈ M, T.head d ∉ S) :
    Tree T (both T (M ++ L)).toFinset ((M.map T.head).toFinset ∪ S) ∧
    (both T (M ++ L)).Nodup := by
  simpa only [both,List.flatMap_append] using H.grow nod rfl M fresh src off

lemma layers (T : DartTri D V) (z : V) (L A M : List D)
    (root : ∀ d ∈ L, T.vert d = z)
    (second : ∀ d ∈ A, T.vert d ∈ L.map T.head)
    (third : ∀ d ∈ M, T.vert d ∈ A.map T.head)
    (nod : (z :: (M ++ (A ++ L)).map T.head).Nodup) :
    Tree T (both T (M ++ (A ++ L))).toFinset
      (insert z ((M ++ (A ++ L)).map T.head).toFinset) ∧
      (both T (M ++ (A ++ L))).Nodup := by
  simp only [List.map_append,List.nodup_cons,List.mem_append,List.nodup_append,not_or] at nod
  obtain ⟨⟨zm,za,zl⟩,nm,⟨na,nl,al⟩,md⟩ := nod
  have h : Tree T (both T []).toFinset {z} := by simpa [both] using Tree.root T z
  obtain ⟨h1,n1⟩ := grow_layer h (by simp [both]) L nl
    (fun d hd => by simp [root d hd])
    (fun d hd => by simpa using (show T.head d ≠ z from fun e => zl (List.mem_map.mpr ⟨d,hd,e⟩)))
  rw [List.append_nil] at h1 n1
  obtain ⟨h2,n2⟩ := grow_layer h1 n1 A na
    (fun d hd => Finset.mem_union_left _ (List.mem_toFinset.mpr (second d hd))) (by
      intro d hd
      have m := List.mem_map_of_mem (f := T.head) hd
      have n : T.head d ≠ z := fun e => za (e ▸ m)
      simp only [Finset.mem_union, List.mem_toFinset,Finset.mem_singleton]
      exact fun h => al _ m _ (h.resolve_right n) rfl)
  obtain ⟨h3,n3⟩ := grow_layer h2 n2 M nm
    (fun d hd => Finset.mem_union_left _ (List.mem_toFinset.mpr (third d hd))) (by
      intro d hd
      have m := List.mem_map_of_mem (f := T.head) hd
      have n : T.head d ≠ z := fun e => zm (e ▸ m)
      simp only [Finset.mem_union,List.mem_toFinset,Finset.mem_singleton,n,or_false]
      exact fun h => md _ m _ h rfl)
  refine ⟨?_,n3⟩
  have e : (M.map T.head).toFinset ∪ ((A.map T.head).toFinset ∪ ((L.map T.head).toFinset ∪ {z})) =
      insert z ((M ++ (A ++ L)).map T.head).toFinset := by
    ext; simp [or_assoc,or_comm]
  rw [← e]; exact h3

lemma out_of_nodup (T : DartTri D V) (L : List D) (nd : (L.map T.head).Nodup)
    {d : D} (hd : d ∈ L) (M : List D)
    (out : ∀ e ∈ L, T.vert e = T.head d → e ∈ M) :
    Out T (both T L).toFinset d M := by
  intro e he ve
  rcases both_mem.mp (List.mem_toFinset.mp he) with h|h
  · exact .inr (out e h ve)
  · have eq : T.twin e = d := List.inj_on_of_nodup_map nd h hd
      (by unfold DartTri.head; rw [T.twin_invol]; exact ve)
    left; rw [← eq,T.twin_invol]

end Slit

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeBranchTips -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

namespace Slit

def ray (T : DartTri D V) (u : D) (i : Seven) := T.rotVInv^[i.val] (T.twin u)

def endSteps : List Seven → List ℕ
  | [] => [7]
  | [a] => [a.val,5,7-a.val]
  | [a,b] => [a.val,5,b.val-a.val,5,7-b.val]
  | [a,b,c] => [a.val,5,b.val-a.val,5,c.val-b.val,5,7-c.val]
  | _ => []

def ordered : List Seven → Bool
  | [] => true
  | [a] => decide (0 < a.val)
  | [a,b] => decide (0 < a.val ∧ a < b)
  | [a,b,c] => decide (0 < a.val ∧ a < b ∧ b < c)
  | _ => false

lemma Branch.tips (G : PlaneTri D V) {C : Finset D} {u : D} (L : List Seven)
    (good : ordered L)
    (deg : G.deg (G.T.head u) = 7)
    (out : Out G.T C u (L.map (ray G.T u)))
    (leaf : ∀ d ∈ L.map (ray G.T u), G.deg (G.T.head d) = 5 ∧ Out G.T C d []) :
    Branch G.T C u (u :: L.map (ray G.T u)) (endSteps L) := by
  have h : ∀ i ∈ L, Branch G.T C (ray G.T u i) [ray G.T u i] [5] := by
    intro i hi
    obtain ⟨d,e⟩ := leaf _ (List.mem_map_of_mem hi)
    rw [← d]; exact Branch.leaf G e
  rcases L with _|⟨a,_|⟨b,_|⟨c,_|⟨d,L⟩⟩⟩⟩
  · simpa [endSteps,deg] using Branch.leaf G out
  · simp only [ordered,decide_eq_true_eq] at good
    have K := Branch.one G out good (by omega) rfl (h a (by simp))
    rw [deg] at K; exact K
  · simp only [ordered,decide_eq_true_eq] at good
    have K := Branch.two G out good.1 good.2 (by omega) rfl rfl (h a (by simp)) (h b (by simp))
    rw [deg] at K; exact K
  · simp only [ordered,decide_eq_true_eq] at good
    have K := Branch.three G out good.1 good.2.1 good.2.2 (by omega) rfl rfl rfl
      (h a (by simp)) (h b (by simp)) (h c (by simp))
    rw [deg] at K; exact K
  · simp [ordered] at good

def joint (j : Seven) (l r : ℕ) (X Y : List Seven) (deg : Seven → ℕ) (i : Seven) : List ℕ :=
  if i = 0 then
    if i = j then l :: (endSteps X ++ (r-l) :: (endSteps Y ++ [deg i-r]))
    else l :: (endSteps X ++ [deg i-l])
  else if i = j then r :: (endSteps Y ++ [deg i-r])
  else [deg i]

lemma Branch.join (G : PlaneTri D V) {C : Finset D} {u v : D} {X Y : List Seven}
    {f : Seven → D} {j : Seven} {l r : ℕ}
    (hu : Branch G.T C u (u :: X.map (ray G.T u)) (endSteps X))
    (hv : Branch G.T C v (v :: Y.map (ray G.T v)) (endSteps Y))
    (el : G.T.rotVInv^[l] (G.T.twin (f 0)) = u)
    (er : G.T.rotVInv^[r] (G.T.twin (f j)) = v)
    (ll : 0 < l) (rr : 0 < r) (lm : l < G.deg (G.T.head (f 0)))
    (rm : r < G.deg (G.T.head (f j))) (lr : j = 0 → l < r)
    (i : Seven)
    (out : Out G.T C (f i) (pick 0 [u] i ++ pick j [v] i)) :
    Branch G.T C (f i)
      (limbs f j (u :: X.map (ray G.T u)) (v :: Y.map (ray G.T v)) i)
      (joint j l r X Y (fun k => G.deg (G.T.head (f k))) i) := by
  by_cases h : i = 0
  · subst i
    by_cases k : 0 = j
    · subst j; simp [pick] at out
      simpa [limbs,pick,joint] using Branch.two G out ll (lr rfl) rm el er hu hv
    simp [pick,k] at out
    simpa [limbs,pick,joint,k] using Branch.one G out ll lm el hu
  by_cases k : i = j
  · subst i; simp [pick,h] at out
    simpa [limbs,pick,joint,h] using Branch.one G out rr rm er hv
  simp [pick,h,k] at out
  simpa [limbs,pick,joint,h,k] using Branch.leaf G out

end Slit

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeBranchOuter -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

namespace Slit

set_option maxHeartbeats 1800000 in
lemma outer (G : HomotopyDiskPlane D V)
    {f : Seven → D} {j : Seven} {l r : ℕ} {z : V} {u v : D}
    (src : ∀ i, G.T.vert (f i) = z)
    (rot : ∀ i, G.T.rotVInv (f i) = f (i+1))
    (inj : Function.Injective fun i => G.T.head (f i))
    (el : G.T.rotVInv^[l] (G.T.twin (f 0)) = u)
    (er : G.T.rotVInv^[r] (G.T.twin (f j)) = v)
    (ll : 0 < l) (rr : 0 < r) (lm : l < G.deg (G.T.head (f 0)))
    (rm : r < G.deg (G.T.head (f j))) (lr : j = 0 → l < r)
    (du : G.deg (G.T.head u) = 7) (dv : G.deg (G.T.head v) = 7)
    (X Y : List Seven) (ox : ordered X) (oy : ordered Y)
    (leaves : ∀ d ∈ X.map (ray G.T u) ++ Y.map (ray G.T v), G.deg (G.T.head d) = 5)
    (nod : (z :: ((X.map (ray G.T u) ++ Y.map (ray G.T v)) ++
        ([u,v] ++ (List.finRange 7).map f)).map G.T.head).Nodup)
    (exc : ∀ a, G.deg a ≠ 6 → a ∈ z :: ((X.map (ray G.T u) ++ Y.map (ray G.T v)) ++
        ([u,v] ++ (List.finRange 7).map f)).map G.T.head) :
    sweep (run7 fun i => joint j l r X Y (fun k => G.deg (G.T.head (f k))) i ++ [1]) 0 =
      ((0,0),-2) := by
  let L := (List.finRange 7).map f
  let A := X.map (ray G.T u)
  let B := Y.map (ray G.T v)
  let M := (A ++ B) ++ ([u,v] ++ L)
  let C := (both G.T M).toFinset
  have su : G.T.vert u = G.T.head (f 0) := by rw [← el,vert_rotVInv_iter]; rfl
  have sv : G.T.vert v = G.T.head (f j) := by rw [← er,vert_rotVInv_iter]; rfl
  have sa : ∀ d ∈ A, G.T.vert d = G.T.head u := by
    intro d h; obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    unfold ray; rw [vert_rotVInv_iter]; rfl
  have sb : ∀ d ∈ B, G.T.vert d = G.T.head v := by
    intro d h; obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    unfold ray; rw [vert_rotVInv_iter]; rfl
  have sl : ∀ d ∈ L, G.T.vert d = z := by
    intro d h; obtain ⟨i,_,rfl⟩ := List.mem_map.mp h; exact src i
  have mem : ∀ i, f i ∈ L := fun i => List.mem_map.mpr ⟨i,by simp,rfl⟩
  obtain ⟨H,N⟩ := layers G.T z L [u,v] (A ++ B) sl (by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro d (rfl|rfl)
    · rw [su]; exact List.mem_map_of_mem (mem 0)
    · rw [sv]; exact List.mem_map_of_mem (mem j)) (by
    intro d h; rcases List.mem_append.mp h with h|h
    · simp [sa _ h]
    · simp [sb _ h]) nod
  have n := List.nodup_cons.mp nod
  have nz : ∀ d ∈ M, G.T.head d ≠ z := fun d hd h => n.1 (List.mem_map.mpr ⟨d,hd,h⟩)
  have nu : u ∈ M := by simp [M]
  have nv : v ∈ M := by simp [M]
  have nf : ∀ i, f i ∈ M := fun i => by simp [M,mem i]
  have off : ∀ i, G.T.head (f i) ≠ G.T.head u ∧ G.T.head (f i) ≠ G.T.head v := by
    have nd := nod
    change (z :: M.map G.T.head).Nodup at nd
    simp only [M,List.map_append,List.map_cons,List.map_nil,List.nodup_cons,List.nodup_append] at nd
    intro i
    have h := List.mem_map_of_mem (f := G.T.head) (mem i)
    exact ⟨fun e => nd.2.2.1.2.2 _ (by simp) _ h e.symm,
      fun e => nd.2.2.1.2.2 _ (by simp) _ h e.symm⟩
  have uv : G.T.head u ≠ G.T.head v := by
    have nd := nod
    change (z :: M.map G.T.head).Nodup at nd
    simp only [M,List.map_append,List.map_cons,List.map_nil,List.nodup_cons,List.nodup_append] at nd
    simpa using nd.2.2.1.1.1
  have outs : ∀ d ∈ M, ∀ P : List D, (G.T.head u = G.T.head d → ∀ t ∈ A, t ∈ P) →
      (G.T.head v = G.T.head d → ∀ t ∈ B, t ∈ P) →
      (G.T.head (f 0) = G.T.head d → u ∈ P) →
      (G.T.head (f j) = G.T.head d → v ∈ P) → Out G.T C d P := by
    intro d hd P ha hb hu hv
    apply out_of_nodup G.T M n.2 hd
    intro e he eq
    simp only [M,List.mem_append,List.mem_cons,List.not_mem_nil] at he
    rcases he with (h|h)|((rfl|rfl|h)|h)
    · exact ha ((sa e h).symm.trans eq) e h
    · exact hb ((sb e h).symm.trans eq) e h
    · exact hu (su.symm.trans eq)
    · exact hv (sv.symm.trans eq)
    · contradiction
    · exact (nz d hd (eq.symm.trans (sl _ h))).elim
  have outA : Out G.T C u A :=
    outs u nu A (fun _ _ h => h) (fun h => (uv h.symm).elim)
      (fun h => ((off 0).1 h).elim) (fun h => ((off j).1 h).elim)
  have outB : Out G.T C v B :=
    outs v nv B (fun h => (uv h).elim) (fun _ _ h => h)
      (fun h => ((off 0).2 h).elim) (fun h => ((off j).2 h).elim)
  have outL : ∀ d ∈ A ++ B, G.deg (G.T.head d) = 5 ∧ Out G.T C d [] := by
    intro d hd
    have h := leaves _ hd
    have nd := n.2
    change (M.map G.T.head).Nodup at nd
    rw [show M = (A ++ B) ++ ([u,v] ++ L) from rfl,List.map_append,List.nodup_append] at nd
    have miss : ∀ i, G.T.head (f i) ≠ G.T.head d := fun i e =>
      nd.2.2 _ (List.mem_map_of_mem hd) _ (List.mem_map_of_mem (List.mem_append_right _ (mem i))) e.symm
    exact ⟨h,outs d (List.mem_append_left _ hd) []
      (fun e => by rw [e] at du; omega) (fun e => by rw [e] at dv; omega)
      (fun e => (miss _ e).elim) (fun e => (miss _ e).elim)⟩
  have hu := Branch.tips G.toPlaneTri X ox du outA (fun d hd => outL d (List.mem_append_left _ hd))
  have hv := Branch.tips G.toPlaneTri Y oy dv outB (fun d hd => outL d (List.mem_append_right _ hd))
  have perm : (run7 (limbs f j (u :: A) (v :: B))).Perm M := by
    apply (limbs_perm f j (u :: A) (v :: B)).trans
    have h : ((u :: A) ++ (v :: B)).Perm ((A ++ B) ++ [u,v]) := by
      have h1 : (u :: A).Perm (A ++ [u]) := by
        symm; simp
      have h2 : (v :: B).Perm (B ++ [v]) := by
        symm; simp
      apply (h1.append h2).trans
      simp only [List.append_assoc,List.singleton_append]
      exact List.Perm.append_left _ List.perm_middle.symm
    simpa only [M,L,List.append_assoc] using h.append_right L
  refine Branch.ring G H ?_ f rot _ _ M perm N rfl ?_
  · intro a ha; simpa only [Finset.mem_insert,List.mem_toFinset,List.mem_cons] using exc _ ha
  · intro i
    apply Branch.join G.toPlaneTri hu hv el er ll rr lm rm lr
    apply outs _ (nf i)
    · intro h; exact ((off i).1 h.symm).elim
    · intro h; exact ((off i).2 h.symm).elim
    · intro h; rw [← inj h]; simp [pick]
    · intro h; rw [← inj h]; simp [pick]

end Slit

end Conjectures.ArxivProblems.TriangularMinusOneAux
