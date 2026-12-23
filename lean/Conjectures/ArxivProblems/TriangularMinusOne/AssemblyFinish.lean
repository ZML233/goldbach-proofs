import Conjectures.ArxivProblems.TriangularMinusOne.AssemblyWall

/-! ### AssemblyPlan -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical
noncomputable section

namespace Vacancy

variable {n m f : ℕ} [NeZero n] [NeZero m] {s : Shape n}

abbrev Slot (f : ℕ) := Fin f × Fin 3

def slots (f : ℕ) := (List.finRange f).flatMap fun i => [(i,(0:Fin 3)),(i,1),(i,2)]

structure Plan (s : Shape n) (m f : ℕ) where
  src : Slot f → Fin m
  rim : Fin n → Fin m
  side : Fin n → Slot f
  deg : Fin m → ℕ
  count : Fin m → ℕ
  row : Fin m → ℕ → Slot f
  tag : Slot f → Option ℤ

namespace Plan
variable (U : Plan s m f)
def dst (u : Slot f) := U.src (u.1,u.2+1)
def apex (u : Slot f) := U.src (u.1,u.2+2)

structure Valid : Prop where
  distinct : ((slots f).map fun u => (U.src u,U.dst u)).Nodup
  unique : ∀ u v, U.src u = U.src v → U.dst u = U.dst v → u = v
  connect : ∀ x : Fin m, x.val ≠ 0 → ∃ u, (U.src u = x ∧ (U.dst u).val < x.val) ∨
    (U.dst u = x ∧ (U.src u).val < x.val)
  inject : ∀ i j, U.rim i = U.rim j → i = j
  size : ∀ x, 1 ≤ U.count x ∧ U.count x ≤ 8
  all : ∀ u, ∃ j : Fin 8, j.val < U.count (U.src u) ∧ U.row (U.src u) j.val = u
  rows : ∀ x, ∀ j : Fin 8, j.val < U.count x → U.src (U.row x j.val) = x ∧
    (j.val+1 < U.count x → U.apex (U.row x j.val) = U.dst (U.row x (j.val+1)))
  ends : ∀ i, let x := U.rim i
              U.deg x = U.count x + s.width i ∧
              U.row x 0 = U.side (i+1) ∧ U.dst (U.side i) = x ∧
              U.apex (U.row x (U.count x - 1)) = U.src (U.side i)
  full : ∀ x, (∀ i, U.rim i ≠ x) → U.deg x = U.count x
  limit : ∀ u, match U.tag u with | some z => -1 ≤ z | none => True

end Plan

variable {C : ContainerData} {P : PhysicalComplex C}


structure Fit (P : PhysicalComplex C) (U : Plan s m f) where
  v : Fin m → GluedVert C
  d : Fin f → GD P
  valid : U.Valid
  inj : Function.Injective v
  deg : ∀ i, (gluedPlaneTri P).deg (v i) = U.deg i
  cover : ∀ x, (gluedPlaneTri P).deg x ≠ 6 → ∃ i, v i = x
  faces : ∀ i, (gluedDartTri P).vert (d i) = v (U.src (i,0)) ∧
    (gluedDartTri P).head (d i) = v (U.src (i,1)) ∧
    (gluedPlaneTri P).oppLeft (d i) = v (U.src (i,2))

variable {U : Plan s m f}
namespace Fit
variable (H : Fit P U)

def L := (List.finRange f).map H.d

def arc (u : Slot f) : GD P := match u.2.val with
  | 0 => H.d u.1
  | 1 => (gluedDartTri P).nextF (H.d u.1)
  | _ => (gluedDartTri P).prevF (H.d u.1)

lemma tri (u : Slot f) :
    (gluedDartTri P).vert (H.arc u) = H.v (U.src u) ∧
    (gluedDartTri P).head (H.arc u) = H.v (U.dst u) ∧
    (gluedPlaneTri P).oppLeft (H.arc u) = H.v (U.apex u) := by
  obtain ⟨i,k⟩ := u
  obtain ⟨x,y,z⟩ := H.faces i
  let T := gluedDartTri P
  have t : T.head (T.nextF (H.d i)) = H.v (U.src (i,2)) := (nextSrc _ _).symm.trans z
  have a : T.head (T.prevF (H.d i)) = H.v (U.src (i,0)) := by rw [← nextSrc,T.nextF_prevF]; exact x
  fin_cases k
  · exact ⟨x,y,z⟩
  · exact ⟨(nextSrc _ _).trans y,t,(congrArg T.vert (T.prevF_nextF _)).trans x⟩
  · exact ⟨z,a,(congrArg T.vert (congrArg T.nextF (T.nextF_cube (H.d i)))).trans
      ((nextSrc _ _).trans y)⟩

lemma src (u : Slot f) : (gluedDartTri P).vert (H.arc u) = H.v (U.src u) := (H.tri u).1
lemma dst (u : Slot f) : (gluedDartTri P).head (H.arc u) = H.v (U.dst u) := (H.tri u).2.1
lemma tip (u : Slot f) : (gluedPlaneTri P).oppLeft (H.arc u) = H.v (U.apex u) := (H.tri u).2.2

end Fit

end Vacancy
end

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### AssemblyArcs -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical
noncomputable section

namespace Vacancy

variable {n m f : ℕ} [NeZero n] [NeZero m] {s : Shape n}
variable {C : ContainerData} {P : PhysicalComplex C}

variable {U : Plan s m f}
namespace Fit
variable (H : Fit P U)

lemma patch_eq : patch P H.L = (slots f).map H.arc := by
  unfold patch L slots
  rw [List.flatMap_map,List.map_flatMap]
  rfl

lemma mem (d : GD P) : d ∈ patch P H.L ↔ ∃ u, H.arc u = d := by
  rw [H.patch_eq,List.mem_map]
  refine ⟨fun ⟨u,_,e⟩ => ⟨u,e⟩,?_⟩
  rintro ⟨⟨i,j⟩,rfl⟩
  refine ⟨(i,j),List.mem_flatMap.mpr ⟨i,List.mem_finRange i,?_⟩,rfl⟩
  fin_cases j <;> simp

lemma inside (u : Slot f) : H.arc u ∈ patch P H.L := (H.mem _).mpr ⟨u,rfl⟩

lemma unique : Function.Injective H.arc := by
  intro u v h
  exact H.valid.unique u v (H.inj (by rw [← H.src,← H.src,h]))
    (H.inj (by rw [← H.dst,← H.dst,h]))

lemma nd : (patch P H.L).Nodup := by
  let g := Function.invFun H.v
  have iv : ∀ i, g (H.v i) = i := Function.leftInverse_invFun H.inj
  let key (d : GD P) := (g ((gluedDartTri P).vert d),g ((gluedDartTri P).head d))
  rw [H.patch_eq]
  apply List.Nodup.of_map key
  rw [List.map_map]
  have e : key ∘ H.arc = fun u => (U.src u,U.dst u) := by
    funext u; simp only [Function.comp_apply,key,H.src,H.dst,iv]
  rw [e]; exact H.valid.distinct

lemma turn {u v : Slot f} (x : U.src u = U.src v) (y : U.apex u = U.dst v) :
    (gluedDartTri P).rotV (H.arc u) = H.arc v := by
  apply (gluedPhysPlane P).no_parallel
  · change (gluedDartTri P).vert ((gluedDartTri P).rotV _) = (gluedDartTri P).vert _
    rw [DartTri.vert_rotV,H.src,H.src,x]
  · change (gluedDartTri P).head ((gluedDartTri P).rotV _) = (gluedDartTri P).head _
    rw [turnHead,H.dst,← y,← H.tip]; rfl

lemma across {u v : Slot f} (x : U.dst u = U.src v) (y : U.src u = U.dst v) :
    gluedTwin P (H.arc u) = H.arc v := by
  apply (gluedPhysPlane P).no_parallel
  · change (gluedDartTri P).head (H.arc u) = (gluedDartTri P).vert _
    rw [H.src,H.dst,x]
  · change (gluedDartTri P).head ((gluedDartTri P).twin _) = (gluedDartTri P).head _
    rw [flipHead,H.dst,H.src,y]

include H in
lemma cell (x : Fin m) (j : ℕ) (hj : j < U.count x) :
    U.src (U.row x j) = x ∧ (j+1 < U.count x → U.apex (U.row x j) = U.dst (U.row x (j+1))) :=
  H.valid.rows x ⟨j,by have := H.valid.size x; omega⟩ hj

lemma order (x : Fin m) (j : ℕ) (hj : j < U.count x) :
    (gluedDartTri P).rotV^[j] (H.arc (U.row x 0)) = H.arc (U.row x j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have t := H.cell x j (by omega)
    rw [Function.iterate_succ_apply',ih (by omega)]
    exact H.turn (t.1.trans (H.cell x _ hj).1.symm) (t.2 hj)

end Fit

end Vacancy
end

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### AssemblySectors -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical
noncomputable section

namespace Vacancy

variable {n m f : ℕ} [NeZero n] [NeZero m] {s : Shape n}
variable {C : ContainerData} {P : PhysicalComplex C}

variable {U : Plan s m f}
namespace Fit
variable (H : Fit P U)

def first (x : Fin m) := H.arc (U.row x 0)
def back (i : Fin n) := (gluedDartTri P).twin (H.arc (U.side i))

lemma source (x : Fin m) : (gluedDartTri P).vert (H.first x) = H.v x := by
  rw [first,H.src,(H.cell x 0 (H.valid.size x).1).1]

lemma base (i : Fin n) : (gluedDartTri P).vert (H.back i) = H.v (U.rim i) := by
  change (gluedDartTri P).head (H.arc (U.side i)) = _
  rw [H.dst,(H.valid.ends i).2.2.1]

lemma last (i : Fin n) :
    (gluedDartTri P).rotV^[U.count (U.rim i)] (H.first (U.rim i)) = H.back i := by
  let T := gluedDartTri P
  let x := U.rim i
  let j := U.count x - 1
  have m := H.valid.size x
  have e : U.count x = j + 1 := by unfold j; omega
  have l : j < U.count x := by omega
  change T.rotV^[U.count x] (H.first x) = _
  rw [e,Function.iterate_succ_apply',first,H.order x j l]
  apply (gluedPhysPlane P).no_parallel
  · change T.vert (T.rotV _) = T.vert _
    rw [T.vert_rotV,H.src,(H.cell _ _ l).1,H.base]
  · change T.head (T.rotV _) = T.head (T.twin _)
    rw [turnHead,flipHead,H.src]
    exact (H.tip _).trans (congrArg H.v (H.valid.ends i).2.2.2)

lemma close (i : Fin n) :
    (gluedDartTri P).rotV^[s.width i] (H.back i) = (gluedDartTri P).twin (H.back (i+1)) := by
  let T := gluedDartTri P
  have pow := (gluedPlaneTri P).rotV_pow_deg (H.first (U.rim i))
  change T.rotV^[(gluedPlaneTri P).deg (T.vert _)] _ = _ at pow
  rw [H.source,H.deg,(H.valid.ends i).1,Nat.add_comm,Function.iterate_add_apply,H.last] at pow
  rw [pow,first,(H.valid.ends i).2.1,back,T.twin_invol]

lemma locate (d : GD P) (hd : d ∈ patch P H.L) (x : Fin m)
    (hx : (gluedDartTri P).vert d = H.v x) :
    ∃ j < U.count x, (gluedDartTri P).rotV^[j] (H.first x) = d := by
  obtain ⟨u,rfl⟩ := (H.mem _).mp hd
  rw [H.src] at hx
  obtain rfl := H.inj hx
  obtain ⟨j,hj,e⟩ := H.valid.all u
  exact ⟨_,hj,(H.order _ _ hj).trans (congrArg H.arc e)⟩

lemma run (i : Fin n) (j : ℕ) (hj : j < s.width i) :
    (gluedDartTri P).rotV^[j] (H.back i) ∉ patch P H.L := by
  let T := gluedDartTri P
  intro h
  obtain ⟨k,hk,eq⟩ := H.locate _ h (U.rim i) (by rw [turnSrc,H.base])
  let x := U.rim i
  let a := H.first x
  let r := j + U.count x - k
  have E : T.rotV^[r] (T.rotV^[k] a) = T.rotV^[k] a := by
    rw [← Function.iterate_add_apply,show r+k = j+U.count x by unfold r; unfold x at *; omega,
      Function.iterate_add_apply]
    exact (congrArg (T.rotV^[j]) (H.last i)).trans eq.symm
  apply (gluedPlaneTri P).rotV_inj_lt _ r _ _ E
  · unfold r x; omega
  · change r < (gluedPlaneTri P).deg (T.vert (T.rotV^[k] a))
    rw [turnSrc,H.source,H.deg,(H.valid.ends i).1]
    unfold r x; omega

lemma sector (d : GD P) (hd : d ∉ patch P H.L) (x : Fin m)
    (hx : (gluedDartTri P).vert d = H.v x) :
    ∃ i j, j < s.width i ∧ d = (gluedDartTri P).rotV^[j] (H.back i) := by
  let T := gluedDartTri P
  obtain ⟨k,hk,e⟩ := (gluedPlaneTri P).rotV_trans (H.first x) d ((H.source x).trans hx.symm)
  change k < (gluedPlaneTri P).deg (T.vert (H.first x)) at hk
  rw [H.source,H.deg] at hk
  have k0 : U.count x ≤ k := by
    by_contra! h
    exact hd (((H.order x k h).symm.trans e) ▸ H.inside (U.row x k))
  by_cases r : ∃ i, U.rim i = x
  · obtain ⟨i,rfl⟩ := r
    rw [(H.valid.ends i).1] at hk
    refine ⟨i,k-U.count (U.rim i),by omega,?_⟩
    rw [← H.last,← Function.iterate_add_apply,Nat.sub_add_cancel k0]; exact e.symm
  push Not at r
  rw [H.valid.full x r] at hk
  omega

end Fit

end Vacancy
end

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### AssemblySpan -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical
noncomputable section

namespace Vacancy

variable {n m f : ℕ} [NeZero n] [NeZero m] {s : Shape n}
variable {C : ContainerData} {P : PhysicalComplex C}

variable {U : Plan s m f}
namespace Fit
variable (H : Fit P U)

def pref (k : ℕ) := (Finset.univ.filter (fun i : Fin m => i.val ≤ k)).image H.v

lemma in_pref (i : Fin m) (k : ℕ) : H.v i ∈ H.pref k ↔ i.val ≤ k := by
  simp [pref,H.inj.eq_iff]

lemma parent (i : Fin m) (h : i.val ≠ 0) :
    ∃ d : GD P, (gluedDartTri P).head d = H.v i ∧
      (gluedDartTri P).vert d ∈ H.pref (i.val-1) ∧
      (d ∈ patch P H.L ∨ (gluedDartTri P).twin d ∈ patch P H.L) := by
  obtain ⟨u,⟨e,l⟩|⟨e,l⟩⟩ := H.valid.connect i h
  · exact ⟨(gluedDartTri P).twin (H.arc u), by rw [flipHead,H.src,e],
      (show (gluedDartTri P).head (H.arc u) ∈ _ by rw [H.dst,H.in_pref]; omega),
      .inr (by rw [DartTri.twin_invol]; exact H.inside u)⟩
  exact ⟨H.arc u,by rw [H.dst,e],by rw [H.src,H.in_pref]; omega,.inl (H.inside u)⟩

lemma span (k : ℕ) (hk : k < m) :
    ∃ c, Slit.Tree (gluedDartTri P) c (H.pref k) ∧
      ∀ d ∈ c, d ∈ patch P H.L ∨ (gluedDartTri P).twin d ∈ patch P H.L := by
  induction k with
  | zero =>
    have e : H.pref 0 = {H.v 0} := by
      ext v; simp only [pref,Finset.mem_image,Finset.mem_filter,Finset.mem_singleton]
      constructor
      · rintro ⟨i,⟨_,h⟩,rfl⟩; rw [show i = 0 by apply Fin.ext; exact Nat.eq_zero_of_le_zero h]
      · rintro rfl; exact ⟨0,⟨Finset.mem_univ _,le_rfl⟩,rfl⟩
    rw [e]; exact ⟨_,Slit.Tree.root _ _,by simp⟩
  | succ k ih =>
    let i : Fin m := ⟨k+1,hk⟩
    obtain ⟨c,tr,good⟩ := ih (by omega)
    obtain ⟨d,hd,hx,he⟩ := H.parent i (by simp [i])
    have e : H.pref (k+1) = insert (H.v i) (H.pref k) := by
      ext v; rw [Finset.mem_insert]
      constructor
      · intro h; obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
        have := (Finset.mem_filter.mp hj).2
        by_cases t : j.val = k+1
        · exact .inl (congrArg H.v (Fin.ext t))
        · exact .inr ((H.in_pref j k).mpr (by omega))
      · rintro (rfl|h)
        · exact (H.in_pref i _).mpr le_rfl
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
        exact (H.in_pref j _).mpr (Nat.le.step (Finset.mem_filter.mp hj).2)
    rw [e]
    have hy : H.v i ∉ H.pref k := by rw [H.in_pref]; simp [i]
    refine ⟨_,tr.leaf rfl hd hx hy,?_⟩
    intro a ha
    simp only [Finset.mem_insert] at ha
    rcases ha with rfl|rfl|t
    · exact he
    · rw [DartTri.twin_invol]; exact he.symm
    exact good _ t

def S := Finset.univ.image H.v

def border : Border (gluedPlaneTri P) s where
  S := H.S
  J d := d ∉ patch P H.L
  b := H.back
  closed := fun d h => patch_out H.L h _ (.tail _ (.head _))
  contained := by
    intro d h
    obtain ⟨u,rfl⟩ := (H.mem d).mp (not_not.mp h)
    rw [show (gluedPlaneTri P).T = gluedDartTri P by rfl,H.src]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  cover := by
    intro x hx; obtain ⟨i,rfl⟩ := H.cover _ hx
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  cut := by
    obtain ⟨c,tr,h⟩ := H.span (m-1) (by have := NeZero.pos m; omega)
    have e : H.pref (m-1) = H.S := by
      unfold S pref; rw [Finset.filter_true_of_mem (by intro i _; omega)]
    rw [e] at tr
    exact ⟨c,tr,fun d hd => (h d hd).imp not_not.mpr not_not.mpr⟩
  rim := by
    intro i
    change (gluedDartTri P).vert (H.back i) ∈ H.S
    rw [H.base]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  first := by
    intro i; apply not_not.mpr
    change (gluedDartTri P).twin (H.back i) ∈ _
    rw [back,DartTri.twin_invol]; exact H.inside _
  run := H.run
  last := H.close
  sector := by
    intro d hd hx
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hx
    exact H.sector d hd i hi.symm

end Fit

end Vacancy
end

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### AssemblyTags -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical
noncomputable section

namespace Vacancy

variable {n m f : ℕ} [NeZero n] [NeZero m] {s : Shape n}
variable {C : ContainerData} {P : PhysicalComplex C}

variable {U : Plan s m f}

def assign (z : Option ℤ) : Option ℝ := z.map (fun x => (x : ℝ))

def Plan.routed (U : Plan s m f) :=
  ∀ u, (∃ i, U.side i = u) ∨ ∃ w, U.dst u = U.src w ∧ U.src u = U.dst w ∧
    ((U.tag u = none ∧ U.tag w = none) ∨ (U.tag u = some 0 ∧ U.tag w = some 0))

def charge (R : Grid s) (i : Fin n) : ℤ :=
  let p := (s.base i).1
  let d := (s.base i).2
  R.W p + R.W (latNbr p d) - 2 * R.W (latNbr p (d+1))

def Plan.accept (U : Plan s m f) (R : Grid s) :=
  ∀ i, match U.tag (U.side i) with
    | none => False
    | some t => charge R i ≤ 6 * (1+t)

namespace Fit
variable (H : Fit P U)

def tags (d : GD P) := if h : ∃ u, H.arc u = d then assign (U.tag h.choose) else none

lemma tag (u : Slot f) : H.tags (H.arc u) = assign (U.tag u) := by
  have e : ∃ v, H.arc v = H.arc u := ⟨_,rfl⟩
  rw [tags,dite_eq_left e,H.unique e.choose_spec]

lemma low (d : GD P) (hd : d ∈ patch P H.L) (t : ℝ) (e : H.tags d = some t) : -1 ≤ t := by
  obtain ⟨u,rfl⟩ := (H.mem d).mp hd
  rw [H.tag] at e
  have h := H.valid.limit u
  cases m : U.tag u with
  | none => rw [m] at e; cases e
  | some z =>
    rw [m] at h e
    have E : (z:ℝ) = t := Option.some.inj e
    rw [← E]; exact_mod_cast (show -1 ≤ z from h)

lemma paint (R : Grid s) : ∃ X : Chart H.border, ∃ a, Color X R a := by
  obtain ⟨X⟩ := chart_exists (gluedHomotopyDiskPlane P) H.border
  refine ⟨X,color_exists X R ?_⟩
  intro i j h
  change (gluedDartTri P).vert (H.back i) = (gluedDartTri P).vert (H.back j) at h
  rw [H.base,H.base] at h; exact H.valid.inject _ _ (H.inj h)

variable {X : Chart H.border} {R : Grid s} {a : GluedVert C → ℝ}

lemma boundary (A : Color X R a) (i : Fin n) :
    (gluedPlaneTri P).faceExpr a (H.back i) = (charge R i : ℝ) / 6 := by
  have E := A.neighbors (.inl (H.border.rim i)) (H.border.back i)
  rw [X.onRim] at E
  obtain ⟨_,u,_,v,_,w⟩ := E
  change (gluedPlaneTri P).faceExpr a (H.border.b i) = _
  rw [turnHead] at w
  rw [PlaneTri.faceExpr,PlaneTri.oppLeft,u,v,w]
  unfold shade charge; dsimp only; push_cast; ring

lemma side_ok (A : Color X R a) (ok : U.accept R) (i : Fin n) :
    compatible (H.tags (H.arc (U.side i)))
      (account H.L a H.tags (gluedTwin P (H.arc (U.side i)))) := by
  have out : H.back i ∉ patch P H.L := H.border.back i
  change compatible _ (account _ _ _ (H.back i))
  rw [H.tag,account,ite_eq_right out,outside,H.boundary A i]
  have h := ok i
  have l := H.valid.limit (U.side i)
  cases e : U.tag (U.side i) with
  | none => rw [e] at h; exact False.elim h
  | some t =>
    rw [e] at h l
    change 0 ≤ (t:ℝ) + (1 - max 0 ((charge R i:ℝ)/6))
    have lo : (-1:ℝ) ≤ t := by exact_mod_cast (show -1 ≤ t from l)
    have hi : (charge R i:ℝ) ≤ 6 * (1 + (t:ℝ)) := by
      exact_mod_cast (show charge R i ≤ 6 * (1+t) from h)
    rcases max_choice 0 ((charge R i:ℝ)/6) with z|z <;> rw [z] <;> linarith

lemma local_ok (A : Color X R a) (ok : U.accept R) (r : U.routed)
    (d : GD P) (hd : d ∈ patch P H.L) :
    compatible (H.tags d) (account H.L a H.tags (gluedTwin P d)) := by
  obtain ⟨u,rfl⟩ := (H.mem d).mp hd
  rcases r u with ⟨i,rfl⟩|⟨w,x,y,k⟩
  · exact H.side_ok A ok i
  rw [H.across x y,account,ite_eq_left (H.inside _),H.tag,H.tag]
  rcases k with ⟨p,q⟩|⟨p,q⟩ <;> simp [p,q,assign,compatible]

end Fit

end Vacancy
end

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### AssemblyFinish -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical
noncomputable section

namespace Vacancy

variable {n m f : ℕ} [NeZero n] [NeZero m] {s : Shape n}
variable {C : ContainerData} {P : PhysicalComplex C}

variable {U : Plan s m f}
namespace Fit
variable (H : Fit P U)

variable {X : Chart H.border} {R : Grid s} {a : GluedVert C → ℝ}

lemma weight (A : Color X R a) (i : Fin n) :
    a (H.v (U.rim i)) = shade R (s.base i).1 := by
  rw [← H.base]; exact A.rim i

lemma center (A : Color X R a) (x : Fin m) (h : ∀ i, U.rim i ≠ x) :
    a (H.v x) = 5/3 := by
  apply A.inner _ (Finset.mem_image_of_mem H.v (Finset.mem_univ _))
  intro d hd hj
  obtain ⟨i,j,_,rfl⟩ := H.sector d hj x hd
  change (gluedDartTri P).vert _ = _ at hd
  rw [turnSrc,H.base] at hd
  exact h i (H.inj hd)

lemma sum (a : GluedVert C → ℝ) :
    (gluedPlaneTri P).sigma a = ∑ i, a (H.v i) * ((U.deg i:ℝ) - 6) := by
  let G := gluedPlaneTri P
  rw [G.sigma_eq_sum_of_supp_sub a (Finset.subset_union_left (s₂ := H.S))]
  have h : (∑ v ∈ H.S, a v * (G.defc v:ℝ)) =
      ∑ v ∈ G.suppV ∪ H.S, a v * (G.defc v:ℝ) := by
    refine Finset.sum_subset Finset.subset_union_right ?_
    intro v _ hv
    have e : G.deg v = 6 := by
      by_contra t; obtain ⟨i,rfl⟩ := H.cover _ t
      exact hv (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    rw [PlaneTri.defc,e]; norm_num
  rw [← h,S,Finset.sum_image H.inj.injOn]
  apply Finset.sum_congr rfl
  intro i _
  rw [PlaneTri.defc,H.deg]; push_cast; rfl

lemma finish (A : Color X R a) (ok : U.accept R) (r : U.routed)
    (special : GluedVert C → Prop)
    (good : ∀ d, special ((gluedDartTri P).vert d) → safe P a d)
    (protect : ∀ u, ¬ special (H.v (U.src u)) →
      Shield C a (H.v (U.dst u)) (H.v (U.apex u)))
    (inside : 200 - 60 * (gluedPlaneTri P).sigma a ≤ (H.L.map (balance a (fee H.tags))).sum) :
    False := by
  refine complete a H.tags H.L H.nd ⟨wall A special good ?_,A.face,A.edge⟩ H.low
    (H.local_ok A ok r) inside
  intro d hd
  obtain ⟨u,rfl⟩ := (H.mem _).mp (not_not.mp hd)
  rw [H.src,H.dst,H.tip]; exact protect u

lemma allPhys (A : Color X R a) (ok : U.accept R) (r : U.routed)
    (phys : ∀ i, H.v i ∈ gluedPhysV C)
    (inside : 200 - 60 * (gluedPlaneTri P).sigma a ≤ (H.L.map (balance a (fee H.tags))).sum) :
    False :=
  H.finish A ok r (fun _ => False) (fun _ h => h.elim)
    (fun _ _ => shield_phys (phys _) (phys _)) inside

lemma real (phys : ∀ i, H.v i ∈ gluedPhysV C) (u : Slot f) : realD (H.arc u) := by
  apply (real_iff _).mpr
  exact glued_dart_is_phys_of_three_phys_verts P _
    (by rw [H.src]; exact phys _) (by rw [H.dst]; exact phys _) (by rw [H.tip]; exact phys _)

end Fit

end Vacancy
end

end Conjectures.ArxivProblems.TriangularMinusOneAux
