import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset

private lemma jySep (D : Finset ℕ) (W : Finset (Finset ℕ))
    (hn : ¬ ∃ m : ℕ → ℝ, (∀ x ∈ D, 0 < m x) ∧
      ∀ U ∈ W, 2 * (∑ x ∈ U, m x) = ∑ x ∈ D, m x) :
    ∃ c : Finset ℕ → ℝ, (∃ U ∈ W, c U ≠ 0) ∧
      ∀ x ∈ D, ∑ U ∈ W, (if x ∈ U then c U else -c U) ≤ 0 := by
  classical
  let L : ↥W → (ℕ → ℝ) →ₗ[ℝ] ℝ := fun U => {
    toFun := fun m => 2 * (∑ x ∈ U.val, m x) - ∑ x ∈ D, m x
    map_add' := by intros; simp only [Pi.add_apply, sum_add_distrib]; ring
    map_smul' := by
      intros
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, RingHom.id_apply]
      ring }
  let K := ⨅ U, (L U).ker
  let P := {m : ℕ → ℝ | ∀ x ∈ D, 0 < m x}
  have hp : Convex ℝ P := by
    rw [convex_iff_forall_pos]
    intro a ha b hb r s hr hs _ x hx
    exact add_pos (mul_pos hr (ha x hx)) (mul_pos hs (hb x hx))
  have ho : IsOpen P := by
    have he : P = ⋂ x ∈ D, {m : ℕ → ℝ | 0 < m x} := by ext; simp [P]
    rw [he]
    exact isOpen_biInter_finset fun x _ => isOpen_lt continuous_const (continuous_apply x)
  have hd : Disjoint P (K : Set (ℕ → ℝ)) := by
    apply Set.disjoint_left.mpr
    intro m hm hk
    apply hn
    refine ⟨m, hm, fun U hU => sub_eq_zero.mp ?_⟩
    exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hk ⟨U,hU⟩)
  obtain ⟨f, u, hneg, hker⟩ := geometric_hahn_banach_open hp ho K.convex hd
  have hu : u ≤ 0 := by simpa using hker 0 K.zero_mem
  have hvan : K ≤ f.toLinearMap.ker := by
    intro m hm
    change f m = 0
    by_contra hne
    have h := hker _ (K.smul_mem ((u - 1) / f m) hm)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at h
    linarith
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    (mem_span_of_iInf_ker_le_ker (L := L) hvan)
  let c := fun U => if h : U ∈ W then a ⟨U,h⟩ else 0
  have hrepr (m : ℕ → ℝ) :
      f m = ∑ U ∈ W, c U * (2 * (∑ x ∈ U, m x) - ∑ x ∈ D, m x) := by
    change f.toLinearMap m = _
    rw [← ha, LinearMap.sum_apply, ← sum_attach W]
    exact sum_congr rfl fun U _ => by simp [c, L]
  let v : ℕ → ℝ := fun _ => 1
  have hv := (hneg v (fun _ _ => one_pos)).trans_le hu
  refine ⟨c, ?_, ?_⟩
  · by_contra! h
    rw [hrepr, sum_eq_zero (fun U hU => by rw [h U hU, zero_mul])] at hv
    exact lt_irrefl _ hv
  intro x hx
  let e : ℕ → ℝ := fun y => if y = x then 1 else 0
  have hle : f e ≤ 0 := by
    by_contra! ht
    let r := -f v / f e
    have hr : 0 < r := div_pos (neg_pos.mpr hv) ht
    have hmem : v + r • e ∈ P := by
      intro y _
      change 0 < 1 + r * (if y = x then (1:ℝ) else 0)
      exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg hr.le (by split <;> simp))
    have hl := (hneg _ hmem).trans_le hu
    rw [map_add, map_smul, smul_eq_mul, show r * f e = -f v from
      div_mul_cancel₀ _ ht.ne', add_neg_cancel] at hl
    exact lt_irrefl _ hl
  rw [hrepr] at hle
  refine le_trans (le_of_eq (sum_congr rfl ?_)) hle
  intro U _
  by_cases h : x ∈ U <;> simp [e, h, hx, sum_ite_eq']; ring

private abbrev zApart (x : ℕ) (U : Finset ℕ) (y : ℕ) := x ∈ U ↔ y ∉ U

private def zInequality (x : ℕ) (A B U V : Finset ℕ)
    (a b u v : ℝ) (i : ℕ) : Prop :=
  (if i ∈ A then a else -a) + (if i ∈ B then b else -b) +
    (if zApart x U i then u else -u) + (if zApart x V i then v else -v) ≤ 0

private lemma zFourZero {x : ℕ} {A B U V D : Finset ℕ} {y z t o p : ℕ}
    (xa : x ∈ A) (xb : x ∈ B) (ya : y ∈ A) (yb : y ∉ B)
    (za : z ∉ A) (zb : z ∈ B) (ta : t ∉ A) (tb : t ∈ B)
    (oa : o ∉ A) (ob : o ∉ B) (pa : p ∉ A) (pb : p ∉ B)
    (yu : zApart x U y) (yv : zApart x V y)
    (zu : zApart x U z) (zv : ¬zApart x V z)
    (tu : ¬zApart x U t) (tv : zApart x V t)
    (hd : {x,y,z,t,o,p} ⊆ D)
    (a b u v : ℝ)
    (ou : (if zApart x U o then u else -u) = |u|)
    (pv : (if zApart x V p then v else -v) = |v|)
    (h : ∀ i ∈ D, zInequality x A B U V a b u v i) :
    a = 0 ∧ b = 0 ∧ u = 0 ∧ v = 0 := by
  have x0 := h x (hd (by simp))
  have y0 := h y (hd (by simp))
  have z0 := h z (hd (by simp))
  have t0 := h t (hd (by simp))
  have o0 := h o (hd (by simp))
  have p0 := h p (hd (by simp))
  have nots (R : Finset ℕ) : ¬zApart x R x := by unfold zApart; tauto
  simp only [zInequality,xa,xb,ya,yb,za,zb,ta,tb,oa,ob,pa,pb,ite_eq_left yu,ite_eq_left yv,
    ite_eq_left zu,zv,tu,ite_eq_left tv,
    ou,pv,nots,ite_true,ite_false] at x0 y0 z0 t0 o0 p0
  have lo : -|v| ≤ (if zApart x V o then v else -v) := by
    split
    · exact neg_le.mp (neg_le_abs _)
    · exact neg_le_neg (le_abs_self _)
  have lp : -|u| ≤ (if zApart x U p then u else -u) := by
    split
    · exact neg_le.mp (neg_le_abs _)
    · exact neg_le_neg (le_abs_self _)
  have ge : 0 ≤ a+b := by linarith only [lo,lp,o0,p0]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [x0,y0,z0,t0,ge]

private lemma zSign (x i : ℕ) (U : Finset ℕ) (a : ℝ) :
    (if i ∈ U then a else -a) =
    if zApart x U i then (if x ∈ U then -a else a) else -(if x ∈ U then -a else a) := by
  by_cases h : i ∈ U <;> by_cases g : x ∈ U <;> simp [zApart,h,g]

private lemma zNested {D O A B : Finset ℕ} {x y : ℕ} {P K : Finset (Finset ℕ)}
    (sub : P ⊆ D.powerset) (a : A ∈ P) (b : B ∈ P) (ab : A ≠ B)
    (xa : x ∈ A) (xb : x ∈ B) (meet : A ∩ B = {x}) (ya : y ∈ A.erase x)
    (dis : Disjoint P K)
    (hn : ¬ ∃ W ∈ (P ∪ K).powerset, W.card = 4 ∧ ∃ m : ℕ → ℝ, (∀ i ∈ D, 0 < m i) ∧
      ∀ U ∈ W, 2 * (∑ i ∈ U, m i) = ∑ i ∈ D, m i)
    (os : O = D \ P.biUnion id)
    (rich : ∀ U ∈ K, U ≠ ∅ → U ≠ D → (O ∩ U).Nonempty ∧ (O \ U).Nonempty)
    {U V : Finset ℕ} (hu : U ∈ K) (hv : V ∈ K)
    (yu : zApart x U y) (yv : zApart x V y)
    {z t : ℕ} (hz : z ∈ B.erase x) (ht : t ∈ B.erase x)
    (zu : zApart x U z) (zv : ¬zApart x V z)
    (tu : ¬zApart x U t) (tv : zApart x V t) : False := by
  classical
  have ne (I J : Finset ℕ) (hi : I ∈ P) (hj : J ∈ K) : I ≠ J := by
    rintro rfl
    exact Finset.disjoint_left.mp dis hi hj
  have au := ne A U a hu
  have av := ne A V a hv
  have bu := ne B U b hu
  have bv := ne B V b hv
  have uv : U ≠ V := by rintro rfl; exact zv zu
  let W := ({A,B,U,V} : Finset (Finset ℕ))
  have sw : W ⊆ P ∪ K := by
    simp [W,insert_subset_iff,a,b,hu,hv]
  have cw : W.card = 4 := by simp [W,ab,au,av,bu,bv,uv]
  obtain ⟨c,⟨T,hT,tc⟩,le⟩ := jySep D W (fun h => hn ⟨W,mem_powerset.mpr sw,cw,h⟩)
  have ad := mem_powerset.mp (sub a)
  have bd := mem_powerset.mp (sub b)
  obtain ⟨ny,yy⟩ := mem_erase.mp ya
  obtain ⟨nz,zz⟩ := mem_erase.mp hz
  obtain ⟨nt,tt⟩ := mem_erase.mp ht
  have outside (R : Finset ℕ) (hr : R ∈ K) (yr : zApart x R y) (v : ℝ) :
      ∃ i ∈ D, i ∉ A ∧ i ∉ B ∧ (if zApart x R i then v else -v) = |v| := by
    have h0 : R ≠ ∅ := by rintro rfl; simp [zApart] at yr
    have h1 : R ≠ D := by rintro rfl; simp [zApart,ad xa,ad yy] at yr
    obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := rich R hr h0 h1
    have no (i : ℕ) (hi : i ∈ O) : i ∈ D ∧ i ∉ A ∧ i ∉ B := by
      rw [os] at hi
      obtain ⟨hd,off⟩ := mem_sdiff.mp hi
      exact ⟨hd,fun h => off (mem_biUnion.mpr ⟨A,a,h⟩),fun h => off (mem_biUnion.mpr ⟨B,b,h⟩)⟩
    obtain ⟨po,pr⟩ := mem_inter.mp hp
    obtain ⟨qo,qr⟩ := mem_sdiff.mp hq
    by_cases xr : x ∈ R
    · by_cases h : 0 ≤ v
      · exact ⟨q,(no q qo).1,(no q qo).2.1,(no q qo).2.2,by simp [zApart,xr,qr,abs_of_nonneg h]⟩
      exact ⟨p,(no p po).1,(no p po).2.1,(no p po).2.2,by simp [zApart,xr,pr,abs_of_neg (lt_of_not_ge h)]⟩
    by_cases h : 0 ≤ v
    · exact ⟨p,(no p po).1,(no p po).2.1,(no p po).2.2,by simp [zApart,xr,pr,abs_of_nonneg h]⟩
    exact ⟨q,(no q qo).1,(no q qo).2.1,(no q qo).2.2,by simp [zApart,xr,qr,abs_of_neg (lt_of_not_ge h)]⟩
  obtain ⟨o,od,oa,ob,ou⟩ := outside U hu yu (if x ∈ U then -c U else c U)
  obtain ⟨p,pd,pa,pb,pv⟩ := outside V hv yv (if x ∈ V then -c V else c V)
  have notBoth {i : ℕ} (e : i ≠ x) (x1 : i ∈ A) (x2 : i ∈ B) : False :=
    e (mem_singleton.mp (show i ∈ ({x} : Finset ℕ) by rw [← meet]; exact mem_inter.mpr ⟨x1,x2⟩))
  have sd : ({x,y,z,t,o,p} : Finset ℕ) ⊆ D := by
    simp [insert_subset_iff,ad xa,ad yy,bd zz,bd tt,od,pd]
  have eq := zFourZero xa xb yy (notBoth ny yy) (fun h => notBoth nz h zz) zz
    (fun h => notBoth nt h tt) tt oa ob pa pb yu yv zu zv tu tv sd
    (c A) (c B) (if x ∈ U then -c U else c U) (if x ∈ V then -c V else c V) ou pv (by
      intro i hi
      have e := le i hi
      simp only [W,sum_insert,mem_insert,mem_singleton,ab,au,av,bu,bv,uv,or_self,not_false_eq_true,
        sum_singleton] at e
      rw [zSign x i U,zSign x i V] at e
      unfold zInequality
      simpa only [add_assoc] using e)
  simp only [W,mem_insert,mem_singleton] at hT
  obtain ⟨e1,e2,e3,e4⟩ := eq
  rcases hT with rfl | rfl | rfl | rfl
  · exact tc e1
  · exact tc e2
  · apply tc
    split at e3 <;> simpa using e3
  · apply tc
    split at e4 <;> simpa using e4
private lemma zCover {K : Finset (Finset ℕ)} {x : ℕ}
    (A : Finset ℕ) (non : A.Nonempty)
    (all : ∀ y ∈ A, ∃ U ∈ K, zApart x U y)
    (chain : ∀ U ∈ K, ∀ V ∈ K, ∀ y ∈ A, ∀ z ∈ A,
      zApart x U y → ¬zApart x V y → ¬zApart x U z → zApart x V z → False) :
    ∃ U ∈ K, ∀ y ∈ A, zApart x U y := by
  classical
  obtain ⟨y,hy⟩ := non
  obtain ⟨T,hT,_⟩ := all y hy
  let I := fun U => A.filter (zApart x U)
  obtain ⟨U,hu,maxU⟩ := exists_max_image K (fun U => (I U).card) ⟨T,hT⟩
  refine ⟨U,hu,?_⟩
  intro z hz
  by_contra off
  obtain ⟨V,hv,hzv⟩ := all z hz
  have sub : I U ⊆ I V := by
    intro i hi
    obtain ⟨ha,hit⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨ha,Classical.byContradiction fun bad => chain U hu V hv i ha z hz hit bad off hzv⟩
  have hit : z ∈ I U := by
    rw [eq_of_subset_of_card_le sub (maxU V hv)]
    exact mem_filter.mpr ⟨hz,hzv⟩
  exact off (mem_filter.mp hit).2
open scoped Classical

private abbrev fStar (G : Finset (Finset ℕ)) (x : ℕ) := G.filter fun A => x ∈ A
private abbrev fBall (G : Finset (Finset ℕ)) (x : ℕ) := (fStar G x).biUnion id
private def fNo (D : Finset ℕ) (H : Finset (Finset ℕ)) :=
  ¬ ∃ W ∈ H.powerset, W.card = 4 ∧ ∃ m : ℕ → ℝ, (∀ i ∈ D, 0 < m i) ∧
      ∀ U ∈ W, 2 * (∑ i ∈ U, m i) = ∑ i ∈ D, m i
private def fT (D : Finset ℕ) (H : Finset (Finset ℕ)) :=
  ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x ≠ y → x ≠ z → y ≠ z →
    2 ≤ (H.filter fun U => zApart x U y ∧ zApart x U z).card
private def fLinear (G : Finset (Finset ℕ)) :=
  ∀ U ∈ G, ∀ V ∈ G, U ≠ V → (U ∩ V).card ≤ 1
private def fExc (G : Finset (Finset ℕ)) (x : ℕ) :=
  ∃ U ∈ G, ∃ V ∈ G, U ≠ V ∧ x ∈ U ∧ x ∈ V ∧
    ∃ y ∈ U.erase x, ∃ z ∈ V.erase x, ∃ A ∈ G, y ∈ A ∧ z ∈ A

private def fRich (D : Finset ℕ) (G : Finset (Finset ℕ)) (x : ℕ) (U : Finset ℕ) :=
  U ≠ ∅ → U ≠ D →
    ((D \ fBall G x) ∩ U).Nonempty ∧ ((D \ fBall G x) \ U).Nonempty
private noncomputable def fBad (D : Finset ℕ) (G : Finset (Finset ℕ)) (U : Finset ℕ) :=
  D.filter fun x => ¬fRich D G x U
private noncomputable def fLoads (G : Finset (Finset ℕ)) (U : Finset ℕ) :=
  G.filter (fun A => (A ∩ U).Nonempty ∧ (A \ U).Nonempty)
private def fIso (x : ℕ) (A U : Finset ℕ) := ∀ y ∈ A.erase x, zApart x U y

private lemma fMeet {G : Finset (Finset ℕ)} {A B : Finset ℕ} {x : ℕ}
    (lin : fLinear G) (a : A ∈ fStar G x) (b : B ∈ fStar G x) (ab : A ≠ B) :
    A ∩ B = {x} := by
  obtain ⟨ha,xa⟩ := mem_filter.mp a
  obtain ⟨hb,xb⟩ := mem_filter.mp b
  exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨xa,xb⟩))
    (by simpa using lin A ha B hb ab)).symm

private lemma fMiss {A B : Finset ℕ} {x t : ℕ} (eq : A ∩ B = {x}) (ht : t ∈ A.erase x) :
    t ∉ B := by
  intro h
  have e := mem_inter.mpr ⟨(mem_erase.mp ht).2,h⟩
  rw [eq,mem_singleton] at e
  exact (mem_erase.mp ht).1 e

private lemma fThree {D A B C U : Finset ℕ} {x y z t : ℕ} {G K : Finset (Finset ℕ)}
    (hn : fNo D (G ∪ K)) (lin : fLinear G) (sub : G ⊆ D.powerset)
    (dis : Disjoint G K) (rich : fRich D G x U)
    (a : A ∈ fStar G x) (b : B ∈ fStar G x) (c : C ∈ fStar G x)
    (ab : A ≠ B) (ac : A ≠ C) (bc : B ≠ C) (u : U ∈ K)
    (hy : y ∈ A.erase x) (hz : z ∈ B.erase x) (ht : t ∈ C.erase x)
    (yu : zApart x U y) (zu : zApart x U z) (tu : zApart x U t) : False := by
  obtain ⟨ha,xa⟩ := mem_filter.mp a
  obtain ⟨hb,xb⟩ := mem_filter.mp b
  obtain ⟨hc,xc⟩ := mem_filter.mp c
  have ne (V : Finset ℕ) (hv : V ∈ G) : V ≠ U := by rintro rfl; exact Finset.disjoint_left.mp dis hv u
  have au := ne A ha
  have bu := ne B hb
  have cu := ne C hc
  let W := ({A,B,C,U} : Finset (Finset ℕ))
  have sw : W ⊆ G ∪ K := by simp [W,insert_subset_iff,ha,hb,hc,u]
  have cw : W.card = 4 := by simp [W,ab,ac,bc,au,bu,cu]
  obtain ⟨d,⟨T,hT,tc⟩,le⟩ := jySep D W (fun h => hn ⟨W,mem_powerset.mpr sw,cw,h⟩)
  let v := if x ∈ U then -d U else d U
  have score (i : ℕ) (hi : i ∈ D) :
      (if i ∈ A then d A else -d A) + (if i ∈ B then d B else -d B) +
      (if i ∈ C then d C else -d C) + (if zApart x U i then v else -v) ≤ 0 := by
    have e := le i hi
    simp only [W,sum_insert,mem_insert,mem_singleton,ab,ac,bc,au,bu,cu,or_self,not_false_eq_true,
      sum_singleton] at e
    rw [zSign x i U] at e
    simpa only [v,add_assoc] using e
  have ya := (mem_erase.mp hy).2
  have zb := (mem_erase.mp hz).2
  have tt := (mem_erase.mp ht).2
  have xd := mem_powerset.mp (sub ha) xa
  have yd := mem_powerset.mp (sub ha) ya
  have zd := mem_powerset.mp (sub hb) zb
  have td := mem_powerset.mp (sub hc) tt
  have h0 : U ≠ ∅ := by rintro rfl; simp [zApart] at yu
  have h1 : U ≠ D := by rintro rfl; simp [zApart,xd,yd] at yu
  obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := rich h0 h1
  have outer (i : ℕ) (hi : i ∈ D \ fBall G x) :
      -d A + -d B + -d C + (if zApart x U i then v else -v) ≤ 0 := by
    obtain ⟨di,off⟩ := mem_sdiff.mp hi
    have out (V : Finset ℕ) (h : V ∈ fStar G x) : i ∉ V :=
      fun e => off (mem_biUnion.mpr ⟨V,h,e⟩)
    simpa only [out A a,out B b,out C c,ite_false] using score i di
  have ep := outer p (mem_inter.mp hp).1
  have eq := outer q (mem_sdiff.mp hq).1
  have neg : d A + d B + d C ≥ 0 := by
    by_cases ux : x ∈ U <;>
      simp [zApart,ux,(mem_inter.mp hp).2,(mem_sdiff.mp hq).2] at ep eq <;> linarith only [ep,eq]
  have ex := score x xd
  have ey := score y yd
  have ez := score z zd
  have et := score t td
  have nn : ¬zApart x U x := by unfold zApart; tauto
  simp only [xa,xb,xc,nn,ite_true,ite_false] at ex
  simp only [ya,fMiss (fMeet lin a b ab) hy,fMiss (fMeet lin a c ac) hy,
    ite_eq_left yu,ite_true,ite_false] at ey
  simp only [zb,fMiss (fMeet lin b a ab.symm) hz,fMiss (fMeet lin b c bc) hz,
    ite_eq_left zu,ite_true,ite_false] at ez
  simp only [tt,fMiss (fMeet lin c a ac.symm) ht,fMiss (fMeet lin c b bc.symm) ht,
    ite_eq_left tu,ite_true,ite_false] at et
  have zero : d A = 0 ∧ d B = 0 ∧ d C = 0 ∧ v = 0 := by
    refine ⟨?_,?_,?_,?_⟩ <;> linarith only [ex,ey,ez,et,neg]
  obtain ⟨ea,eb,ec,ev⟩ := zero
  have eu : d U = 0 := by unfold v at ev; split at ev <;> simpa using ev
  simp only [W,mem_insert,mem_singleton] at hT
  rcases hT with rfl | rfl | rfl | rfl <;> exact tc (by assumption)

private lemma fTwice {D A : Finset ℕ} {x : ℕ} {G K : Finset (Finset ℕ)}
    (hn : fNo D (G ∪ K)) (test : fT D (G ∪ K))
    (lin : fLinear G) (sub : G ⊆ D.powerset)
    (sizes : ∀ B ∈ G, B.card = 2 ∨ B.card = 3)
    (dis : Disjoint G K) (rich : ∀ U ∈ K, fRich D G x U)
    (good : ¬fExc G x) (a : A ∈ fStar G x) (deg : 2 ≤ (fStar G x).card) (deg3 : (fStar G x).card ≤ 3) :
    2 ≤ (K.filter (fIso x A)).card := by
  have ha := (mem_filter.mp a).1
  have xa := (mem_filter.mp a).2
  have ad := mem_powerset.mp (sub ha)
  have xd := ad xa
  have non (R : Finset ℕ) (r : R ∈ fStar G x) : (R.erase x).Nonempty := by
    have h := sizes R (mem_filter.mp r).1
    exact card_pos.mp (by rw [card_erase_of_mem (mem_filter.mp r).2]; omega)
  have star : fStar G x ⊆ G := filter_subset _ _
  have no : fNo D (fStar G x ∪ K) := by
    rintro ⟨W,hW,cw,m⟩
    exact hn ⟨W,mem_powerset.mpr ((mem_powerset.mp hW).trans (union_subset_union star (Subset.refl K))),cw,m⟩
  have chosen (B : Finset ℕ) (b : B ∈ fStar G x) (ab : A ≠ B)
      (z : ℕ) (hz : z ∈ B.erase x) (L : Finset (Finset ℕ)) (ls : L ⊆ K)
      (possible : ∀ y ∈ A.erase x, ∃ U ∈ L, zApart x U z ∧ zApart x U y) :
      ∃ U ∈ L, zApart x U z ∧ fIso x A U := by
    let M := L.filter (fun U => zApart x U z)
    have cover (y : ℕ) (hy : y ∈ A.erase x) : ∃ U ∈ M, zApart x U y := by
      obtain ⟨U,hu,uz,uy⟩ := possible y hy
      exact ⟨U,mem_filter.mpr ⟨hu,uz⟩,uy⟩
    have nest (U : Finset ℕ) (hu : U ∈ M) (V : Finset ℕ) (hv : V ∈ M)
        (y : ℕ) (hy : y ∈ A.erase x) (t : ℕ) (ht : t ∈ A.erase x) :
        zApart x U y → ¬zApart x V y → ¬zApart x U t → zApart x V t → False := by
      obtain ⟨u,uy⟩ := mem_filter.mp hu
      obtain ⟨v,vy⟩ := mem_filter.mp hv
      exact zNested (star.trans sub) b a ab.symm (mem_filter.mp b).2 xa
        (fMeet lin b a ab.symm) hz (Disjoint.mono_left star dis) no rfl rich
        (ls u) (ls v) uy vy hy ht
    obtain ⟨U,hu,u⟩ := zCover _ (non A a) cover nest
    exact ⟨U,(mem_filter.mp hu).1,(mem_filter.mp hu).2,u⟩
  have hits (B : Finset ℕ) (b : B ∈ fStar G x) (ab : A ≠ B)
      (z : ℕ) (hz : z ∈ B.erase x) (y : ℕ) (hy : y ∈ A.erase x) :
      2 ≤ ((fStar G x \ {A,B}) ∪ K.filter (fun U => zApart x U z ∧ zApart x U y)).card := by
    have bd := mem_powerset.mp (sub (star b))
    have yne : z ≠ y := by rintro rfl; exact fMiss (fMeet lin a b ab) hy (mem_erase.mp hz).2
    refine (test x xd z (bd (mem_erase.mp hz).2) y (ad (mem_erase.mp hy).2)
      (mem_erase.mp hz).1.symm (mem_erase.mp hy).1.symm yne).trans (card_le_card ?_)
    intro U hU
    obtain ⟨u,uz,uy⟩ := mem_filter.mp hU
    rcases mem_union.mp u with u | u
    · have xu : x ∈ U := by
        by_contra nh
        exact good ⟨A,ha,B,star b,ab,xa,(mem_filter.mp b).2,y,hy,z,hz,U,u,
          not_not.mp (mt uy.mpr nh),not_not.mp (mt uz.mpr nh)⟩
      apply mem_union_left
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨u,xu⟩,?_⟩
      simp only [mem_insert,mem_singleton]
      rintro (rfl | rfl)
      · exact uy.mp xu (mem_erase.mp hy).2
      · exact uz.mp xu (mem_erase.mp hz).2
    exact mem_union_right _ (mem_filter.mpr ⟨u,uz,uy⟩)
  by_cases high : 2 < (fStar G x).card
  · have h : 1 < ((fStar G x).erase A).card := by rw [card_erase_of_mem a]; omega
    obtain ⟨B,hb,C,hc,bc⟩ := one_lt_card.mp h
    obtain ⟨ba,b⟩ := mem_erase.mp hb
    obtain ⟨ca,c⟩ := mem_erase.mp hc
    have exist (V : Finset ℕ) (v : V ∈ fStar G x) (av : A ≠ V) :
        ∃ U ∈ K, fIso x A U ∧ ∃ z ∈ V.erase x, zApart x U z := by
      obtain ⟨z,hz⟩ := non V v
      have p (y : ℕ) (hy : y ∈ A.erase x) : ∃ U ∈ K, zApart x U z ∧ zApart x U y := by
        have hlim : (fStar G x \ {A,V}).card ≤ 1 := by
          rw [card_sdiff_of_subset (by simp [insert_subset_iff,a,v] : ({A,V} : Finset (Finset ℕ)) ⊆ fStar G x)]
          rw [card_eq_two.mpr ⟨A,V,av,rfl⟩]
          omega
        have h := (hits V v av z hz y hy).trans (card_union_le _ _)
        have hpos : 0 < (K.filter (fun U => zApart x U z ∧ zApart x U y)).card := by omega
        obtain ⟨U,hu⟩ := card_pos.mp hpos
        exact ⟨U,mem_filter.mp hu⟩
      obtain ⟨U,u,uz,iso⟩ := chosen V v av z hz K Subset.rfl p
      exact ⟨U,u,iso,z,hz,uz⟩
    obtain ⟨U,u,iu,z,hz,zu⟩ := exist B b ba.symm
    obtain ⟨V,v,iv,t,ht,tv⟩ := exist C c ca.symm
    obtain ⟨y,hy⟩ := non A a
    refine one_lt_card.mpr ⟨U,mem_filter.mpr ⟨u,iu⟩,V,mem_filter.mpr ⟨v,iv⟩,?_⟩
    rintro rfl
    exact fThree hn lin sub dis (rich _ u) a b c ba.symm ca.symm bc u hy hz ht (iu y hy) zu tv
  have nz : 0 < ((fStar G x).erase A).card := by rw [card_erase_of_mem a]; omega
  obtain ⟨B,hb⟩ := card_pos.mp nz
  obtain ⟨ba,b⟩ := mem_erase.mp hb
  obtain ⟨z,hz⟩ := non B b
  have hK (y : ℕ) (hy : y ∈ A.erase x) :
      2 ≤ (K.filter (fun U => zApart x U z ∧ zApart x U y)).card := by
    have h := hits B b ba.symm z hz y hy
    have e : fStar G x = {A,B} :=
      (eq_of_subset_of_card_le (by simp [insert_subset_iff,a,b] : ({A,B} : Finset (Finset ℕ)) ⊆ fStar G x)
        (by rw [card_eq_two.mpr ⟨A,B,ba.symm,rfl⟩]; omega)).symm
    simpa [e] using h
  obtain ⟨U,u,_,iu⟩ := chosen B b ba.symm z hz K Subset.rfl (by
    intro y hy
    obtain ⟨V,hv⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (hK y hy))
    exact ⟨V,mem_filter.mp hv⟩)
  obtain ⟨V,hv,_,iv⟩ := chosen B b ba.symm z hz (K.erase U) (erase_subset _ _) (by
    intro y hy
    obtain ⟨V,hv,T,ht,ne⟩ := one_lt_card.mp (hK y hy)
    by_cases e : V = U
    · exact ⟨T,mem_erase.mpr ⟨(fun h => ne (e.trans h.symm)),(mem_filter.mp ht).1⟩,(mem_filter.mp ht).2⟩
    exact ⟨V,mem_erase.mpr ⟨e,(mem_filter.mp hv).1⟩,(mem_filter.mp hv).2⟩)
  exact one_lt_card.mpr ⟨V,mem_filter.mpr ⟨(mem_erase.mp hv).2,iv⟩,U,
    mem_filter.mpr ⟨u,iu⟩,(mem_erase.mp hv).1⟩

private lemma fCount {α β : Type} (A : Finset α) (B : Finset β)
    (p : α → β → Prop) [∀ x, DecidablePred (p x)]
    [∀ y, DecidablePred (fun x => p x y)] :
    (∑ x ∈ A, (B.filter fun y => p x y).card) =
      ∑ y ∈ B, (A.filter fun x => p x y).card := by
  have one (x : α) : (B.filter fun y => p x y).card = ∑ y ∈ B, if p x y then 1 else 0 := by
    rw [← sum_filter]; simp
  simp_rw [one]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [← sum_filter]
  simp

private lemma fHandshake (D : Finset ℕ) (G : Finset (Finset ℕ)) (sub : G ⊆ D.powerset) :
    (∑ x ∈ D, (fStar G x).card) = ∑ A ∈ G, A.card := by
  rw [fCount D G (fun x A => x ∈ A)]
  apply sum_congr rfl
  intro A ha
  have eq : D.filter (fun i => i ∈ A) = A := by
    ext i
    exact mem_filter.trans ⟨And.right,fun hi => ⟨mem_powerset.mp (sub ha) hi,hi⟩⟩
  rw [eq]

private lemma fBallSmall {D : Finset ℕ} {G : Finset (Finset ℕ)}
    (sizes : ∀ A ∈ G, A.card = 2 ∨ A.card = 3)
    (deg : ∀ x ∈ D, (fStar G x).card ≤ 3) (x : ℕ) (hx : x ∈ D) :
    (fBall G x).card ≤ 9 := by
  have h : (fBall G x).card ≤ ∑ _ ∈ fStar G x, 3 := by
    apply card_biUnion_le.trans
    apply sum_le_sum
    intro A ha
    change A.card ≤ 3
    have := sizes A (mem_filter.mp ha).1
    omega
  simp at h
  have := deg x hx
  omega

private lemma fFar {D : Finset ℕ} {G : Finset (Finset ℕ)}
    (nd : 169 ≤ D.card) (sub : G ⊆ D.powerset) (sizes : ∀ A ∈ G, A.card = 2 ∨ A.card = 3)
    (deg : ∀ x ∈ D, (fStar G x).card ≤ 3) (U : Finset ℕ) (us : U ⊆ D)
    (non : (fBad D G U).Nonempty) :
    (fBad D G U).card ≤ 9 ∧ (fLoads G U).card ≤ 27 := by
  have which (x : ℕ) (hx : x ∈ fBad D G U) :
      U ≠ ∅ ∧ U ≠ D ∧ (U ⊆ fBall G x ∨ D \ U ⊆ fBall G x) := by
    obtain ⟨xd,bad⟩ := mem_filter.mp hx
    have nu : U ≠ ∅ := fun he => bad (fun h _ => (h he).elim)
    have ud : U ≠ D := fun he => bad (fun _ h => (h he).elim)
    refine ⟨nu,ud,?_⟩
    by_contra! h
    obtain ⟨p,hp,np⟩ := not_subset.mp h.1
    obtain ⟨q,hq,nq⟩ := not_subset.mp h.2
    exact bad (fun _ _ => ⟨⟨p,mem_inter.mpr ⟨mem_sdiff.mpr ⟨us hp,np⟩,hp⟩⟩,
      ⟨q,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hq).1,nq⟩,(mem_sdiff.mp hq).2⟩⟩⟩)
  obtain ⟨x,hx⟩ := non
  have sx := fBallSmall sizes deg x (mem_filter.mp hx).1
  obtain ⟨nu,ud,pick⟩ := which x hx
  have diff : (D \ U).Nonempty := by
    apply card_pos.mp
    rw [card_sdiff_of_subset us]
    exact Nat.sub_pos_of_lt (lt_of_not_ge fun h => ud (eq_of_subset_of_card_le us h))
  have large : (D \ U).card + U.card = D.card := card_sdiff_add_card_eq_card us
  have common : ∃ L : Finset ℕ, L ⊆ D ∧ L.Nonempty ∧ L.card ≤ 9 ∧
      (∀ t ∈ fBad D G U, L ⊆ fBall G t) ∧
      (∀ A ∈ fLoads G U, ∃ i ∈ L, i ∈ A) := by
    rcases pick with l | l
    · have small := (card_le_card l).trans sx
      refine ⟨U,us,nonempty_iff_ne_empty.mpr nu,small,?_,?_⟩
      · intro t ht
        rcases (which t ht).2.2 with h | h
        · exact h
        have := (card_le_card h).trans (fBallSmall sizes deg t (mem_filter.mp ht).1)
        omega
      intro A ha
      obtain ⟨i,hi⟩ := (mem_filter.mp ha).2.1
      exact ⟨i,(mem_inter.mp hi).2,(mem_inter.mp hi).1⟩
    have small := (card_le_card l).trans sx
    refine ⟨D \ U,sdiff_subset,diff,small,?_,?_⟩
    · intro t ht
      rcases (which t ht).2.2 with h | h
      · have := (card_le_card h).trans (fBallSmall sizes deg t (mem_filter.mp ht).1)
        omega
      exact h
    intro A ha
    obtain ⟨i,hi⟩ := (mem_filter.mp ha).2.2
    obtain ⟨ai,ni⟩ := mem_sdiff.mp hi
    exact ⟨i,mem_sdiff.mpr ⟨mem_powerset.mp (sub (mem_filter.mp ha).1) ai,ni⟩,ai⟩
  obtain ⟨L,ls,⟨i,hi⟩,small,h1,h2⟩ := common
  constructor
  · apply le_trans _ (fBallSmall sizes deg i (ls hi))
    apply card_le_card
    intro t ht
    obtain ⟨A,ha,ai⟩ := mem_biUnion.mp (h1 t ht hi)
    exact mem_biUnion.mpr ⟨A,mem_filter.mpr ⟨(mem_filter.mp ha).1,ai⟩,(mem_filter.mp ha).2⟩
  have s : fLoads G U ⊆ L.biUnion (fStar G) := by
    intro A ha
    obtain ⟨x,hx,ax⟩ := h2 A ha
    exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨(mem_filter.mp ha).1,ax⟩⟩
  have c : (L.biUnion (fStar G)).card ≤ ∑ _ ∈ L, 3 :=
    card_biUnion_le.trans (sum_le_sum fun i h => deg i (ls h))
  simp at c
  exact (card_le_card s).trans (by omega)

private noncomputable def fComplete (D : Finset ℕ) (G : Finset (Finset ℕ)) :=
  D.filter fun x => (fStar G x).card = 3

private lemma fUpper {D U : Finset ℕ} {G K : Finset (Finset ℕ)}
    (nd : 169 ≤ D.card) (mg : D.card - 4 ≤ G.card)
    (hn : fNo D (G ∪ K)) (lin : fLinear G) (sub : G ⊆ D.powerset)
    (sizes : ∀ A ∈ G, A.card = 2 ∨ A.card = 3)
    (deg : ∀ x ∈ D, (fStar G x).card ≤ 3)
    (dis : Disjoint G K) (hu : U ∈ K) (us : U ⊆ D) :
    3 * (fLoads G U).card + 18 * (fBad D G U).card + (fComplete D G).card ≤ 3 * G.card := by
  by_cases non : (fBad D G U).Nonempty
  · obtain ⟨h,b⟩ := fFar nd sub sizes deg U us non
    have c : (fComplete D G).card ≤ D.card := card_filter_le _ _
    omega
  have bz : (fBad D G U).card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp non)
  have cover : fComplete D G ⊆ (G \ fLoads G U).biUnion id := by
    intro x hx
    obtain ⟨xd,dx⟩ := mem_filter.mp hx
    have rich : fRich D G x U := by
      by_contra h
      exact non ⟨x,mem_filter.mpr ⟨xd,h⟩⟩
    by_contra missing
    have hit (A : Finset ℕ) (ha : A ∈ fStar G x) : ∃ y ∈ A.erase x, zApart x U y := by
      obtain ⟨a,xa⟩ := mem_filter.mp ha
      have load : A ∈ fLoads G U := by
        by_contra off
        exact missing (mem_biUnion.mpr ⟨A,mem_sdiff.mpr ⟨a,off⟩,xa⟩)
      obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := (mem_filter.mp load).2
      by_cases h : x ∈ U
      · obtain ⟨qa,qu⟩ := mem_sdiff.mp hq
        exact ⟨q,mem_erase.mpr ⟨by rintro rfl; contradiction,qa⟩,iff_of_true h qu⟩
      obtain ⟨pa,pu⟩ := mem_inter.mp hp
      exact ⟨p,mem_erase.mpr ⟨by rintro rfl; contradiction,pa⟩,iff_of_false h (not_not.mpr pu)⟩
    obtain ⟨A,B,C,a,b,c,ab,ac,bc⟩ := two_lt_card_iff.mp (show 2 < (fStar G x).card by omega)
    obtain ⟨y,hy,yu⟩ := hit A a
    obtain ⟨z,hz,zu⟩ := hit B b
    obtain ⟨t,ht,tu⟩ := hit C c
    exact fThree hn lin sub dis rich a b c ab ac bc hu hy hz ht yu zu tu
  have lim : (fComplete D G).card ≤ ∑ _ ∈ G \ fLoads G U, 3 := by
    apply (card_le_card cover).trans
    apply card_biUnion_le.trans
    apply sum_le_sum
    intro A ha
    change A.card ≤ 3
    have := sizes A (mem_sdiff.mp ha).1
    omega
  have s : fLoads G U ⊆ G := filter_subset _ _
  have := card_le_card s
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset s] at lim
  omega

private noncomputable def fSafe (D : Finset ℕ) (G K : Finset (Finset ℕ)) :=
  D.filter fun x => 2 ≤ (fStar G x).card ∧ ¬ fExc G x ∧ ∀ U ∈ K, fRich D G x U

private lemma fRow {D A : Finset ℕ} {G K : Finset (Finset ℕ)}
    (hn : fNo D (G ∪ K)) (test : fT D (G ∪ K))
    (lin : fLinear G) (sub : G ⊆ D.powerset)
    (sizes : ∀ A ∈ G, A.card = 2 ∨ A.card = 3)
    (deg : ∀ x ∈ D, (fStar G x).card ≤ 3)
    (dis : Disjoint G K) (ha : A ∈ G) :
    2 * (fSafe D G K ∩ A).card ≤
      (K.filter fun U => A ∈ fLoads G U).card + (if A.card = 2 then 2 else 0) := by
  let S := fSafe D G K ∩ A
  let L := K.filter fun U => A ∈ fLoads G U
  have data (x : ℕ) (hx : x ∈ S) : 2 ≤ (K.filter (fIso x A)).card := by
    obtain ⟨hs,xa⟩ := mem_inter.mp hx
    obtain ⟨xd,d,e,r⟩ := mem_filter.mp hs
    exact fTwice hn test lin sub sizes dis r e (mem_filter.mpr ⟨ha,xa⟩) d (deg x xd)
  have hit (x : ℕ) (hx : x ∈ S) (U : Finset ℕ) (_u : U ∈ K) (iso : fIso x A U) :
      A ∈ fLoads G U := by
    have xa := (mem_inter.mp hx).2
    have h := sizes A ha
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (A.erase x).card by rw [card_erase_of_mem xa]; omega)
    have ya := (mem_erase.mp hy).2
    have e := iso y hy
    apply mem_filter.mpr
    by_cases xu : x ∈ U
    · exact ⟨ha,⟨x,mem_inter.mpr ⟨xa,xu⟩⟩,⟨y,mem_sdiff.mpr ⟨ya,e.mp xu⟩⟩⟩
    exact ⟨ha,⟨y,mem_inter.mpr ⟨ya,not_not.mp (mt e.mpr xu)⟩⟩,⟨x,mem_sdiff.mpr ⟨xa,xu⟩⟩⟩
  change 2 * S.card ≤ L.card + _
  have sa : S ⊆ A := inter_subset_right
  rcases sizes A ha with a | a
  · have lim := card_le_card sa
    rw [ite_eq_left a]
    by_cases h : S.Nonempty
    · obtain ⟨x,hx⟩ := h
      have sl : K.filter (fIso x A) ⊆ L := by
        intro U hu
        obtain ⟨u,iso⟩ := mem_filter.mp hu
        exact mem_filter.mpr ⟨u,hit x hx U u iso⟩
      have := (data x hx).trans (card_le_card sl)
      omega
    rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    omega
  have count : 2 * S.card ≤ ∑ U ∈ K, (S.filter (fun x => fIso x A U)).card := by
    rw [← fCount S K (fun x U => fIso x A U),mul_comm]
    simpa using (sum_le_sum data)
  have bd (U : Finset ℕ) (hu : U ∈ K) :
      (S.filter fun x => fIso x A U).card ≤ (if A ∈ fLoads G U then 1 else 0) := by
    by_cases e : A ∈ fLoads G U
    · rw [ite_eq_left e]
      by_contra! high
      obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp high
      obtain ⟨xs,ix⟩ := mem_filter.mp hx
      obtain ⟨ys,iy⟩ := mem_filter.mp hy
      obtain ⟨z,hz,nz⟩ := exists_mem_notMem_of_card_lt_card
        (show ({x,y} : Finset ℕ).card < A.card by simp [a,ne])
      simp only [mem_insert,mem_singleton,not_or] at nz
      have xy := ix y (mem_erase.mpr ⟨ne.symm,sa ys⟩)
      have xz := ix z (mem_erase.mpr ⟨nz.1,hz⟩)
      have yz := iy z (mem_erase.mpr ⟨nz.2,hz⟩)
      unfold zApart at xy xz yz
      tauto
    have no : S.filter (fun x => fIso x A U) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      exact e (hit x (mem_filter.mp hx).1 U hu (mem_filter.mp hx).2)
    simp [no]
  have h := count.trans (sum_le_sum bd)
  rw [← sum_filter] at h
  simpa [a,L] using h

private lemma fLower {D : Finset ℕ} {G K : Finset (Finset ℕ)}
    (hn : fNo D (G ∪ K)) (test : fT D (G ∪ K))
    (lin : fLinear G) (sub : G ⊆ D.powerset)
    (sizes : ∀ A ∈ G, A.card = 2 ∨ A.card = 3)
    (deg : ∀ x ∈ D, (fStar G x).card ≤ 3)
    (dis : Disjoint G K) (pairs : (G.filter fun A => A.card = 2).card ≤ 6) :
    2 * (∑ x ∈ fSafe D G K, (fStar G x).card) ≤ (∑ U ∈ K, (fLoads G U).card) + 12 := by
  have h := sum_le_sum (s := G)
    (fun A ha => fRow hn test lin sub sizes deg dis ha)
  rw [← mul_sum,sum_add_distrib,fCount G K (fun A U => A ∈ fLoads G U),← sum_filter] at h
  have eq (U : Finset ℕ) : G.filter (fun A => A ∈ fLoads G U) = fLoads G U := by
    ext A
    exact mem_filter.trans ⟨And.right,fun ha => ⟨(mem_filter.mp ha).1,ha⟩⟩
  simp_rw [eq] at h
  rw [fCount (fSafe D G K) G (fun x A => x ∈ A)]
  have inter (A : Finset ℕ) : (fSafe D G K).filter (fun x => x ∈ A) = fSafe D G K ∩ A := by
    ext; simp
  simp_rw [inter]
  rw [sum_const,smul_eq_mul] at h
  omega

private lemma fCells {D : Finset ℕ} {G : Finset (Finset ℕ)}
    (sub : G ⊆ D.powerset) (sizes : ∀ A ∈ G, A.card = 2 ∨ A.card = 3) :
    (∑ x ∈ D, (fStar G x).card) + (G.filter fun A => A.card = 2).card = 3 * G.card := by
  have h : (∑ A ∈ G, (A.card + if A.card = 2 then 1 else 0)) = ∑ _ ∈ G, 3 := by
    apply sum_congr rfl
    intro A ha
    rcases sizes A ha with a | a <;> simp [a]
  rw [sum_add_distrib, ← sum_filter] at h
  rw [fHandshake D G sub]
  simpa only [sum_const,smul_eq_mul,mul_one,mul_comm G.card] using h

private lemma fWeighted {D : Finset ℕ} {G K : Finset (Finset ℕ)}
    (ex : (D.filter (fExc G)).card ≤ 6) (deg : ∀ x ∈ D, (fStar G x).card ≤ 3) :
    (∑ x ∈ D, (fStar G x).card) ≤ 2 * D.card + (fComplete D G).card ∧
    2 * (∑ x ∈ D, (fStar G x).card) ≤
      (∑ x ∈ fSafe D G K, (fStar G x).card) + 2 * D.card + (fComplete D G).card +
      18 + 3 * (∑ U ∈ K, (fBad D G U).card) := by
  let J := (D.filter (fExc G)) ∪ K.biUnion (fBad D G)
  have bd : (D.filter fun i => i ∈ J).card ≤ 6 + ∑ U ∈ K, (fBad D G U).card := by
    have sub : (D.filter fun i => i ∈ J) ⊆ J := fun _ h => (mem_filter.mp h).2
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add ex card_biUnion_le))
  have ct : (∑ x ∈ D, if (fStar G x).card = 3 then 1 else 0) = (fComplete D G).card := by
    rw [← sum_filter]; simp [fComplete]
  have tw : (∑ _ ∈ D, 2) = 2 * D.card := by simp [mul_comm]
  constructor
  · have p (x : ℕ) (hx : x ∈ D) :
        (fStar G x).card ≤ 2 + (if (fStar G x).card = 3 then 1 else 0) := by
      have := deg x hx
      split <;> omega
    have h := sum_le_sum p
    rw [sum_add_distrib,tw,ct] at h
    exact h
  have p (x : ℕ) (hx : x ∈ D) :
      2 * (fStar G x).card ≤ (if x ∈ fSafe D G K then (fStar G x).card else 0) +
        2 + (if (fStar G x).card = 3 then 1 else 0) + 3 * (if x ∈ J then 1 else 0) := by
    have d := deg x hx
    by_cases h : x ∈ J
    · rw [ite_eq_left h]
      split_ifs <;> omega
    have ok (b : 2 ≤ (fStar G x).card) : x ∈ fSafe D G K := by
      refine mem_filter.mpr ⟨hx,b,fun e => h (mem_union_left _ (mem_filter.mpr ⟨hx,e⟩)),?_⟩
      intro U hu
      by_contra nr
      exact h (mem_union_right _ (mem_biUnion.mpr ⟨U,hu,mem_filter.mpr ⟨hx,nr⟩⟩))
    by_cases b : 2 ≤ (fStar G x).card
    · rw [ite_eq_left (ok b)]
      split_ifs <;> omega
    omega
  have s := sum_le_sum p
  have eq : (D.filter fun i => i ∈ fSafe D G K) = fSafe D G K := by
    ext i
    exact mem_filter.trans ⟨And.right,fun h => ⟨(mem_filter.mp h).1,h⟩⟩
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib, tw, ct, ← mul_sum,
    ← sum_filter, eq, ← sum_filter, sum_const, smul_eq_mul, mul_one] at s
  omega

private lemma fArithmetic (n m T C A B L : ℕ)
    (hn : 169 ≤ n) (hm : n - 4 ≤ m)
    (ht : 3 * m ≤ T + 6) (tc : T ≤ 2 * n + C)
    (wa : 2 * T ≤ A + 2 * n + C + 18 + 3 * B)
    (al : 2 * A ≤ L + 12) (ub : 3 * L + 18 * B ≤ 8 * (3 * m - C)) (cm : C ≤ 3 * m) :
    False := by omega

theorem Conjectures.TriangleLogSaving.Jz05 : (open scoped Classical in
let test3 := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x ≠ y → x ≠ z → y ≠ z →
    2 ≤ (H.filter fun U => (x ∈ U ↔ y ∉ U) ∧ (x ∈ U ↔ z ∉ U)).card
let noFour := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ¬ ∃ W ∈ H.powerset, W.card = 4 ∧ ∃ m : ℕ → ℝ, (∀ x ∈ D, 0 < m x) ∧
    ∀ U ∈ W, 2 * (∑ x ∈ U, m x) = ∑ x ∈ D, m x
∀ D : Finset ℕ, 169 ≤ D.card →
  ∀ F : Finset (Finset ℕ), F ⊆ D.powerset → F.card = D.card + 2 →
  (∀ U ∈ F, U.card = 2 ∨ U.card = 3) →
  (∀ x ∈ D, (F.filter fun U => x ∈ U).card = 3) →
  (∀ U ∈ F, ∀ V ∈ F, U ≠ V → (U ∩ V).card ≤ 1) →
  let exceptional := fun x : ℕ =>
    ∃ U ∈ F, ∃ V ∈ F, U ≠ V ∧ x ∈ U ∧ x ∈ V ∧
      ∃ y ∈ U.erase x, ∃ z ∈ V.erase x, ∃ A ∈ F, y ∈ A ∧ z ∈ A
  (D.filter exceptional).card ≤ 6 →
  ∀ H : Finset (Finset ℕ), H ⊆ D.powerset → H.card = D.card + 4 →
    D.card - 4 ≤ (H ∩ F).card → ¬ (test3 D H ∧ noFour D H)) := by
  classical
  intro test3 noFour D nd F fs cf sizes deg0 lin0 exc ex H hs ch big
  rintro ⟨tt,hn⟩
  let G := H ∩ F
  let K := H \ F
  change D.card - 4 ≤ G.card at big
  have gf : G ⊆ F := inter_subset_right
  have sub : G ⊆ D.powerset := gf.trans fs
  have dis : Disjoint G K := by
    apply Finset.disjoint_left.mpr
    exact fun _ h h' => (mem_sdiff.mp h').2 (gf h)
  have un : G ∪ K = H := by
    ext i
    simp only [G,K,mem_union,mem_inter,mem_sdiff]
    tauto
  have km : K.card ≤ 8 := by
    have h := card_union_of_disjoint dis
    rw [un,ch] at h
    omega
  have hn' : fNo D (G ∪ K) := by rw [un]; exact hn
  have tt' : fT D (G ∪ K) := by rw [un]; exact tt
  have lin : fLinear G := fun U u V v => lin0 U (gf u) V (gf v)
  have sz : ∀ A ∈ G, A.card = 2 ∨ A.card = 3 := fun A a => sizes A (gf a)
  have deg (x : ℕ) (hx : x ∈ D) : (fStar G x).card ≤ 3 := by
    rw [← deg0 x hx]
    exact card_le_card (filter_subset_filter _ gf)
  have xe : (D.filter (fExc G)).card ≤ 6 := by
    apply le_trans _ ex
    apply card_le_card
    intro x hx
    obtain ⟨xd,U,u,V,v,ne,xu,xv,y,hy,z,hz,A,a,ya,za⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨xd,U,gf u,V,gf v,ne,xu,xv,y,hy,z,hz,A,gf a,ya,za⟩
  have pairs : (G.filter fun A => A.card = 2).card ≤ 6 := by
    have h := fCells fs sizes
    have tot : (∑ x ∈ D, (fStar F x).card) = D.card * 3 :=
      (sum_congr rfl deg0).trans (by simp)
    rw [tot, cf] at h
    apply (card_le_card (filter_subset_filter (fun A => A.card = 2) gf)).trans
    omega
  have total := fCells sub sz
  have dl := fLower hn' tt' lin sub sz deg dis pairs
  obtain ⟨td,wa⟩ := fWeighted (K := K) xe deg
  have cm : (fComplete D G).card ≤ 3 * G.card := by
    have h : (fComplete D G).card ≤ D.card := card_filter_le _ _
    omega
  have up (U : Finset ℕ) (hu : U ∈ K) :
      3 * (fLoads G U).card + 18 * (fBad D G U).card ≤ 3 * G.card - (fComplete D G).card := by
    have := fUpper nd big hn' lin sub sz deg dis hu (mem_powerset.mp (hs (mem_sdiff.mp hu).1))
    omega
  have bound := sum_le_sum up
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, smul_eq_mul] at bound
  exact fArithmetic _ _ _ _ _ _ _ nd big (by omega) td wa dl
    (bound.trans (Nat.mul_le_mul_right _ km)) cm

