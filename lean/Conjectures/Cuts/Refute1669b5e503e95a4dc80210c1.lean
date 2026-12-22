import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

import Mathlib.Data.Nat.Bitwise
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


private abbrev Qt := Finset ℕ
private abbrev QF := Finset Qt
variable {D A B C U V W R L : Qt} {G F K : QF} {x y z t i j k n : ℕ}

private structure QCfg (D : Qt) (G K : QF) : Prop where
  hn : fNo D (G ∪ K)
  test : fT D (G ∪ K)
  lin : fLinear G
  sub : G ⊆ D.powerset
  sz : ∀ A ∈ G, A.card = 2 ∨ A.card = 3
  dg : ∀ x ∈ D, (fStar G x).card ≤ 3
  dis : Disjoint G K
  kc : K.card = 9
  ks : K ⊆ D.powerset

private def qJ (x : ℕ) (A B U : Qt) := fIso x A U ∧ fIso x B U
private lemma qJoint (h : QCfg D G K) (rich : ∀ U ∈ K, fRich D G x U)
    (good : ¬fExc G x) (a : A ∈ fStar G x) (b : B ∈ fStar G x) (ab : A ≠ B) :
    4 ≤ (fStar G x).card + (K.filter (qJ x A B)).card := by
  obtain ⟨hn,test,lin,sub,sizes,_,dis,_,_⟩ := h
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
  let I := K.filter (qJ x A B)
  have cd : (fStar G x \ {A,B}).card + 2 = (fStar G x).card := by
    have ss : ({A,B} : QF) ⊆ fStar G x := by simp [insert_subset_iff,a,b]
    have c := card_sdiff_add_card_eq_card ss
    rwa [card_eq_two.mpr ⟨A,B,ab,rfl⟩] at c
  by_contra low
  have all (z : ℕ) (hz : z ∈ B.erase x) :
      ∃ U ∈ K \ I, zApart x U z ∧ fIso x A U := by
    apply chosen B b ab z hz _ sdiff_subset
    intro y hy
    let S := K.filter (fun U => zApart x U z ∧ zApart x U y)
    have le := (hits B b ab z hz y hy).trans (card_union_le _ _)
    have l : I.card < S.card := by unfold S I;omega
    obtain ⟨U,u,n⟩ := exists_mem_notMem_of_card_lt_card l
    obtain ⟨hu,q⟩ := mem_filter.mp u
    exact ⟨U,mem_sdiff.mpr ⟨hu,n⟩,q⟩
  let M := (K \ I).filter (fIso x A)
  have cover (z : ℕ) (hz : z ∈ B.erase x) : ∃ U ∈ M, zApart x U z := by
    obtain ⟨U,u,q,r⟩ := all z hz
    exact ⟨U,mem_filter.mpr ⟨u,r⟩,q⟩
  obtain ⟨y,hy⟩ := non A a
  have nest (U : Qt) (hu : U ∈ M) (V : Qt) (hv : V ∈ M)
      (z : ℕ) (hz : z ∈ B.erase x) (w : ℕ) (hw : w ∈ B.erase x) :
      zApart x U z → ¬zApart x V z → ¬zApart x U w → zApart x V w → False := by
    obtain ⟨u,uy⟩ := mem_filter.mp hu
    obtain ⟨v,vy⟩ := mem_filter.mp hv
    exact zNested (star.trans sub) a b ab xa (mem_filter.mp b).2 (fMeet lin a b ab)
      hy (Disjoint.mono_left star dis) no rfl rich
      (mem_sdiff.mp u).1 (mem_sdiff.mp v).1 (uy y hy) (vy y hy) hz hw
  obtain ⟨U,q,r⟩ := zCover _ (non B b) cover nest
  obtain ⟨u,t⟩ := mem_filter.mp q
  exact (mem_sdiff.mp u).2 (mem_filter.mpr ⟨(mem_sdiff.mp u).1,t,r⟩)

private noncomputable def fSafe (D : Finset ℕ) (G K : Finset (Finset ℕ)) :=
  D.filter fun x => 2 ≤ (fStar G x).card ∧ ¬ fExc G x ∧ ∀ U ∈ K, fRich D G x U

private lemma qExists (h : QCfg D G K) (s : x ∈ fSafe D G K)
    (a : A ∈ fStar G x) (b : B ∈ fStar G x) (ab : A ≠ B) :
    ∃ U ∈ K, fIso x A U ∧ fIso x B U := by
  obtain ⟨xd,_,e,r⟩ := mem_filter.mp s
  have l := qJoint h r e a b ab
  have := h.dg x xd
  obtain ⟨U,u⟩ := card_pos.mp (show 0 < (K.filter (qJ x A B)).card by omega)
  exact ⟨U,mem_filter.mp u⟩
private lemma qDual (h : QCfg D G K) (s : x ∈ fSafe D G K)
    (a : A ∈ fStar G x) (b : B ∈ fStar G x) (c : C ∈ fStar G x)
    (ab : A ≠ B) (ac : A ≠ C) (bc : B ≠ C)
    (_u : U ∈ K) (v : V ∈ K) (_a1 : fIso x A U) (b1 : fIso x B U)
    (a2 : fIso x A V) (c2 : fIso x C V) :
    ¬(∀ j ∈ D, zApart x U j → zApart x V j) := by
  intro le
  have non (R : Qt) (r : R ∈ fStar G x) : (R.erase x).Nonempty := by
    have t := h.sz R (mem_filter.mp r).1
    exact card_pos.mp (by rw [card_erase_of_mem (mem_filter.mp r).2];omega)
  obtain ⟨i,hi⟩ := non A a
  obtain ⟨j,hj⟩ := non B b
  obtain ⟨k,hk⟩ := non C c
  exact fThree h.hn h.lin h.sub h.dis ((mem_filter.mp s).2.2.2 _ v)
    a b c ab ac bc v hi hj hk (a2 _ hi)
    (le j (mem_powerset.mp (h.sub (mem_filter.mp b).1) (mem_erase.mp hj).2) (b1 j hj)) (c2 _ hk)

private lemma qTwice (h : QCfg D G K) (s : x ∈ fSafe D G K) (a : A ∈ fStar G x) :
    2 ≤ (K.filter (fIso x A)).card := by
  obtain ⟨xd,d,e,r⟩ := mem_filter.mp s
  by_cases high : 2 < (fStar G x).card
  · have t : 1 < ((fStar G x).erase A).card := by rw [card_erase_of_mem a];omega
    obtain ⟨B,hb,C,hc,bc⟩ := one_lt_card.mp t
    obtain ⟨ba,b⟩ := mem_erase.mp hb
    obtain ⟨ca,c⟩ := mem_erase.mp hc
    obtain ⟨U,u,i,j⟩ := qExists h s a b ba.symm
    obtain ⟨V,v,k,l⟩ := qExists h s a c ca.symm
    refine one_lt_card.mpr ⟨U,mem_filter.mpr ⟨u,i⟩,V,mem_filter.mpr ⟨v,k⟩,?_⟩
    intro eq
    subst V
    exact qDual h s a b c ba.symm ca.symm bc u v i j k l (fun _ _ h => h)
  obtain ⟨B,hb⟩ := card_pos.mp (show 0 < ((fStar G x).erase A).card by
    rw [card_erase_of_mem a];omega)
  obtain ⟨ba,b⟩ := mem_erase.mp hb
  have r := qJoint h r e a b ba.symm
  exact le_trans (by omega : 2 ≤ (K.filter (qJ x A B)).card)
    (card_le_card (fun _ t => mem_filter.mpr ⟨(mem_filter.mp t).1,(mem_filter.mp t).2.1⟩))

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


private lemma qRow (h : QCfg D G K) (ha : A ∈ G) :
    (2 * (fSafe D G K ∩ A).card ≤
      (K.filter fun U => A ∈ fLoads G U).card + (if A.card = 2 then 2 else 0)) ∧
    (A.card = 3 → (∑ x ∈ fSafe D G K ∩ A, (K.filter (fIso x A)).card) ≤
      (K.filter fun U => A ∈ fLoads G U).card) := by
  have sizes := h.sz
  let S := fSafe D G K ∩ A
  let L := K.filter fun U => A ∈ fLoads G U
  have data (x : ℕ) (hx : x ∈ S) : 2 ≤ (K.filter (fIso x A)).card := by
    obtain ⟨hs,xa⟩ := mem_inter.mp hx
    exact qTwice h hs (mem_filter.mpr ⟨ha,xa⟩)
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

  change (2 * S.card ≤ L.card + (if A.card = 2 then 2 else 0)) ∧
    (A.card = 3 → (∑ x ∈ S, (K.filter (fIso x A)).card) ≤ L.card)
  have sa : S ⊆ A := inter_subset_right
  rcases sizes A ha with a | a
  · refine ⟨?_,by omega⟩
    have lim := card_le_card sa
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
  have t := sum_le_sum bd
  rw [← sum_filter] at t
  refine ⟨by simpa [a,L] using count.trans t,fun _ => ?_⟩
  rw [fCount S K (fun x U => fIso x A U)]
  simpa [L] using t

private def qPerfect (D : Qt) (G K : QF) (x : ℕ) :=
  (fStar G x).card = 3 ∧ ∀ A ∈ fStar G x, A.card = 3 ∧ A ⊆ fSafe D G K
private def qStrong (D : Qt) (G K : QF) (A : Qt) :=
  ∀ x ∈ A, qPerfect D G K x
private noncomputable def qAt (G : QF) (x : ℕ) (U : Qt) :=
  (fStar G x).filter fun A => A ∈ fLoads G U

private lemma qAtI (a : A ∈ fStar G x) :
    A ∈ qAt G x U ↔ ∃ i ∈ A.erase x, zApart x U i := by
  obtain ⟨ag,xa⟩ := mem_filter.mp a
  constructor
  · intro h
    obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := (mem_filter.mp (mem_filter.mp h).2).2
    by_cases s : x ∈ U
    · obtain ⟨qa,qu⟩ := mem_sdiff.mp hq
      exact ⟨q,mem_erase.mpr ⟨by rintro rfl; contradiction,qa⟩,iff_of_true s qu⟩
    obtain ⟨pa,pu⟩ := mem_inter.mp hp
    exact ⟨p,mem_erase.mpr ⟨by rintro rfl; contradiction,pa⟩,iff_of_false s (not_not.mpr pu)⟩
  rintro ⟨j,hj,jx⟩
  have ja := (mem_erase.mp hj).2
  apply mem_filter.mpr
  refine ⟨a,mem_filter.mpr ⟨ag,?_⟩⟩
  by_cases s : x ∈ U
  · exact ⟨⟨x,mem_inter.mpr ⟨xa,s⟩⟩,⟨j,mem_sdiff.mpr ⟨ja,jx.mp s⟩⟩⟩
  exact ⟨⟨j,mem_inter.mpr ⟨ja,not_not.mp (mt jx.mpr s)⟩⟩,⟨x,mem_sdiff.mpr ⟨xa,s⟩⟩⟩

private lemma qSat (h : QCfg D G K) (p : qPerfect D G K x) :
    (∀ U ∈ K, (qAt G x U).card = 2) ∧
    ∀ A ∈ fStar G x, ∀ y ∈ A, (K.filter (fIso y A)).card = 2 := by
  let f := fun A => (K.filter fun U => A ∈ fLoads G U).card
  have lo (A : Qt) (a : A ∈ fStar G x) : 6 ≤ f A := by
    obtain ⟨c,s⟩ := p.2 A a
    have q := (qRow h (mem_filter.mp a).1).1
    rw [inter_eq_right.mpr s,c] at q
    exact q
  have hi (U : Qt) (u : U ∈ K) : (qAt G x U).card ≤ 2 := by
    by_contra! high
    obtain ⟨A,B,C,aa,bb,cc,ab,ac,bc⟩ := two_lt_card_iff.mp high
    have a := (mem_filter.mp aa).1
    have b := (mem_filter.mp bb).1
    have c := (mem_filter.mp cc).1
    have s := (p.2 _ a).2 (mem_filter.mp a).2
    obtain ⟨y,hy,ty⟩ := (qAtI a).mp aa
    obtain ⟨z,hz,tz⟩ := (qAtI b).mp bb
    obtain ⟨i,hi,ti⟩ := (qAtI c).mp cc
    exact fThree h.hn h.lin h.sub h.dis ((mem_filter.mp s).2.2.2 _ u)
      a b c ab ac bc u hy hz hi ty tz ti
  have eq : ∑ A ∈ fStar G x, f A = ∑ U ∈ K, (qAt G x U).card :=
    fCount _ _ (fun A U => A ∈ fLoads G U)
  have t := sum_le_sum lo
  have w := sum_le_sum hi
  rw [sum_const,p.1,smul_eq_mul] at t
  rw [sum_const,h.kc,smul_eq_mul,← eq] at w
  constructor
  · intro U u
    by_contra ne
    have z := sum_lt_sum hi ⟨U,u,lt_of_le_of_ne (hi U u) ne⟩
    rw [sum_const,h.kc,smul_eq_mul,← eq] at z
    exact (not_lt_of_ge t) z
  intro A a y ya
  obtain ⟨c,s⟩ := p.2 A a
  have up := (qRow h (mem_filter.mp a).1).2 c
  rw [inter_eq_right.mpr s] at up
  change _ ≤ f A at up
  have l (j : ℕ) (hj : j ∈ A) : 2 ≤ (K.filter (fIso j A)).card :=
    qTwice h (s hj) (mem_filter.mpr ⟨(mem_filter.mp a).1,hj⟩)
  by_contra ne
  have z := sum_lt_sum l ⟨y,ya,lt_of_le_of_ne (l y ya) (Ne.symm ne)⟩
  rw [sum_const,c,smul_eq_mul] at z
  have b := sum_lt_sum lo ⟨A,a,z.trans_le up⟩
  rw [sum_const,p.1,smul_eq_mul] at b
  exact (not_lt_of_ge w) b

private noncomputable def qSide (D : Qt) (x : ℕ) (U : Qt) := D.filter (zApart x U)
private lemma qSideI : j ∈ qSide D x U ↔ j ∈ D ∧ zApart x U j := mem_filter

private lemma qAtEq (h : QCfg D G K) (p : qPerfect D G K x)
    (u : U ∈ K) (v : V ∈ K) (s : qSide D x U ⊆ qSide D x V) :
    qAt G x U = qAt G x V := by
  apply eq_of_subset_of_card_le _ (by rw [(qSat h p).1 _ u,(qSat h p).1 _ v])
  intro A a
  have aa := (mem_filter.mp a).1
  obtain ⟨y,b,c⟩ := (qAtI aa).mp a
  have d := mem_powerset.mp (h.sub (mem_filter.mp aa).1) (mem_erase.mp b).2
  exact (qAtI aa).mpr ⟨y,b,(qSideI.mp (s (qSideI.mpr ⟨d,c⟩))).2⟩

private lemma qTwin (h : QCfg D G K) (p : qPerfect D G K x)
    (a : A ∈ fStar G x) (u : U ∈ K) (v : V ∈ K) (uv : U ≠ V)
    (i : fIso x A U) (j : fIso x A V) (sub : qSide D x U ⊆ qSide D x V) : False := by
  have xa := (mem_filter.mp a).2
  have s := (p.2 A a).2 xa
  have t : 1 < ((fStar G x).erase A).card := by rw [card_erase_of_mem a,p.1];decide
  obtain ⟨B,hb,C,hc,bc⟩ := one_lt_card.mp t
  obtain ⟨ba,b⟩ := mem_erase.mp hb
  obtain ⟨ca,c⟩ := mem_erase.mp hc
  obtain ⟨Y,y,g1,g2⟩ := qExists h s a b ba.symm
  obtain ⟨Z,z,g3,g4⟩ := qExists h s a c ca.symm
  have n1 := qDual h s a b c ba.symm ca.symm bc y z g1 g2 g3 g4
  have n2 := qDual h s a c b ca.symm ba.symm bc.symm z y g3 g4 g1 g2
  have yz : Y ≠ Z := by intro e;subst Z;exact n1 fun _ _ e => e
  have eq : ({Y,Z} : QF) = K.filter (fIso x A) := by
    apply eq_of_subset_of_card_le
    · rw [insert_subset_iff,singleton_subset_iff]
      exact ⟨mem_filter.mpr ⟨y,g1⟩,mem_filter.mpr ⟨z,g3⟩⟩
    rw [(qSat h p).2 _ a x xa,card_eq_two.mpr ⟨Y,Z,yz,rfl⟩]
  have um : U ∈ K.filter (fIso x A) := mem_filter.mpr ⟨u,i⟩
  have vm : V ∈ K.filter (fIso x A) := mem_filter.mpr ⟨v,j⟩
  simp only [← eq,mem_insert,mem_singleton] at um vm
  have t (j : ℕ) (d : j ∈ D) (e : zApart x U j) : zApart x V j :=
    (qSideI.mp (sub (qSideI.mpr ⟨d,e⟩))).2
  rcases um with rfl|rfl <;> rcases vm with rfl|rfl
  · exact uv rfl
  · exact n1 t
  · exact n2 t
  exact uv rfl

variable {o : ℕ}
private lemma qReverse (s : qSide D o U ⊆ qSide D o V)
    (a : x ∈ qSide D o U) : qSide D x V ⊆ qSide D x U := by
  have u := (qSideI.mp a).2
  have v := (qSideI.mp (s a)).2
  intro i hi
  obtain ⟨d,e⟩ := qSideI.mp hi
  apply qSideI.mpr
  refine ⟨d,?_⟩
  have l (b : zApart o U i) := (qSideI.mp (s (qSideI.mpr ⟨d,b⟩))).2
  unfold zApart at *
  tauto

private lemma qSame (s : qSide D o U ⊆ qSide D o V)
    (a : x ∉ qSide D o V) (d : x ∈ D) : qSide D x U ⊆ qSide D x V := by
  have v : ¬ zApart o V x := fun c => a (qSideI.mpr ⟨d,c⟩)
  have u : ¬ zApart o U x := fun c => a (s (qSideI.mpr ⟨d,c⟩))
  intro i hi
  obtain ⟨di,e⟩ := qSideI.mp hi
  apply qSideI.mpr
  refine ⟨di,?_⟩
  have l (b : zApart o U i) := (qSideI.mp (s (qSideI.mpr ⟨di,b⟩))).2
  unfold zApart at *
  tauto

private lemma qPass (h : QCfg D G K) (s : qStrong D G K A)
    (u : U ∈ K) (v : V ∈ K) (l : qSide D o U ⊆ qSide D o V) (a : A ∈ fLoads G U) :
    (A ∩ qSide D o U).Nonempty ∧ A ∈ fLoads G V := by
  obtain ⟨ag,⟨p,hp⟩,⟨q,hq⟩⟩ := mem_filter.mp a
  have ad := mem_powerset.mp (h.sub ag)
  obtain ⟨pa,pu⟩ := mem_inter.mp hp
  obtain ⟨qa,qu⟩ := mem_sdiff.mp hq
  have ne : (A ∩ qSide D o U).Nonempty := by
    by_cases b : o ∈ U
    · exact ⟨q,mem_inter.mpr ⟨qa,qSideI.mpr ⟨ad qa,iff_of_true b qu⟩⟩⟩
    exact ⟨p,mem_inter.mpr ⟨pa,qSideI.mpr ⟨ad pa,iff_of_false b (not_not.mpr pu)⟩⟩⟩
  obtain ⟨i,hi⟩ := ne
  obtain ⟨ia,ii⟩ := mem_inter.mp hi
  have r : A ∈ qAt G i U := mem_filter.mpr ⟨mem_filter.mpr ⟨ag,ia⟩,a⟩
  rw [← qAtEq h (s i ia) v u (qReverse l ii)] at r
  exact ⟨⟨i,hi⟩,(mem_filter.mp r).2⟩

private lemma qLess (h : QCfg D G K) (s : qStrong D G K A)
    (u : U ∈ K) (v : V ∈ K) (ne : U ≠ V) (l : qSide D o U ⊆ qSide D o V)
    (a : A ∈ fLoads G U) :
    (A ∩ qSide D o U).card < (A ∩ qSide D o V).card := by
  obtain ⟨⟨i,hi⟩,_⟩ := qPass h s u v l a
  obtain ⟨ag,⟨p,hp⟩,⟨q,hq⟩⟩ := mem_filter.mp a
  have ad := mem_powerset.mp (h.sub ag)
  obtain ⟨pa,pu⟩ := mem_inter.mp hp
  obtain ⟨qa,qu⟩ := mem_sdiff.mp hq
  have off : ∃ j ∈ A, j ∉ qSide D o U := by
    by_cases b : o ∈ U
    · exact ⟨p,pa,fun t => (qSideI.mp t).2.mp b pu⟩
    exact ⟨q,qa,fun t => b ((qSideI.mp t).2.mpr qu)⟩
  obtain ⟨j,ja,oj⟩ := off
  obtain ⟨ia,oi⟩ := mem_inter.mp hi
  have ij : i ≠ j := by rintro rfl; contradiction
  have ca := ((s i ia).2 A (mem_filter.mpr ⟨ag,ia⟩)).1
  obtain ⟨k,ka,nk⟩ := exists_mem_notMem_of_card_lt_card (show ({i,j} : Qt).card < A.card by
    rw [card_eq_two.mpr ⟨i,j,ij,rfl⟩,ca];decide)
  simp only [mem_insert,mem_singleton,not_or] at nk
  have eq : A = {i,j,k} := by
    symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,ia,ja,ka]
    simp [ca,ij,Ne.symm nk.1,Ne.symm nk.2]
  by_contra! bad
  have e := eq_of_subset_of_card_le (inter_subset_inter (Subset.refl A) l) bad
  have same (r : ℕ) (ra : r ∈ A) : r ∈ qSide D o U ↔ r ∈ qSide D o V := by
    simpa only [mem_inter,ra,true_and] using
      (show r ∈ A ∩ qSide D o U ↔ r ∈ A ∩ qSide D o V by rw [e])
  have hit {Z : Qt} (r t : ℕ) (tr : t ∈ A)
      (m : r ∈ qSide D o Z) (n : t ∉ qSide D o Z) : zApart r Z t := by
    have b := (qSideI.mp m).2
    have c : ¬ zApart o Z t := fun d => n (qSideI.mpr ⟨ad tr,d⟩)
    unfold zApart at *
    tauto
  have jv := mt (same j ja).mpr oj
  by_cases b : k ∈ qSide D o U
  · have bk := l b
    apply qTwin h (s j ja) (mem_filter.mpr ⟨ag,ja⟩) u v ne _ _ (qSame l jv (ad ja))
    · intro r hr
      simp only [eq,mem_erase,mem_insert,mem_singleton] at hr
      have a1 := hit i j ja oi oj
      have a2 := hit k j ja b oj
      unfold zApart at *
      grind
    intro r hr
    simp only [eq,mem_erase,mem_insert,mem_singleton] at hr
    have a1 := hit i j ja (l oi) jv
    have a2 := hit k j ja bk jv
    unfold zApart at *
    grind
  have bk := mt (same k ka).mpr b
  apply qTwin h (s i ia) (mem_filter.mpr ⟨ag,ia⟩) v u ne.symm _ _ (qReverse l oi)
  · intro r hr
    simp only [eq,mem_erase,mem_insert,mem_singleton] at hr
    have a1 := hit i j ja (l oi) jv
    have a2 := hit i k ka (l oi) bk
    grind
  intro r hr
  simp only [eq,mem_erase,mem_insert,mem_singleton] at hr
  have a1 := hit i j ja oi oj
  have a2 := hit i k ka oi b
  grind

private def qCore (D : Qt) (G K : QF) :=
  ∀ U ∈ K, ∃ A ∈ fLoads G U, qStrong D G K A
private lemma qChain (h : QCfg D G K) (core : qCore D G K)
    (u : U ∈ K) (v : V ∈ K) (w : W ∈ K) (uv : U ≠ V) (vw : V ≠ W)
    (l : qSide D o U ⊆ qSide D o V) (r : qSide D o V ⊆ qSide D o W) : False := by
  obtain ⟨A,a,s⟩ := core U u
  obtain ⟨ne,b⟩ := qPass h s u v l a
  have c := (qPass h s v w r b).2
  have one := card_pos.mpr ne
  have two := qLess h s u v uv l a
  have three := qLess h s v w vw r b
  obtain ⟨ag,⟨i,hi⟩,⟨j,hj⟩⟩ := mem_filter.mp c
  obtain ⟨ia,iw⟩ := mem_inter.mp hi
  obtain ⟨ja,jw⟩ := mem_sdiff.mp hj
  have ca := ((s i ia).2 A (mem_filter.mpr ⟨ag,ia⟩)).1
  have eq : A ∩ qSide D o W = A := eq_of_subset_of_card_le inter_subset_left (by omega)
  have hit (k : ℕ) (ka : k ∈ A) : zApart o W k :=
    (qSideI.mp (mem_inter.mp (show k ∈ A ∩ qSide D o W by rwa [eq])).2).2
  exact (hit i ia).mp ((hit j ja).mpr jw) iw

private lemma qFindCore (h : QCfg D G K)
    (a : A ∈ G) (b : B ∈ G) (ne : A ≠ B) (ax : x ∈ A) (bx : x ∈ B)
    (sa : qStrong D G K A) (sb : qStrong D G K B) :
    qCore D G K := by
  intro U u
  have p := sa x ax
  by_cases t : A ∈ fLoads G U
  · exact ⟨_,t,sa⟩
  by_cases q : B ∈ fLoads G U
  · exact ⟨_,q,sb⟩
  have le : qAt G x U ⊆ fStar G x \ {A,B} := by
    intro V hv
    obtain ⟨vv,m⟩ := mem_filter.mp hv
    refine mem_sdiff.mpr ⟨vv,?_⟩
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl) <;> contradiction
  have too := card_le_card le
  have sub : ({A,B} : QF) ⊆ fStar G x := by
    rw [insert_subset_iff,singleton_subset_iff]
    exact ⟨mem_filter.mpr ⟨a,ax⟩,mem_filter.mpr ⟨b,bx⟩⟩
  rw [card_sdiff_of_subset sub,p.1,(qSat h p).1 _ u,card_eq_two.mpr ⟨A,B,ne,rfl⟩] at too
  contradiction

private lemma qNumeric (a b u v : ℝ) (p : a+b-u-v ≤ 0) (q : a-b+u+v ≤ 0)
    (r : -a+b+u+v ≤ 0) (s : -a-b-u+v ≤ 0)
    (n : -a-b+u-v ≤ 0 ∨ a-b+u-v ≤ 0 ∨ -a+b+u-v ≤ 0)
    (o : -a-b+u-v ≤ 0 ∨ -a-b-u-v ≤ 0) : a = 0 ∧ b = 0 ∧ u = 0 ∧ v = 0 := by
  have hu : u = 0 := by rcases n with e | e | e <;> linarith
  have hv : v = 0 := by rcases o with e|e <;> linarith
  exact ⟨by linarith,by linarith,hu,hv⟩

-- The smaller cut, seen from x, cannot protrude across the larger
-- one when they split both cells and the larger one isolates x.
set_option maxHeartbeats 1000000 in
private lemma qNest (h : QCfg D G K) (safe : x ∈ fSafe D G K)
    (a : A ∈ fStar G x) (b : B ∈ fStar G x) (ab : A ≠ B)
    (u : U ∈ K) (v : V ∈ K) (uv : U ≠ V)
    (p : fIso x A U) (q : fIso x B U)
    (avv : A ∈ qAt G x V) (bvv : B ∈ qAt G x V) :
    qSide D x U ⊆ qSide D x V ∨ qSide D x V ⊆ qSide D x U := by
  by_contra! bad
  obtain ⟨t,tu,tv⟩ := not_subset.mp bad.1
  obtain ⟨k,kv,ku⟩ := not_subset.mp bad.2
  obtain ⟨td,tu⟩ := qSideI.mp tu
  obtain ⟨kd,kv⟩ := qSideI.mp kv
  have nt : ¬zApart x V t := fun e => tv (qSideI.mpr ⟨td,e⟩)
  have nk : ¬zApart x U k := fun e => ku (qSideI.mpr ⟨kd,e⟩)
  have self (I : Qt) : ¬zApart x I x := by unfold zApart;tauto
  have kx : k ≠ x := by rintro rfl; exact self _ kv
  have ka : k ∉ A := fun e => nk (p k (mem_erase.mpr ⟨kx,e⟩))
  have kb : k ∉ B := fun e => nk (q k (mem_erase.mpr ⟨kx,e⟩))
  obtain ⟨y,ya,yv⟩ := (qAtI a).mp avv
  obtain ⟨z,zb,zv⟩ := (qAtI b).mp bvv
  have meet := fMeet h.lin a b ab
  have yu := p y ya
  have zu := q z zb
  have yb := fMiss meet ya
  have za := fMiss (fMeet h.lin b a ab.symm) zb
  obtain ⟨ag,xa⟩ := mem_filter.mp a
  obtain ⟨bg,xb⟩ := mem_filter.mp b
  have rich := (mem_filter.mp safe).2.2.2 V v
  have xd := (mem_filter.mp safe).1
  have vn : V ≠ ∅ := by rintro rfl; simp [zApart] at kv
  have vd : V ≠ D := by intro e;rw [e] at kv;exact kv.mp xd kd
  have extp : ∃ l ∈ D \ fBall G x, ¬zApart x V l := by
    obtain ⟨⟨l,hl⟩,⟨r,hr⟩⟩ := rich vn vd
    by_cases g : x ∈ V
    · exact ⟨l,(mem_inter.mp hl).1,by simp [zApart,g,(mem_inter.mp hl).2]⟩
    exact ⟨r,(mem_sdiff.mp hr).1,by simp [zApart,g,(mem_sdiff.mp hr).2]⟩
  obtain ⟨l,hl,lv⟩ := extp
  obtain ⟨ld,lo⟩ := mem_sdiff.mp hl
  have la : l ∉ A := fun f => lo (mem_biUnion.mpr ⟨A,a,f⟩)
  have lb : l ∉ B := fun f => lo (mem_biUnion.mpr ⟨B,b,f⟩)
  have ne (I J : Qt) (hi : I ∈ G) (hj : J ∈ K) : I ≠ J := by
    rintro rfl
    exact Finset.disjoint_left.mp h.dis hi hj
  have au := ne A U ag u
  have av := ne A V ag v
  have bu := ne B U bg u
  have bv := ne B V bg v
  let W := ({A,B,U,V} : QF)
  have sw : W ⊆ G ∪ K := by simp [W,insert_subset_iff,ag,bg,u,v]
  have cw : W.card = 4 := by simp [W,ab,au,av,bu,bv,uv]
  obtain ⟨c,⟨T,hT,tc⟩,le⟩ := jySep D W (fun z => h.hn ⟨W,mem_powerset.mpr sw,cw,z⟩)
  let m := if x ∈ U then -c U else c U
  let n := if x ∈ V then -c V else c V
  have score (i : ℕ) (hi : i ∈ D) : zInequality x A B U V (c A) (c B) m n i := by
    have e := le i hi
    simp only [W,sum_insert,mem_insert,mem_singleton,ab,au,av,bu,bv,uv,or_self,not_false_eq_true,
      sum_singleton] at e
    rw [zSign x i U,zSign x i V] at e
    unfold zInequality
    simpa only [add_assoc,m,n] using e
  have a0 := score x xd
  have a1 := score y (mem_powerset.mp (h.sub ag) (mem_erase.mp ya).2)
  have a2 := score z (mem_powerset.mp (h.sub bg) (mem_erase.mp zb).2)
  have a3 := score k kd
  have a4 := score t td
  have a5 := score l ld
  unfold zInequality at a0 a1 a2 a3 a4 a5
  rw [ite_eq_left yu,ite_eq_left yv] at a1
  rw [ite_eq_left zu,ite_eq_left zv] at a2
  rw [ite_eq_left kv,ite_eq_right nk] at a3
  rw [ite_eq_left tu,ite_eq_right nt] at a4
  simp only [xa,xb,self,(mem_erase.mp ya).2,yb,(mem_erase.mp zb).2,za,
    ka,kb,la,lb,lv,ite_true,ite_false,← sub_eq_add_neg] at a0 a1 a2 a3 a4 a5
  have eq : c A = 0 ∧ c B = 0 ∧ m = 0 ∧ n = 0 := by
    apply qNumeric _ _ _ _ a0 a1 a2 a3
    · have no : ¬(t ∈ A ∧ t ∈ B) := fun e => self U
        ((mem_singleton.mp (show t ∈ ({x} : Qt) by rw [← meet];exact mem_inter.mpr e)) ▸ tu)
      clear * - no a4
      split_ifs at a4 <;> try simp only [← sub_eq_add_neg] at *
      all_goals tauto
    clear * - a5
    split_ifs at a5 <;> try simp only [← sub_eq_add_neg] at *
    all_goals tauto
  simp only [W,mem_insert,mem_singleton] at hT
  obtain ⟨e1,e2,e3,e4⟩ := eq
  unfold m at e3
  unfold n at e4
  rcases hT with rfl | rfl | rfl | rfl
  · exact tc e1
  · exact tc e2
  · apply tc
    split at e3 <;> simpa using e3
  · apply tc
    split at e4 <;> simpa using e4

private lemma qConflict (h : QCfg D G K) (core : qCore D G K)
    (p : qPerfect D G K y) (a : A ∈ fStar G y) (xa : x ∈ A) (xy : x ≠ y)
    (u : U ∈ K) (v : V ∈ K) (uv : U ≠ V)
    (_i : fIso x A U) (j : fIso x A V)
    (sub : qSide D y U ⊆ qSide D y V) : False := by
  have ya := (mem_filter.mp a).2
  have sy := (p.2 _ a).2 ya
  have av : A ∈ qAt G y V := by
    have f := j y (mem_erase.mpr ⟨xy.symm,ya⟩)
    exact (qAtI a).mpr ⟨x,mem_erase.mpr ⟨xy,xa⟩,by unfold zApart at *; tauto⟩
  obtain ⟨C,r⟩ := card_pos.mp (show 0 < ((qAt G y V).erase A).card by
    rw [card_erase_of_mem av,(qSat h p).1 V v]; decide)
  obtain ⟨ca,cv⟩ := mem_erase.mp r
  have c := (mem_filter.mp cv).1
  obtain ⟨W,w,f,g⟩ := qExists h sy a c ca.symm
  obtain ⟨t,ta,nt⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x,y} : Qt).card < A.card by rw [(p.2 _ a).1,card_eq_two.mpr ⟨x,y,xy,rfl⟩];decide)
  simp only [mem_insert,mem_singleton,not_or] at nt
  have ft := f t (mem_erase.mpr ⟨nt.2,ta⟩)
  have no : ¬zApart y V t := by
    have e := j y (mem_erase.mpr ⟨xy.symm,ya⟩)
    have l := j t (mem_erase.mpr ⟨nt.1,ta⟩)
    unfold zApart at *
    tauto
  have vw : V ≠ W := fun e => no (e.symm ▸ ft)
  rcases qNest h sy a c ca.symm w v vw.symm f g av cv with r|r
  · exact no (qSideI.mp (r (qSideI.mpr ⟨mem_powerset.mp (h.sub (mem_filter.mp a).1) ta,ft⟩))).2
  exact qChain h core u v w uv vw sub r

private lemma qForbid (h : QCfg D G K) (core : qCore D G K)
    (p : qPerfect D G K y) (a : A ∈ fStar G y) (xa : x ∈ A) (xy : x ≠ y)
    (d : (fStar G x).card = 2) : False := by
  have safe := (p.2 A a).2 xa
  have ax : A ∈ fStar G x := mem_filter.mpr ⟨(mem_filter.mp a).1,xa⟩
  obtain ⟨B,hb⟩ := card_pos.mp (show 0 < ((fStar G x).erase A).card by
    rw [card_erase_of_mem ax,d];decide)
  obtain ⟨ba,b⟩ := mem_erase.mp hb
  obtain ⟨_,_,e,r⟩ := mem_filter.mp safe
  have lo := qJoint h r e ax b ba.symm
  obtain ⟨U,hu,V,hv,uv⟩ := one_lt_card.mp (show 1 < (K.filter (qJ x A B)).card by omega)
  obtain ⟨u,i,j⟩ := mem_filter.mp hu
  obtain ⟨v,k,l⟩ := mem_filter.mp hv
  have xa' : y ∈ A.erase x := mem_erase.mpr ⟨xy.symm,(mem_filter.mp a).2⟩
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (B.erase x).card by
    rw [card_erase_of_mem (mem_filter.mp b).2]
    have := h.sz _ (mem_filter.mp b).1
    omega)
  have yd := mem_powerset.mp (h.sub (mem_filter.mp a).1) (mem_filter.mp a).2
  rcases qNest h safe ax b ba.symm u v uv i j
      ((qAtI ax).mpr ⟨y,xa',k y xa'⟩) ((qAtI b).mpr ⟨z,hz,l z hz⟩) with t|t
  · exact qConflict h core p a xa xy v u uv.symm k i
      (qReverse t (qSideI.mpr ⟨yd,i y xa'⟩))
  exact qConflict h core p a xa xy u v uv i k
    (qReverse t (qSideI.mpr ⟨yd,k y xa'⟩))

private lemma qBall (sz : ∀ A ∈ G, A.card = 2 ∨ A.card = 3)
    (x : ℕ) (T : QF) (st : T ⊆ fStar G x) :
    (T.biUnion (fun A => A.erase x)).card ≤ 2 * T.card := by
  have e (A : Qt) (a : A ∈ T) : (A.erase x).card ≤ 2 := by
    obtain ⟨ag,xa⟩ := mem_filter.mp (st a)
    rw [card_erase_of_mem xa]
    have := sz A ag
    omega
  exact card_biUnion_le.trans (by simpa [mul_comm] using sum_le_sum e)

private lemma qSym (h : x ∈ fBall G y) : y ∈ fBall G x := by
  obtain ⟨A,ha,ax⟩ := mem_biUnion.mp h
  exact mem_biUnion.mpr ⟨A,mem_filter.mpr ⟨(mem_filter.mp ha).1,ax⟩,(mem_filter.mp ha).2⟩

private lemma qBallSize (sz : ∀ A ∈ G, A.card = 2 ∨ A.card = 3) (x : ℕ) :
    (insert x (fBall G x)).card ≤ 2 * (fStar G x).card + 1 := by
  let T := (fStar G x).biUnion (fun A => A.erase x)
  have s : insert x (fBall G x) ⊆ insert x T := by
    intro i hi
    by_cases e : i = x
    · exact mem_insert.mpr (.inl e)
    obtain ⟨A,a,ai⟩ := mem_biUnion.mp ((mem_insert.mp hi).resolve_left e)
    exact mem_insert.mpr (.inr (mem_biUnion.mpr ⟨A,a,mem_erase.mpr ⟨e,ai⟩⟩))
  exact (card_le_card s).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right (qBall sz x _ (Subset.refl _)) _))

private lemma fBallSmall (sizes : ∀ A ∈ G, A.card = 2 ∨ A.card = 3)
    (deg : ∀ x ∈ D, (fStar G x).card ≤ 3) (x : ℕ) (hx : x ∈ D) :
    (fBall G x).card ≤ 7 := by
  have := (card_le_card (subset_insert x (fBall G x))).trans (qBallSize sizes x)
  have := deg x hx
  omega

private lemma fFar {D : Finset ℕ} {G : Finset (Finset ℕ)}
    (nd : 169 ≤ D.card) (sub : G ⊆ D.powerset) (sizes : ∀ A ∈ G, A.card = 2 ∨ A.card = 3)
    (deg : ∀ x ∈ D, (fStar G x).card ≤ 3) (U : Finset ℕ) (us : U ⊆ D)
    (non : (fBad D G U).Nonempty) :
    (fBad D G U).card ≤ 7 ∧ (fLoads G U).card ≤ 21 ∧ ∃ i ∈ D, fBad D G U ⊆ fBall G i := by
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
  have common : ∃ L : Finset ℕ, L ⊆ D ∧ L.Nonempty ∧ L.card ≤ 7 ∧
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
  have b : fBad D G U ⊆ fBall G i := fun _ ht => qSym (h1 _ ht hi)
  refine ⟨(card_le_card b).trans (fBallSmall sizes deg i (ls hi)),?_,i,ls hi,b⟩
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
    (nd : 169 ≤ D.card) (mg : D.card - 5 ≤ G.card)
    (hn : fNo D (G ∪ K)) (lin : fLinear G) (sub : G ⊆ D.powerset)
    (sizes : ∀ A ∈ G, A.card = 2 ∨ A.card = 3)
    (deg : ∀ x ∈ D, (fStar G x).card ≤ 3)
    (dis : Disjoint G K) (hu : U ∈ K) (us : U ⊆ D) :
    3 * (fLoads G U).card + 18 * (fBad D G U).card + (fComplete D G).card ≤ 3 * G.card := by
  by_cases non : (fBad D G U).Nonempty
  · obtain ⟨h,b,_⟩ := fFar nd sub sizes deg U us non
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

private lemma fLower {D : Finset ℕ} {G K : Finset (Finset ℕ)}
    (cfg : QCfg D G K) (pairs : (G.filter fun A => A.card = 2).card ≤ 6) :
    2 * (∑ x ∈ fSafe D G K, (fStar G x).card) ≤ (∑ U ∈ K, (fLoads G U).card) + 12 := by
  have h := sum_le_sum (s := G)
    (fun A ha => (qRow cfg ha).1)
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

private noncomputable def qWaste (D : Qt) (G K : QF) :=
  K.filter fun U => (fBad D G U).Nonempty

private lemma qAr (T C A B L r : ℕ)
    (ht : 492 ≤ T) (wa : 2*T ≤ A+342+C+18+3*B)
    (al : 2*A ≤ L+12) (cm : C ≤ 171) (ub : L + 6*B + r*53 ≤ 1044) :
    r ≤ 2 := by omega

private lemma qWasteSmall (h : QCfg D G K) (cd : D.card = 171) (cg : G.card = 166)
    (pairs : (G.filter fun A => A.card = 2).card ≤ 6)
    (ex : (D.filter (fExc G)).card ≤ 6) :
    (qWaste D G K).card ≤ 2 ∧ 492 ≤ ∑ x ∈ D, (fStar G x).card := by
  have t := fCells h.sub h.sz
  have deg : 492 ≤ ∑ x ∈ D, (fStar G x).card := by
    rw [cg] at t
    exact (show ∀ a b : ℕ, b ≤ 6 → a+b = 3*166 → 492 ≤ a from by intros;omega) _ _ pairs t
  have s := fLower h pairs
  obtain ⟨b,c⟩ := fWeighted (K := K) ex h.dg
  have d : (fComplete D G).card ≤ D.card := card_filter_le _ _
  have u (U : Qt) (v : U ∈ K) : (fLoads G U).card + 6 * (fBad D G U).card +
      (if (fBad D G U).Nonempty then 53 else 0) ≤ 116 := by
    have us := mem_powerset.mp (h.ks v)
    split
    · rename_i non
      obtain ⟨l,m,_⟩ := fFar (by omega) h.sub h.sz h.dg U us non
      omega
    have := fUpper (by omega) (by omega) h.hn h.lin h.sub h.sz h.dg h.dis v us
    omega
  have w := sum_le_sum u
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← sum_filter,sum_const,sum_const,
    smul_eq_mul,smul_eq_mul,h.kc] at w
  rw [cd] at c d
  exact ⟨qAr _ _ _ _ _ _ deg c s d w,deg⟩
private lemma qNear (h : QCfg D G K) (xy : y ∈ fBall G x) :
    (fStar G y \ fStar G x).card ≤ 2 ∧ (fBall G y \ fBall G x).card ≤ 4 := by
  obtain ⟨A,a,ya⟩ := mem_biUnion.mp xy
  have b : A ∈ fStar G y := mem_filter.mpr ⟨(mem_filter.mp a).1,ya⟩
  have l : (fStar G y \ fStar G x).card ≤ 2 := by
    have s : fStar G y \ fStar G x ⊆ (fStar G y).erase A := by
      intro T ht
      obtain ⟨z,t⟩ := mem_sdiff.mp ht
      exact mem_erase.mpr ⟨by rintro rfl;contradiction,z⟩
    apply (card_le_card s).trans
    rw [card_erase_of_mem b]
    have := h.dg y (mem_powerset.mp (h.sub (mem_filter.mp a).1) ya)
    omega
  refine ⟨l,?_⟩
  let T := fStar G y \ fStar G x
  have s : fBall G y \ fBall G x ⊆ T.biUnion (fun I => I.erase y) := by
    intro i hi
    obtain ⟨e,t⟩ := mem_sdiff.mp hi
    obtain ⟨V,v,iv⟩ := mem_biUnion.mp e
    have ne : i ≠ y := by rintro rfl;exact t xy
    exact mem_biUnion.mpr ⟨V,mem_sdiff.mpr ⟨v,fun u => t (mem_biUnion.mpr ⟨V,u,iv⟩)⟩,
      mem_erase.mpr ⟨ne,iv⟩⟩
  exact (card_le_card s).trans ((qBall h.sz y T sdiff_subset).trans (Nat.mul_le_mul_left 2 l))

private lemma qSpread {α : Type} [DecidableEq α] (B : Qt) (f : ℕ → Finset α)
    (A : Finset α) (m : ℕ) (b : ∀ y ∈ B, (f y \ A).card ≤ m) :
    (A ∪ B.biUnion f).card ≤ A.card + B.card * m := by
  have s : A ∪ B.biUnion f ⊆ A ∪ B.biUnion (fun y => f y \ A) := by
    apply union_subset subset_union_left
    intro i hi
    obtain ⟨y,hy,h⟩ := mem_biUnion.mp hi
    by_cases a : i ∈ A
    · exact mem_union_left _ a
    exact mem_union_right _ (mem_biUnion.mpr ⟨y,hy,mem_sdiff.mpr ⟨h,a⟩⟩)
  exact (card_le_card s).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_biUnion_le.trans (by simpa using sum_le_sum b)) _))

private lemma qCloud (h : QCfg D G K) (cd : D.card = 171) (uw : U ∈ qWaste D G K) :
    ((fBad D G U).biUnion (fBall G)).card ≤ 35 := by
  obtain ⟨u,e⟩ := mem_filter.mp uw
  obtain ⟨b,_,i,d,s⟩ := fFar (by omega) h.sub h.sz h.dg U (mem_powerset.mp (h.ks u)) e
  have l := fBallSmall h.sz h.dg i d
  apply (card_le_card subset_union_right).trans
  apply (qSpread _ _ (fBall G i) 4 (fun _ v => (qNear h (s v)).2)).trans
  omega
private def qLoss (G : QF) (x : ℕ) : Qt :=
  if (fStar G x).card < 2 then insert x (fBall G x)
  else if (fStar G x).card = 2 then {x} else ∅

private lemma qOneLoss (h : QCfg D G K) (xd : x ∈ D) :
    2 * (qLoss G x).card + 3 * (fStar G x).card ≤ 9 ∧
    2 * ((qLoss G x).biUnion (fStar G)).card + 5 * (fStar G x).card ≤ 15 := by
  have d := h.dg x xd
  unfold qLoss
  split
  · have b := qBallSize h.sz x
    have r : ((insert x (fBall G x)).biUnion (fStar G)).card ≤
        (fStar G x).card + ((insert x (fBall G x)).card - 1) * 2 := by
      let W := insert x (fBall G x)
      have m : x ∈ W := mem_insert_self _ _
      have t := qSpread (W.erase x) (fStar G) (fStar G x) 2 (by
        intro y v
        obtain ⟨a,k⟩ := mem_erase.mp v
        exact (qNear h ((mem_insert.mp k).resolve_left a)).1)
      rw [card_erase_of_mem m,← biUnion_insert,insert_erase m] at t
      exact t
    omega
  split
  · simp_all only [card_singleton, singleton_biUnion];omega
  simp;omega

private noncomputable def qLost (D : Qt) (G : QF) := D.biUnion (qLoss G)

private lemma qDeficit (h : QCfg D G K) (cd : D.card = 171)
    (deg : 492 ≤ ∑ x ∈ D, (fStar G x).card) :
    (qLost D G).card ≤ 31 ∧ ((qLost D G).biUnion (fStar G)).card ≤ 52 := by
  have l := sum_le_sum (s := D) (fun x d => (qOneLoss h d).1)
  have u := sum_le_sum (s := D) (fun x d => (qOneLoss h d).2)
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_const,smul_eq_mul,cd] at l u
  unfold qLost
  constructor
  · apply card_biUnion_le.trans
    omega
  rw [biUnion_biUnion]
  apply card_biUnion_le.trans
  omega
variable {P : Qt}
private def qGate (G : QF) (P : Qt) :=
  ∀ x ∈ P, ∀ A ∈ fStar G x, A.card = 3 ∧ ∀ i ∈ A, ¬ fExc G i

private noncomputable def qFog (D : Qt) (G K : QF) :=
  (qWaste D G K).biUnion (fun U => (fBad D G U).biUnion (fBall G))

private lemma qPerf (h : QCfg D G K) (gate : qGate G P)
    (px : x ∈ P) (d : (fStar G x).card = 3)
    (r : ∀ y ∈ fBall G x, 2 ≤ (fStar G y).card) (f : x ∉ qFog D G K) :
    qPerfect D G K x := by
  refine ⟨d,?_⟩
  intro A a
  obtain ⟨t,e⟩ := gate x px A a
  refine ⟨t,?_⟩
  intro y ya
  have xd := mem_powerset.mp (h.sub (mem_filter.mp a).1) ya
  have b : y ∈ fBall G x := mem_biUnion.mpr ⟨A,a,ya⟩
  refine mem_filter.mpr ⟨xd,r y b,e y ya,?_⟩
  intro U u
  by_contra nh
  have z : y ∈ fBad D G U := mem_filter.mpr ⟨xd,nh⟩
  exact f (mem_biUnion.mpr ⟨U,mem_filter.mpr ⟨u,y,z⟩,mem_biUnion.mpr ⟨y,z,qSym b⟩⟩)

private lemma qFree (h : QCfg D G K) (gate : qGate G P) (s : P ⊆ D)
    (px : x ∈ P) (l : x ∉ qLost D G) (f : x ∉ qFog D G K) :
    qPerfect D G K x := by
  apply qPerf h gate px _ _ f
  · have u : x ∉ qLoss G x := fun m => l (mem_biUnion.mpr ⟨_,s px,m⟩)
    have d := h.dg x (s px)
    unfold qLoss at u
    split_ifs at u <;> simp at u;omega
  intro y b
  obtain ⟨A,a,ya⟩ := mem_biUnion.mp b
  have yd := mem_powerset.mp (h.sub (mem_filter.mp a).1) ya
  by_contra! small
  apply l
  refine mem_biUnion.mpr ⟨y,yd,?_⟩
  unfold qLoss
  rw [ite_eq_left small]
  exact mem_insert_of_mem (qSym b)
private lemma qClear (h : QCfg D G K) (cd : D.card = 171) (pc : P.card = 136)
    (gate : qGate G P) (s : P ⊆ D) (w : (qWaste D G K).card ≤ 2)
    (l : (qLost D G).card ≤ 31) : qFog D G K = ∅ := by
  have t : (qFog D G K).card ≤ 70 := by
    unfold qFog
    apply card_biUnion_le.trans
    have b := sum_le_sum (s := qWaste D G K) (fun _ u => qCloud h cd u)
    rw [sum_const,smul_eq_mul] at b
    omega
  let X := P \ (qLost D G ∪ qFog D G K)
  have cx : 35 ≤ X.card := by
    have := card_union_le (qLost D G) (qFog D G K)
    exact le_trans (by omega) (le_card_sdiff _ _)
  apply eq_empty_of_forall_notMem
  intro i hi
  obtain ⟨U,uw,_⟩ := mem_biUnion.mp hi
  obtain ⟨u,b⟩ := mem_filter.mp uw
  obtain ⟨_,lim,_⟩ := fFar (by omega) h.sub h.sz h.dg U (mem_powerset.mp (h.ks u)) b
  have sub : fLoads G U ⊆ G := filter_subset _ _
  have lo (x : ℕ) (e : x ∈ X) : 2 ≤ (fStar (fLoads G U) x).card := by
    obtain ⟨p,k⟩ := mem_sdiff.mp e
    have sat := qSat h (qFree h gate s p (fun y => k (mem_union_left _ y))
      (fun y => k (mem_union_right _ y)))
    apply (sat.1 _ u).symm.le.trans
    apply card_le_card
    intro A a
    obtain ⟨g,r⟩ := mem_filter.mp a
    exact mem_filter.mpr ⟨r,(mem_filter.mp g).2⟩
  have lc := sum_le_sum lo
  have hi (A : Qt) (a : A ∈ fLoads G U) : A.card ≤ 3 := by
    have := h.sz _ (sub a)
    omega
  have up := sum_le_sum hi
  have m := sum_le_sum_of_subset (f := fun x => (fStar (fLoads G U) x).card)
    (show X ⊆ D from sdiff_subset.trans s)
  rw [fHandshake D _ (sub.trans h.sub)] at m
  rw [sum_const,smul_eq_mul] at lc up
  have := lc.trans (m.trans up)
  omega
private lemma qFinish (h : QCfg D G K) (pc : P.card = 136)
    (gate : qGate G P) (s : P ⊆ D) (f : qFog D G K = ∅)
    (b : 99 ≤ (G.filter fun A => A ⊆ P).card)
    (l : ((qLost D G).biUnion (fStar G)).card ≤ 52) : qCore D G K := by
  let Z := (G.filter fun A => A ⊆ P) \ (qLost D G).biUnion (fStar G)
  have cz : 47 ≤ Z.card := le_trans (by omega) (le_card_sdiff _ _)
  have sub : Z ⊆ G := sdiff_subset.trans (filter_subset _ _)
  have p : Z ⊆ P.powerset := fun A a => mem_powerset.mpr (mem_filter.mp (mem_sdiff.mp a).1).2
  have strong (A : Qt) (a : A ∈ Z) : qStrong D G K A := by
    intro x xa
    apply qFree h gate s (mem_powerset.mp (p a) xa) _ (by simp [f])
    exact fun e => (mem_sdiff.mp a).2
      (mem_biUnion.mpr ⟨x,e,mem_filter.mpr ⟨sub a,xa⟩⟩)
  have sz (A : Qt) (a : A ∈ Z) : A.card = 3 := by
    obtain ⟨x,xa⟩ := card_pos.mp (show 0 < A.card by have := h.sz _ (sub a);omega)
    exact (gate x (mem_powerset.mp (p a) xa) _ (mem_filter.mpr ⟨sub a,xa⟩)).1
  by_contra bad
  have upper (x : ℕ) (_ : x ∈ P) : (fStar Z x).card ≤ 1 := by
    by_contra! hi
    obtain ⟨A,a,B,b,ne⟩ := one_lt_card.mp hi
    obtain ⟨az,i⟩ := mem_filter.mp a
    obtain ⟨bz,j⟩ := mem_filter.mp b
    exact bad (qFindCore h (sub az) (sub bz) ne i j (strong A az) (strong B bz))
  have m := sum_le_sum upper
  rw [fHandshake P _ p,sum_congr rfl sz,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at m
  omega
-- Read each original row from the three one-based bytes of the tape.
-- The inverse table and the two point masks are checked below.
private def qTape : ℕ := 28909130065363589940378769380178242605963801500926375613279547741418311631938536238484260256027709690487399551283567147631629599043244397044646018938410129130422655221269790849745482387284177593992302011068400732346266456358572011624251469484379390577978019585792297794639172766306851433070970475199572450327100560581036369836931443663009823367666850489308542227658522616775960384338823771191503617273436925122836687897686165554685600295902662276055705833424102417353514153707000572002419421512369303731723071612667607976469312121512504160129159566222391732301699881804105496446245435927708787532072497141480383066235272006951654883818677244287573591876463442064544908689820725566321042813635790525023862872384984365209477469437552654082761542477326312394415300299280180614928859466523451196042438867661999573601358591046384559313589118685010791612177482690644788289325223573316624396764286956961629049078217186946810653386496001580964013947879229216984358693247100468101063043582858396585539198682652298622385859279541183047032969598932969369527645500652730495078761210960920143389025359258407414598973709643983404715123951543338266742966989763628411500861998516474815607682134607238429772363992932177672668267064324983964187801249230449871069150028
private def qCT : ℕ := 149780410465544528169328699466263186741871792701425109906629895122029823286034551202423847105961873192256502320201536163848119313980920071113400562204567322828667242641846553248248865996167211352970947783047096684860466001119902551194503707877926874239572340365400095447321015967822135345467881919846601524110844419097281056550252235535837025064249133636965554114751920466895416178346050931825150129553997434537554099366798118075153055019519201138319262499292095117911522369163599830059863178133488063882264235876696443148558030503961494452252723251710272328407633118681823209679672704140092401901076090010237688076554602025986410671775049592239324498220401404054541821822455992700402248436638198544006650564977299116766350433046572313912740552946711020695093654201571240174225472981868180792732754950999387031311219288803598628180801760069463819658288480969832817222676388718689988231532993177702034270422217078314152976785151286248500897668920627478723641064372816045420307187343884335333798780133767263174230580069351748795893717874827688844767891678867299104911006443553051599591897173937618386141516129356596786716379926559792505826940419563990337738857923376556748415345565895820768741163899743013741600739042411442918678792458007
private def qI := range 173
private def qD := range 171
private def qByte (v i j : ℕ) := (v / 2^(24*i+8*j)) % 256
private def qM (i : ℕ) :=
  ((((List.range 3).map (qByte qTape i)).filter fun x => x != 0).map fun x => x-1)
private def qC (x : ℕ) := [qByte qCT x 0, qByte qCT x 1, qByte qCT x 2]
private def qEx (x : ℕ) := Nat.testBit 332307078174393843673530793438756992 x
private def qPr (x : ℕ) := Nat.testBit 2184208419682450300150522009190318244999046012845435 x
private def qP := qD.filter (fun x => qPr x)
private def qCell (i : ℕ) := (qM i).toFinset
private def qBase := qI.image qCell

private def qCellOK (i : ℕ) :=
  let a := qM i
  (a.length == 2 || a.length == 3) && decide a.Nodup &&
  a.all (fun x => decide (x < 171) && (qC x).contains i &&
    (qC x).all fun j => j == i || a.all fun y => y == x || !(qM j).contains y)

private def qTri (x : ℕ) :=
  let c := qC x
  c.all fun i => c.all fun j => i == j ||
    (qM i).all fun y => y == x || (qM j).all fun z => z == x ||
      (qC y).all fun k => !(qC z).contains k

private def qColOK (x : ℕ) :=
  decide (qC x).Nodup && ((qC x).all fun i => decide (i < 173) && (qM i).contains x) &&
  (qEx x || qTri x) &&
  (!qPr x || (qC x).all fun i =>
    (qM i).length == 3 && (qM i).all fun y => !qEx y)

private def qFresh (i : ℕ) := (qM i).all qPr

set_option maxHeartbeats 4000000 in
private lemma qCards :
    ((List.range 171).filter qEx).length = 6 ∧
    ((List.range 171).filter qPr).length = 136 ∧
    ((List.range 173).filter qFresh).length = 106 := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma qOK1 : (List.range 173).all qCellOK = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private lemma qOK2 : (List.range 171).all qColOK = true := by decide +kernel
private lemma qNot (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> decide

private lemma qCM (h : i ∈ qI) :
    ((qCell i).card = 2 ∨ (qCell i).card = 3) ∧ (qCell i).card = (qM i).length ∧
    ∀ x ∈ qCell i, x ∈ qD ∧ i ∈ qC x ∧
      ∀ j ∈ qC x, j = i ∨ ∀ y ∈ qCell i, y = x ∨ y ∉ qCell j := by
  have a := List.all_eq_true.mp qOK1 i (List.mem_range.mpr (mem_range.mp h))
  simp only [qCellOK,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,
    List.all_eq_true,List.contains_iff_mem,qNot] at a
  obtain ⟨⟨sz,n⟩,p⟩ := a
  unfold qCell
  rw [List.toFinset_card_of_nodup n]
  refine ⟨sz,rfl,?_⟩
  intro x m
  obtain ⟨⟨d,c⟩,u⟩ := p x (List.mem_toFinset.mp m)
  exact ⟨mem_range.mpr d,c,by simpa only [List.mem_toFinset] using u⟩

private lemma qCC (h : x ∈ qD) :
    (qC x).Nodup ∧ (∀ i ∈ qC x, i ∈ qI ∧ x ∈ qCell i) ∧
    (qEx x = true ∨ qTri x = true) ∧ (qPr x = true →
      ∀ i ∈ qC x, (qCell i).card = 3 ∧ ∀ y ∈ qCell i, qEx y ≠ true) := by
  have a := List.all_eq_true.mp qOK2 x (List.mem_range.mpr (mem_range.mp h))
  simp only [qColOK,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,
    List.all_eq_true,List.contains_iff_mem,qNot] at a
  obtain ⟨⟨⟨n,p⟩,t⟩,u⟩ := a
  refine ⟨n,?_,t,?_⟩
  · intro i c
    exact ⟨mem_range.mpr (p i c).1,List.mem_toFinset.mpr (p i c).2⟩
  intro v i c
  obtain ⟨s,e⟩ := u.resolve_left (not_not.mpr v) i c
  rw [(qCM (mem_range.mpr (p i c).1)).2.1]
  exact ⟨s,fun y m => e y (List.mem_toFinset.mp m)⟩

private lemma qLinear (a : i ∈ qI) (b : j ∈ qI) (ne : i ≠ j) :
    (qCell i ∩ qCell j).card ≤ 1 := by
  apply card_le_one_iff.mpr
  intro x y hx hy
  obtain ⟨u,v⟩ := mem_inter.mp hx
  obtain ⟨r,s⟩ := mem_inter.mp hy
  have p := (qCM a).2.2 x u
  exact (((p.2.2 j ((qCM b).2.2 x v).2.1).resolve_left ne.symm y r).resolve_right
    (not_not.mpr s)).symm

private lemma qInj : Set.InjOn qCell ↑qI := by
  intro i a j b e
  by_contra ne
  have d := qLinear a b ne
  rw [← e,inter_self] at d
  have := (qCM a).1
  omega

private lemma qMut (a : i ∈ qI) (e : x ∈ qCell i) : x ∈ qD ∧ i ∈ qC x :=
  ⟨((qCM a).2.2 _ e).1,((qCM a).2.2 _ e).2.1⟩

private lemma qException (s : G ⊆ qBase) (d : x ∈ qD) (e : fExc G x) : qEx x = true := by
  rcases (qCC d).2.2.1 with r|r
  · exact r
  simp only [qTri,List.all_eq_true,Bool.or_eq_true,beq_iff_eq,qNot,List.contains_iff_mem] at r
  obtain ⟨A,a,B,b,n,u,v,y,hy,z,hz,T,t,p,q⟩ := e
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (s a)
  obtain ⟨j,hj,rfl⟩ := mem_image.mp (s b)
  obtain ⟨k,hk,rfl⟩ := mem_image.mp (s t)
  have ne : i ≠ j := fun f => n (congrArg qCell f)
  have h := (r i (qMut hi u).2 j (qMut hj v).2).resolve_left ne
  obtain ⟨ny,cy⟩ := mem_erase.mp hy
  obtain ⟨nz,cz⟩ := mem_erase.mp hz
  have g := (h y (List.mem_toFinset.mp cy)).resolve_left ny
  exact (False.elim (((g z (List.mem_toFinset.mp cz)).resolve_left nz)
    k (qMut hk p).2 (qMut hk q).2))
private lemma qCardF (n : ℕ) (f : ℕ → Bool) :
    ((range n).filter fun i => f i).card = ((List.range n).filter f).length := by
  rw [← List.toFinset_range,← List.toFinset_filter,
    List.toFinset_card_of_nodup (List.nodup_range.filter _)]

private lemma qActive (s : G ⊆ qBase) : qGate G qP := by
  intro x h A a
  obtain ⟨d,p⟩ := mem_filter.mp h
  obtain ⟨e,b⟩ := mem_filter.mp a
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (s e)
  obtain ⟨t,r⟩ := (qCC d).2.2.2 p i (qMut hi b).2
  exact ⟨t,fun y c z => r y c (qException s (qMut hi c).1 z)⟩

private lemma qStarAt (d : x ∈ qD) :
    fStar qBase x = (qC x).toFinset.image qCell ∧ (fStar qBase x).card = 3 := by
  have eq : fStar qBase x = (qC x).toFinset.image qCell := by
    ext A
    constructor
    · intro h
      obtain ⟨e,r⟩ := mem_filter.mp h
      obtain ⟨i,a,rfl⟩ := mem_image.mp e
      exact mem_image.mpr ⟨i,List.mem_toFinset.mpr (qMut a r).2,rfl⟩
    intro h
    obtain ⟨i,a,rfl⟩ := mem_image.mp h
    obtain ⟨u,v⟩ := (qCC d).2.1 _ (List.mem_toFinset.mp a)
    exact mem_filter.mpr ⟨mem_image.mpr ⟨i,u,rfl⟩,v⟩
  have s : (qC x).toFinset ⊆ qI := fun _ a => ((qCC d).2.1 _ (List.mem_toFinset.mp a)).1
  refine ⟨eq,?_⟩
  rw [eq,card_image_of_injOn (qInj.mono s),List.toFinset_card_of_nodup (qCC d).1]
  rfl

private lemma qRichRows (s : G ⊆ qBase) (cg : G.card = 166) :
    99 ≤ (G.filter fun A => A ⊆ qP).card := by
  let T := qI.filter fun i => qFresh i
  have tc : T.card = 106 := (qCardF _ _).trans qCards.2.2
  have z : T ⊆ qI := filter_subset _ _
  have rows := card_image_of_injOn (qInj.mono z)
  have rem : (qBase \ G).card = 7 := by
    rw [card_sdiff_of_subset s,cg,show qBase.card = 173 from
      (card_image_of_injOn qInj).trans (card_range _)]
  have low : 99 ≤ (T.image qCell \ (qBase \ G)).card := by
    apply le_trans _ (le_card_sdiff _ _)
    rw [rem,rows,tc]
  apply low.trans
  apply card_le_card
  intro A h
  obtain ⟨m,r⟩ := mem_sdiff.mp h
  obtain ⟨i,a,rfl⟩ := mem_image.mp m
  have g : qCell i ∈ G := by
    by_contra n
    exact r (mem_sdiff.mpr ⟨mem_image.mpr ⟨i,z a,rfl⟩,n⟩)
  exact mem_filter.mpr ⟨g,fun x hx => mem_filter.mpr ⟨(qMut (z a) hx).1,
    List.all_eq_true.mp (mem_filter.mp a).2 _ (List.mem_toFinset.mp hx)⟩⟩
private lemma qPairs (s : F ⊆ D.powerset) (sz : ∀ A ∈ F, A.card = 2 ∨ A.card = 3)
    (cd : D.card = 171) (m : F.card = 173) (deg : ∀ x ∈ D, (fStar F x).card = 3) :
    (F.filter fun A => A.card = 2).card ≤ 6 := by
  have tot := fCells s sz
  have t : (∑ x ∈ D, (fStar F x).card) = D.card * 3 := (sum_congr rfl deg).trans (by simp)
  rw [t,cd,m] at tot
  exact (show ∀ z : ℕ, 171 * 3 + z = 3 * 173 → z ≤ 6 from by intros;omega) _ tot

private lemma qGlobal (h : QCfg qD G K) (g : G ⊆ qBase) (c : G.card = 166) :
    qCore qD G K ∧ qFog qD G K = ∅ := by
  have cd : qD.card = 171 := card_range _
  have pc : qP.card = 136 := (qCardF _ _).trans qCards.2.1
  have m : qBase.card = 173 := (card_image_of_injOn qInj).trans (card_range _)
  have n : qBase ⊆ qD.powerset := by
    intro A a
    obtain ⟨i,b,rfl⟩ := mem_image.mp a
    exact mem_powerset.mpr (fun _ z => (qMut b z).1)
  have sz : ∀ A ∈ qBase, A.card = 2 ∨ A.card = 3 := by
    intro A a
    obtain ⟨i,b,rfl⟩ := mem_image.mp a
    exact (qCM b).1
  have pairs : (G.filter fun A => A.card = 2).card ≤ 6 := by
    apply (card_le_card (filter_subset_filter (fun A => A.card = 2) g)).trans
    exact qPairs n sz cd m (fun _ d => (qStarAt d).2)
  have ex : (qD.filter (fExc G)).card ≤ 6 := by
    have eq : (qD.filter (fun x => qEx x)).card = 6 := (qCardF _ _).trans qCards.1
    rw [← eq]
    apply card_le_card
    intro x a
    obtain ⟨d,e⟩ := mem_filter.mp a
    exact mem_filter.mpr ⟨d,qException g d e⟩
  obtain ⟨u,v⟩ := qWasteSmall h cd c pairs ex
  obtain ⟨l,r⟩ := qDeficit h cd v
  have f := qClear h cd pc (qActive g) (filter_subset _ _) u l
  exact ⟨qFinish h pc (qActive g) (filter_subset _ _) f (qRichRows g c) r,f⟩
-- Each choice consists of a vertex in a deleted cell and a pristine
-- vertex in a different cell through it.
private def qOpt (i : ℕ) :=
  (qM i).flatMap fun x =>
    ((qC x).filter fun j => j != i).flatMap fun j =>
      ((qM j).filter fun y => y != x && qPr y).map fun y => (x,y)

private abbrev QL := List ℕ
private def qStops (i x y : ℕ) : List QL :=
  ((((qC x).filter fun j => j != i) ++ qC y).map fun j => [j]) ++
  ((((qC y).flatMap qM).filter fun z => z != x && z != y).map fun z =>
    (qC z).filter fun j => !(qC y).contains j)

private def qForced (R : Qt) :=
  ∀ i ∈ R, ∀ p ∈ qOpt i, ∃ a ∈ qStops i p.1 p.2, ∀ j ∈ a, j ∈ R

private def qDel (G : QF) := qI.filter fun i => qCell i ∉ G

private lemma qDeleted (s : G ⊆ qBase) (c : G.card = 166) : (qDel G).card = 7 := by
  have incl : qDel G ⊆ qI := filter_subset _ _
  have e : (qDel G).image qCell = qBase \ G := by
    ext A
    constructor
    · intro h
      obtain ⟨i,m,rfl⟩ := mem_image.mp h
      exact mem_sdiff.mpr ⟨mem_image.mpr ⟨i,incl m,rfl⟩,(mem_filter.mp m).2⟩
    intro h
    obtain ⟨h,g⟩ := mem_sdiff.mp h
    obtain ⟨i,m,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨m,g⟩,rfl⟩
  rw [← card_image_of_injOn (qInj.mono incl),e,card_sdiff_of_subset s,
    show qBase.card = 173 from (card_image_of_injOn qInj).trans (card_range _),c]
private lemma qForcedAt (h : QCfg qD G K) (s : G ⊆ qBase)
    (core : qCore qD G K) (f : qFog qD G K = ∅)
    (d : i ∈ qDel G) (m : (x,y) ∈ qOpt i) :
    ∃ p ∈ qStops i x y, ∀ j ∈ p, j ∈ qDel G := by
  simp only [qOpt,List.mem_flatMap,List.mem_map,List.mem_filter,bne_iff_ne,Bool.and_eq_true,
    Prod.mk.injEq] at m
  obtain ⟨r,xi,j,⟨jx,ji⟩,w,⟨yj,yx,py⟩,er,ew⟩ := m
  subst r w
  obtain ⟨u,v⟩ := mem_filter.mp d
  have xd := (qMut u (List.mem_toFinset.mpr xi)).1
  obtain ⟨a,xj⟩ := (qCC xd).2.1 j jx
  have yj : y ∈ qCell j := List.mem_toFinset.mpr yj
  obtain ⟨yd,jy⟩ := qMut a yj
  have miss : qCell i ∈ fStar qBase x :=
    mem_filter.mpr ⟨mem_image.mpr ⟨_,u,rfl⟩,List.mem_toFinset.mpr xi⟩
  by_contra bad
  have keep (k : ℕ) (b : k ∈ qI) (g : k ∈ qC x ∧ k ≠ i ∨ k ∈ qC y) : qCell k ∈ G := by
    by_contra e
    have t : [k] ∈ qStops i x y := by
      apply List.mem_append.mpr
      left
      exact List.mem_map.mpr ⟨k,by simpa only [List.mem_append,List.mem_filter,bne_iff_ne] using g,rfl⟩
    exact bad ⟨[k],t,by simpa using (show k ∈ qDel G from mem_filter.mpr ⟨b,e⟩)⟩
  have two : (fStar G x).card = 2 := by
    have eq : fStar G x = (fStar qBase x).erase (qCell i) := by
      ext A
      constructor
      · intro t
        obtain ⟨g,xa⟩ := mem_filter.mp t
        exact mem_erase.mpr ⟨by rintro rfl; contradiction,mem_filter.mpr ⟨s g,xa⟩⟩
      intro t
      obtain ⟨n,t⟩ := mem_erase.mp t
      obtain ⟨b,xa⟩ := mem_filter.mp t
      obtain ⟨k,r,rfl⟩ := mem_image.mp b
      exact mem_filter.mpr ⟨keep _ r (.inl ⟨(qMut r xa).2,fun e => n (congrArg qCell e)⟩),xa⟩
    rw [eq,card_erase_of_mem miss,(qStarAt xd).2]
  have three : (fStar G y).card = 3 := by
    have eq : fStar G y = fStar qBase y := by
      apply Subset.antisymm (filter_subset_filter _ s)
      intro A t
      obtain ⟨b,ya⟩ := mem_filter.mp t
      obtain ⟨k,r,rfl⟩ := mem_image.mp b
      exact mem_filter.mpr ⟨keep _ r (.inr (qMut r ya).2),ya⟩
    rw [eq,(qStarAt yd).2]
  have ok : qPerfect qD G K y := by
    apply qPerf h (qActive s) (mem_filter.mpr ⟨yd,py⟩) three _ (by simp [f])
    intro z t
    by_cases zx : z = x
    · rw [zx,two]
    by_cases zy : z = y
    · rw [zy,three];decide
    obtain ⟨A,b,za⟩ := mem_biUnion.mp t
    obtain ⟨ag,ya⟩ := mem_filter.mp b
    obtain ⟨k,r,rfl⟩ := mem_image.mp (s ag)
    have zd := (qMut r za).1
    have q : ((qC z).filter fun a => !(qC y).contains a) ∈ qStops i x y := by
      apply List.mem_append.mpr
      right
      refine List.mem_map.mpr ⟨z,List.mem_filter.mpr ⟨?_,by simp [zx,zy]⟩,rfl⟩
      exact List.mem_flatMap.mpr ⟨k,(qMut r ya).2,List.mem_toFinset.mp za⟩
    by_contra! short
    apply bad
    refine ⟨_,q,?_⟩
    intro l p
    simp only [List.mem_filter,qNot,List.contains_iff_mem] at p
    obtain ⟨w,g⟩ := (qCC zd).2.1 l p.1
    refine mem_filter.mpr ⟨w,fun gl => ?_⟩
    have n : qCell l ≠ qCell k := fun e => p.2 ((qInj w r e).symm ▸ (qMut r ya).2)
    have c : 1 < (fStar G z).card := one_lt_card.mpr ⟨qCell l,mem_filter.mpr ⟨gl,g⟩,
      qCell k,mem_filter.mpr ⟨ag,za⟩,n⟩
    omega
  exact qForbid h core ok (mem_filter.mpr ⟨keep _ a (.inr jy),yj⟩) xj yx.symm two
-- Guided search. At a node read an index in the held deletions and
-- an index in qOpt. The stream only selects a clause, never a branch.
-- All ways of satisfying that clause have to be discharged. A zero
-- return indicates failure. Otherwise return the unused code.
private def qPick (c : ℕ) :=
  if c % 2 = 0 then 0 else if c % 4 = 1 then c / 4 % 16 else c / 4 % 128
private def qRest (c : ℕ) :=
  if c % 2 = 0 then c / 2 else if c % 4 = 1 then c / 64 else c / 512

private def qBlock (m : ℕ) : QL → ℕ
  | [i] => m ||| 2^i
  | _ => m

private def qPush (h : QL) (p : QL) := (p ++ h).dedup
private abbrev QRun := ℕ → QL → ℕ → ℕ

private def qSteps (f : QRun) (h : QL) : List QL → ℕ → ℕ → ℕ
  | [], _, c => c
  | p::ps, m, c =>
    if p.any m.testBit then qSteps f h ps m c
    else
      let r := f m (qPush h p) c
      if r = 0 then 0 else qSteps f h ps (qBlock m p) r

private def qRun : ℕ → QRun
  | 0, _, h, c => if h.length > 7 then c else 0
  | n+1, m, h, c =>
    if h.length > 7 then c else
    let a := qPick c
    match h[a/12]? with
    | none => 0
    | some i =>
      match (qOpt i)[a % 12]? with
      | none => 0
      | some (x,y) =>
        if h.length = 7 then
          if (qStops i x y).any (fun p => p.all h.contains) then 0 else qRest c
        else qSteps (qRun n) h (qStops i x y) m (qRest c)
private def qHeld (R : Qt) (h : QL) := h.Nodup ∧ ∀ i ∈ h, i ∈ R
private def qBan (R : Qt) (m : ℕ) := ∀ i ∈ R, ¬m.testBit i = true

private lemma qBlocked (m : ℕ) (p : QL) (b : qBan R m)
    (n : ¬ ∀ i ∈ p, i ∈ R) : qBan R (qBlock m p) := by
  rcases p with _|⟨a,_|⟨b',p⟩⟩
  · exact b
  · intro j r
    simp only [qBlock,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq]
    rintro (e|rfl)
    · exact b j r e
    exact n (by simpa using r)
  exact b

private def qFails (R : Qt) (f : QRun) :=
  ∀ m h c, qBan R m → qHeld R h → f m h c = 0

private lemma qStepsFail {f : QRun} (fail : qFails R f) (h : QL)
    (ps : List QL) (m c : ℕ) (b : qBan R m) (d : qHeld R h)
    (e : ∃ p ∈ ps, ∀ i ∈ p, i ∈ R) : qSteps f h ps m c = 0 := by
  induction ps generalizing m c with
  | nil => simp at e
  | cons p ps ih =>
    rw [qSteps]
    by_cases t : ∀ i ∈ p, i ∈ R
    · have u : ¬ p.any m.testBit = true := by
        intro a
        obtain ⟨i,w,y⟩ := List.any_eq_true.mp a
        exact b _ (t i w) y
      have q : qHeld R (qPush h p) := by
        refine ⟨List.nodup_dedup _,?_⟩
        intro i w
        rcases List.mem_append.mp (List.mem_dedup.mp w) with r|r
        · exact t _ r
        exact d.2 _ r
      rw [ite_eq_right u]
      simp only [fail _ _ c b q,ite_true]
    have ex : ∃ a ∈ ps, ∀ i ∈ a, i ∈ R := by
      obtain ⟨a,r,s⟩ := e
      rcases List.mem_cons.mp r with rfl|u
      · exact (t s).elim
      exact ⟨a,u,s⟩
    split
    · exact ih _ _ b ex
    dsimp only
    split
    · rfl
    exact ih _ _ (qBlocked m p b t) ex

private lemma qFail (r : R.card = 7) (p : qForced R) (n : ℕ) :
    qFails R (qRun n) := by
  induction n with
  | zero =>
    intro m h c _ d
    have z := card_le_card (show h.toFinset ⊆ R from fun _ a => d.2 _ (List.mem_toFinset.mp a))
    rw [List.toFinset_card_of_nodup d.1,r] at z
    rw [qRun,ite_eq_right (not_lt.mpr z)]
  | succ n ih =>
    intro m h c b d
    have z := card_le_card (show h.toFinset ⊆ R from fun _ a => d.2 _ (List.mem_toFinset.mp a))
    rw [List.toFinset_card_of_nodup d.1,r] at z
    rw [qRun,ite_eq_right (not_lt.mpr z)]
    dsimp only
    split
    · rfl
    rename_i i a
    split
    · rfl
    rename_i x y u
    have e := p i (d.2 _ (List.mem_of_getElem? a)) (x,y) (List.mem_of_getElem? u)
    split
    · rename_i eq
      have full : h.toFinset = R := eq_of_subset_of_card_le
        (fun _ v => d.2 _ (List.mem_toFinset.mp v))
        (by rw [List.toFinset_card_of_nodup d.1,eq,r])
      obtain ⟨t,k,g⟩ := e
      apply ite_eq_left
      refine List.any_eq_true.mpr ⟨t,k,List.all_eq_true.mpr ?_⟩
      intro a q
      exact List.contains_iff_mem.mpr (List.mem_toFinset.mp (by rw [full];exact g _ q))
    exact qStepsFail ih _ _ _ _ b d e
-- Partition the seven deletions by the first deleted index in a
-- fixed order. Every earlier index is known to be retained.
private def qSweep : List (ℕ × ℕ) → ℕ → Option ℕ
  | [], m => some m
  | (i,c)::l, m =>
    if qRun 7 m [i] c = 0 then none else qSweep l (m ||| 2^i)

private def qEnd (m : ℕ) :=
  ∀ R : Qt, R ⊆ qI → R.card = 7 → qForced R → qBan R m → False

private lemma qStep (l : List (ℕ × ℕ)) (m n : ℕ) (ok : qSweep l m = some n) :
    qEnd n → qEnd m := by
  induction l generalizing m with
  | nil =>
    rw [qSweep,Option.some.injEq] at ok
    rw [ok]
    exact id
  | cons a l ih =>
    obtain ⟨i,c⟩ := a
    rw [qSweep] at ok
    split at ok
    · contradiction
    rename_i nz
    intro e R s d f b
    have a : i ∉ R := fun h => nz (qFail d f 7 _ [i] c b ⟨by simp,by simpa using h⟩)
    exact ih _ ok e R s d f (qBlocked m [i] b (by simpa using a))

private lemma qDone : qEnd 11972621413014756705924586149611790497021399392059391 := by
  intro R s d _ b
  have h : (List.range 173).all (Nat.testBit 11972621413014756705924586149611790497021399392059391) = true := by decide +kernel
  obtain ⟨i,a⟩ := card_pos.mp (show 0 < R.card by rw [d];decide)
  exact b i a (List.all_eq_true.mp h i (List.mem_range.mpr (mem_range.mp (s a))))
-- Split the largest first-level cases before kernel evaluation.
private def qLoc (m i : ℕ) (l : List QL) :=
  ∀ R : Qt, R.card = 7 → qForced R → i ∈ R → qBan R m →
    (∃ p ∈ l, ∀ j ∈ p, j ∈ R) → False

private lemma qStart (m n i x y : ℕ) (l : List QL)
    (a : (x,y) ∈ qOpt i ∧ qStops i x y = l ∧ m ||| 2^i = n)
    (v : qLoc m i l) : qEnd n → qEnd m := by
  intro z R s d f b
  by_cases u : i ∈ R
  · exact v _ d f u b (by rw [← a.2.1];exact f i u (x,y) a.1)
  apply z R s d f
  rw [← a.2.2]
  exact qBlocked m [i] b (by simpa using u)

private lemma qCase (c : ℕ) {m i : ℕ} {p : QL} {l : List QL}
    (ok : p.any m.testBit = true ∨ qRun 6 m (qPush [i] p) c ≠ 0)
    (t : qLoc (qBlock m p) i l) : qLoc m i (p::l) := by
  intro R r f u b e
  have n : ¬ ∀ j ∈ p, j ∈ R := by
    intro d
    rcases ok with h|h
    · obtain ⟨k,v,w⟩ := List.any_eq_true.mp h
      exact b k (d k v) w
    apply h
    apply qFail r f 6 _ _ _ b
    refine ⟨List.nodup_dedup _,?_⟩
    intro j v
    rcases List.mem_append.mp (List.mem_dedup.mp v) with a|a
    · exact d _ a
    simpa only [List.mem_singleton.mp a] using u
  obtain ⟨y,k,z⟩ := e
  rcases List.mem_cons.mp k with h|h
  · exact n (h ▸ z)
  exact t R r f u (qBlocked m p b n) ⟨_,h,z⟩

private lemma qNil (m i : ℕ) : qLoc m i [] := by
  intro _ _ _ _ _ h
  simp at h
set_option maxHeartbeats 35000000 in
private lemma qFirst0 : qEnd 10141204801825835211973625643008 → qEnd 0 := by
  apply qStart _ _ 103 69 48 [[3],[149],[3],[61],[162],[83,163],[14,169],[36,152],[17,72],[30,87]] (by decide +kernel)
  refine qCase 45655809475118874502189463326184766989660258541340061450035162880641298744165880865282470067419344589861956799405094230822160312501708295971838477782726678953568413706147731045039761357187255515956810528414152426748593969576183166650983770049817264532486116037352014868398447606939532919742659973887325685639805302157904068658147332405999927927032949938181188059648674412583155597425258215120459297224511005913683066535777195555286152614495582393159864545928912273856296409451771282200531499688504464878949711686931186933613189694904387570723510379677515753400379284274941948545716846916557220660339390077620525652148778581551852668122312516309895900459523627045194006736390748356876859472326122823498794350076187574544829079260621979709446587249557797383208147972192592608947342680920326128963310941860590919401194151504463906308922605753929962615878681366597018314978734222070427274973195171072318622833958204456042267487588351560780403421620258613415469163748878417288879132073154395925821159471602745631520134003827695465213848529685292715331728396759685311182623729302479962818367345442569110433344331723498277579291710764876657499417348631600403633229282982590076941449631928610 (by decide +kernel) ?_
  refine qCase 233032043625901166587656573553994258659162334260446299053920138995177178635416164963052771988432783324590633331161870226247377514659667872582668160067313345091093752020831014335255281722973833302036729278757142273418136152812917222633716252276557858696597527705829495214046617014196482481079570386518114681633775502688998335692852983719355361396113519353379619992460867997154840819039640751857317407451673017782728437769037116926002807016547682239223236068011571997327072501305188676044388093203479072499839316413264514453596711130386316116399025303306776568471754444000070052084420986252446737244734731227111074951736150777370634116401850489765851114689619641165235206959074199443531460977806079530119705941949795057496208740370838859829261403721769159720112592498009723028683608652997277775818634913079831451976200188231106108926978046571352328821569504434487942798732530807352754312077009660572874730678108023154060349856502525941377716225994208152947033537540890884141085228463390794726389834174202805958694388740527976778476689031178314294210318117639736734987024729944107990087186942307146193066465227486002463678106752707587398934348108358708833446973473897503592369687593035795504281565148394270210126451989069131606842736591422781122347772162393250301239890102738976430995753105874821080553852722035112899666241540453859884846499896407466401758482454155048047295603633165050351953 (by decide +kernel) ?_
  refine qCase 0 (by decide +kernel) ?_
  refine qCase 9699040093682784184433959209621285798530041099217617960130567830081054798060014950592082764498644595559663302182729414872689372060287959751991650603707146312463316715558208059465262637668203959463081172257504863969322612762344836840896240073569803096749250535403661159695532276151430022091515198276358495897323746046586881602162527691012209218279101799113599036720365917671806270141365614210535216855121182866569087858232263207562551721212496069053671152588217430364710394212074719456631309720281314232698257835574247726629969676502756447336323990170745005415594485598462944663557378933289223342798389264404864670740392586090102155387907085966786838898477773563776075843463895223326142117549452917787724010315024987072025589941509960370657868461986368613730452259549789571401167504103119227340746921626803698699297113286796042186509986733227172024082585693410770684697326116490644861632833497928261 (by decide +kernel) ?_
  refine qCase 445173443250913385855606272992010972844265049479048949456972463162569595826707046107683424992625880742094480319465768803685313238114090269002737481203049923682352052947619342929654918284230752206705854573591694209209433108143829827099446043202279724168618831901215101286232518153725256242304753012957842124064410371079865456920539092992934935540831100228936512240302376970440646847579658754751638113520779971511772894593240369496056569678920602140452519095232512493700020164121526841651375866101736090907563190768421561531834619533894014345146201463070035318595399178964477311899000605241938645 (by decide +kernel) ?_
  refine qCase 277614334721839481249191595751815668374758860988915258840081476650687940318038823683737725487567259020927057256059960951378506226431026046419937472847010480586921014196358842994195882887533873069331269191711075297966239445378980899526851127 (by decide +kernel) ?_
  refine qCase 757479923810892197594763492828757402144259118246968717598728886318179144981931626797019861536487104690275430308182902690863953583720263182771448704753193813646325058381194384061310503787444700357223 (by decide +kernel) ?_
  refine qCase 2614658419998913295430631771757081490394459763069657064034936770069406531747239724275549720772416828407672161283673605151159688908704252764073447144897642075300014906262133138147211188534616272750682727 (by decide +kernel) ?_
  refine qCase 3696652375646865449512101545447502974538622773973557149934441093878984943327950563957294976981298254553149407426838015919076015472389362836835692010091577029936483499385884487032006071149079963297587814882544452519220048064775181841250891 (by decide +kernel) ?_
  refine qCase 2407319604635017601924516366734552540349427879506868441938433247682429772219865329734837673977369119117912782893631887448994771364702848255754884722303594051347772785210672966938501735 (by decide +kernel) ?_
  exact qNil _ _

set_option maxHeartbeats 35000000 in
private lemma qFirst1 : qEnd 10141204801825835211973659197440 → qEnd 10141204801825835211973625643008 := by
  apply qStart _ _ 25 62 137 [[91],[141],[55],[103],[141],[101,168],[96,128],[3,149],[19,127],[26,75]] (by decide +kernel)
  refine qCase 22858985093932021765552760105345687750071261026752891504798840946878502148000523648116247432652019565773555752431045079455709342629005205098478606244537906174005298487584741126604784888536497758954239927712929781464901456676272483134281510311783644575283836576582240227327638613950340617290792790857360056765601810392443614245937393030920171743191342521197360257113731971626499805205091457370311821375180859198231160347854103575147995545032405118449072960788790175208719495195220068975484811456572789909480480705652065408234396546142987500082430732865415586697422984528755845582358656035832704964654545165573831178139307029055311670154840873290798476132316163030431167395619749596777671452584842895699810476079198115385082378351111579528586179117706142360111864679323596078829152349892645348623451533550294019921162525371685150696867992412447164913927847898878855284007950821288238263399151652233281274215236471598276129163449405854716837686026095728838169111711890409838902297282285110877091955722281413379853467470096396767238692123151191638020243135392174908193717966379239083692565517883241 (by decide +kernel) ?_
  refine qCase 3333847202284232814744225818731963946403561153187070841903910117910474846241174943377592414522834457263085742942200483074275896240091027650143938156941746631989687709376753031689687144976009645160639376825249987202868717138324153723262668819006785662460665233888846774836137941332092287186341151647387500502775690909728871353205201650691701563613387399899132016766053552290832577155013463631623923742264227907695216251749127409756840179180414839153519675058505823901967468002742016336951314346598834101073399504104669706753702123917507196077796462563436793059783084448834304517553187112493254216404329053366194025294608320400128667379873979760060275882012509228942847241720111903592822796613070717931297084071582316211358890308963914640768091640756808807577197588966143599181548171198125149834921846995833063287424766037019800234244808479329 (by decide +kernel) ?_
  refine qCase 59817546220899913621363674381377205171288823250927483755175385135077811250705326854634511490152411479313543668162635930720330750777494763593386929454909340272539470099159534368674611464262563351579772432825347367035744051136243367625222832042109808961568335230957563526068890598409327534256211326849529332550531794547103896958211521082150381616544011016526393852574240062105908690805196386760141429617566622519114863109408148667274320687821633514663443713250180686242907721783847973188620859094722090734825 (by decide +kernel) ?_
  refine qCase 0 (by decide +kernel) ?_
  refine qCase 0 (by decide +kernel) ?_
  refine qCase 15732218732749625519722040565041061700552529861239656318447691240798993077038410266245674539716499805329705912841352182853899098443378284265655765684745953147263969390633872919567548925760529186080302026275666105140112259072661234129 (by decide +kernel) ?_
  refine qCase 59384674667279486607097504608051339366923163177585816691251491216660631462565612064478500234945339476425586091710204134230187213858769747857665863538295 (by decide +kernel) ?_
  refine qCase 3375627936024974038372311071150157777822451011338425193892163225500615381788511879365003672884775316049727264873525838496310195847078718071 (by decide +kernel) ?_
  refine qCase 432080375811196676911655818407182179107714352566358849813099494929941535765521737057113306223189323458834649937648004790540435687195496262263 (by decide +kernel) ?_
  refine qCase 105488371601063082953742738488042531114535135971724597276085452669747528086976428365366064621148649584699791191714036295714983280916638327 (by decide +kernel) ?_
  exact qNil _ _

set_option maxHeartbeats 35000000 in
private lemma qFirst2 : qEnd 10141204801825871240770678161408 → qEnd 10141204801825835211973659197440 := by
  apply qStart _ _ 55 137 62 [[103],[141],[25],[91],[141],[80,170],[81,131],[45,136],[16,168],[26,75]] (by decide +kernel)
  refine qCase 0 (by decide +kernel) ?_
  refine qCase 775417206999768071767037618138367865026308673428235171056953717070973373803823281107298297815248558760146111548131743304644642224197834305575080872763164532618947956259072565381516033130567713739281316681580219523170218407015281143760976718907084245822283320618962910668283274913492525922215289045920295738584675339151883568909428425325580711504496485511150944582804418668436861691624461096326308434002442608834672047953426093998786486053210538770118897990480094243834335040917548011649682809772093141376327078664215765089154641938185932092946768090503643469415630327491741773466579407011150694851383368365370066049275447642952191817886068725794148419405454534893914206264087017383589477179834356686942357442358891746007433694956498657289949827934087233322394286251506167895964849530657657601998126187308353442689333022305079096745794630330506020218097541471422658402993490402451017066250779003426488123410326172831349558929 (by decide +kernel) ?_
  refine qCase 0 (by decide +kernel) ?_
  refine qCase 2844570583800309242222019018408019828052798064426686761811303066451428614310592002482004751343280085198037185600631741139535174000323356077581575101349776238357122654714942078914775047503031235469485234302828534249171697755688356378028211374521222132591475012920673117007605840626145553420896240999558570820666930116230656186422359015636215937039433367454684800892736167878766696839156422317788681651057244635954053513759357350644106522869244867623390833286576695519236053207869144759508259153856112223697646171294418932660241146834096053857576711907704410329 (by decide +kernel) ?_
  refine qCase 0 (by decide +kernel) ?_
  refine qCase 7483182992702026351053364278799783797865058880542373802836899498077063947679245115982480048973692525523956594562955107979340946847456759141502903305429481937004171 (by decide +kernel) ?_
  refine qCase 217789288777581044443571884781096041835943946467719053059327598103477077551639631167217246212953726249399892293304767645897723974488542814489126568814219 (by decide +kernel) ?_
  refine qCase 217789288777581044443589377910798245020135745151157303751189018909847002220308832479947257588639303444170641954178696637568775266343883755163205159446155 (by decide +kernel) ?_
  refine qCase 425370094862281766927912221339396080315664761237985284280743208468281627080738650866209669591001316702139324004967250131051238117727288713485366945419 (by decide +kernel) ?_
  refine qCase 2295675663512239297375283962842713387023382158642254963957619780661061542397009421297954590161235192277431606960640266121866624758012118066775308299130425408673136687228624806531 (by decide +kernel) ?_
  exact qNil _ _

set_option maxHeartbeats 35000000 in
private lemma qBatch0 : qEnd 10143680681904442001320476409856 → qEnd 10141204801825871240770678161408 :=
  qStep [(91,105873201264195768202700242526542027067391027314404333048953751058714967748471243976245238158097312551994745748466441249436041463681032416258764317350398971058040522407857114441537956629622448509849745282988898690132355290991262440215078640447967214630993033691381425902570604187644920025189267829805808201206802931705233349713249026192961920195714366418637723508030794252723931817069703723305165422354918615147011991215957514318072569785188653821732642215398608679173220281445339157046901975482692580821579352647807511868117917747941919283742469617756738582781638320881589475879240705210977648945937679716349022073362765347474276806638161667679461258073186323832517871298743493087157231677913962064988785207313220242153855619591241981965672380459997263263651511208743035128568259661930489572012348141943943790392367703555077210249940335893560974810682754550548725977928268617884161048803536099306849556059582257743057214473779859319818857599723484577142622675990786783095885607269644108032528160371538964059863220347262905940694291311580994202832889731969001112223624013552375651008828636742907051100627908059655257305448211925028577742123552090710822504910657406846558907049962383261215473782663282878716757504688819147744125325861580594243322095020744471508484825670225798613006616057974378213832306362906457504437739341826316941968946826400669701687509643877120162241847333897894469733735355050803356592611314973108374528658114137680901526025931567975124390295397592222261094650534934188489156735552818626966081190037403997)]
    _ _ (by decide +kernel)

set_option maxHeartbeats 35000000 in
private lemma qBatch1 : qEnd 12678981882360900804313882820608 → qEnd 10143680681904442001320476409856 :=
  qStep [(101,78982438726168593501941468687649115896045909620916009733612042370234987386978982074384095284456189738946191395340727733429210225994378826791456729699934022264404477037139296736361794254191741670568779820576989012451025689082563000078960066172832980200034498705742811514748403583165017699835717806457621819721832585327725090438023687841790266077296441668646242811090534168934787006001730671953855897742339340940314097233082406184741217747973813180041453400263124508750816165705648913624049048692521773554079006769327034501264912097600046250741058023527693312586663755141698969564908238156268000146957844086349969723932689681989846565149262130417117992985327197514199925887352586764165370388567421582434360654013086634191870308647903740352819661093946479827689251514545630022711065315327208823190891741853219470071471951198087054767558650340624218082815788901491727243453456272813475129613173853355350734800069845452463217948530018364913889258278456276830011932320305259587672475929076375669111945598536163753677642448947549666741956034690700114547354296938743576174023982712486118047732533293695257455556815765678070189566037277554638309308872990663371869123544027571666367246746910233694926649233028333782439690418084659569125732050876360073000322593402197777423534798702406974326059283755533382538788528869093267930612968667717)]
    _ _ (by decide +kernel)

set_option maxHeartbeats 35000000 in
private lemma qBatch2 : qEnd 12678981882360900804313882886144 → qEnd 12678981882360900804313882820608 :=
  qStep [(16,468538785717836342223460911851891727737193149482257047658078316179528620229078033147149042050053944303150371281540643644102310938286719234499265354122864938115387649738211885976738120234525386136553442073652860889982451702488874656005251781074053172665311082262976048844286716089487933316606670590214381322318504501204308147243670924974915846385982793223790418535891920795382113152822946142195715082657807785202841196907731588538110953729335534853813990519069764279338767430893411113358629261234505193891928461176416168711438240139385280941313759474108383134848525505551307323628964029793130763245297853219652047149800310942542087078563029131138614668712524934905373106633436289985621649912327900532108798696461821680001711235536331197735755137691932596151474082133)]
    _ _ (by decide +kernel)

set_option maxHeartbeats 35000000 in
private lemma qBatch3 : qEnd 374144421944304296889150191749694137917277802135552 → qEnd 12678981882360900804313882886144 :=
  qStep [(168,8395258211709963599324965464552600429587984995504084138553225275354765909371938075754637734984628347483083259724341931322354814661946362256980712908004763146236620273746529874614176371300923255724966108663457731274457046610083797687460939154508666214232929315746796725782528194605664504864553771616979767714736759636070104095402884384007845570911818837153339023969153739719140067962112303937191957757143626354969351946468019024964950642091423289719515919280174803016030231164841890537506638822799547809199505984143142660523731489561192532654811806117289078088975664211297699156685842051646354922262314592908980524140932922096847877610229854610828736809615544737919473054815344875198634409794224851213009979050213451430704168241467079609184116783894899410815006708373283736814984127072970830364810661791645168350331150477335167723483341957448763640034726327064396658245),
    (141,74417411410695128203481894538923269864475759812620648515612297280510739267634526829458024151565216335021519593716067401425869474282214812844629920560445363659264243457498767515897453671902195747973110010907742781184874086987185851039333477720740047534641462301758548810811025197257973710282433606333549891168859235543784259315614421824471415056175566004445)]
    _ _ (by decide +kernel)

set_option maxHeartbeats 35000000 in
private lemma qBatch4 : qEnd 374150130935080437640657564594843635910526290165760 → qEnd 374144421944304296889150191749694137917277802135552 :=
  qStep [(152,72282225922977997964757003053522689514632689452417085988109647577510118747221885652710593820356422428914434288652759460845770590174570709729312348904891961383377559770703383171123901404617088954522978184320049680458827063164538646012320893737173498399136211647916243285324142781843773495179038383554660258515418365797442746949852099018920005838146445683937967928252519445561505621414166231646097389437581414645784268900768500359219587682889),
    (75,40945329625342345019581980424484490568152159541234540682109984036307405214762281213966290726117314042731113153534578680928170979561030425250459903404042125264798134328474500131305347895152523433511922136137),
    (26,3591229487226786277003892544306645502679392433815270228140632643967945),
    (60,8514528868315371289841658609114253041412965740869038595860046950431390711224606792400704251026463883072850778950526534658340584563865771492189894337485873679775486361988258188735829300355755910282254117236058550875417255173955093803971886859929388693275709054121060166414719216716782860759332686223083949444984138375964790668595333968822098714165415812618698427089162597259133955451290805303875222717100847701434269256772380541099878703728293234081896205349673202876035279858792143845980252578099436466785),
    (122,1649535412148171034134730078577971096279377273179373715193831125)]
    _ _ (by decide +kernel)

set_option maxHeartbeats 35000000 in
private lemma qBatch5 : qEnd 374161548916622085319864496879034317463874344912896 → qEnd 374150130935080437640657564594843635910526290165760 :=
  qStep [(31,738667790162374323247567002224495754186776420525012856110054250949384773262582255296537574574753304091358635637580742790529998042483594557063606232520186690739520874052740003782298715070377567016399145834737169913473522715766880759399622463967096213360898473482620323908281891295403119081047864192484687423163732136856811830571789402635581480197481542162070941133037813731187774281549),
    (83,11211262248232889708538684112517889397426464767096528443145157586025949012547156638935048898239027848918346432645327889347794582736958207232160143902123009790073133029522633021792165487267724019690101648868854308805),
    (153,24664650293085147464958534250837766048106597324634759542907482063569534658822550365887072522116238111838521874779066039558986651495061302215143029888806824384145193464206461188853499828070963002433255117445008608732086570229981),
    (11,4210858828912118139896571532561556857839018100357780795861868589705018490688764112433617742436836130790077798523608390294747487513428268497784498802574455629317585156852862718015257562940514226678355465225369104455306203596453612903312934614632997508881746965846777149520098566248668530142204106653170075408153947753866527782485),
    (97,114400531678421939306251471771299198305489085416633873987565242502150442137536939532468203069251915912156177620718166963751978980064491080285589887052652261),
    (35,819735392395125074966613578390187838424039963714951606366730665184024732142653134401781512709770858851275713415143857625)]
    _ _ (by decide +kernel)

set_option maxHeartbeats 35000000 in
private lemma qBatch6 : qEnd 1888278003416774258620068795792839764016814039959560 → qEnd 374161548916622085319864496879034317463874344912896 :=
  qStep [(36,73095892515144894682304243684714416864323054138686164520049795400034115157804314314080576759299429264540848143510340535680061005396172710314101375188703095809073657284723954742506098437519189074399206453280059105502095780937881900978117086749339341829392705490047321),
    (61,1480232141285037114187255679425126881),
    (145,6317345223739042775346708286432337748592724968487422456277880026444810299560028021632243912250180697782529288167572037074503916674605231239049195293732117009678593031158681574263971393085966336311196996799604610537886383444425),
    (17,7084113609765608100728222139786045302501568907755919581208982364897),
    (69,16189248186041366237079734028644583502004964259434522440261368988543198403887210977),
    (162,115836021934099664982582991916374308582262015285026238664239766443371118315455586578802392067647696933614673021311622580254713108700365218831067591867243059119333772847851066061452175079759533918454642642190763670924213843209618217715288044523131077),
    (72,223079783533612971660204859188453275295270482582178393040509639271039264757658567146948172035734464781254531358193567874997342007892677),
    (149,58571011803679191907641191302423345018670455182691461884244175858479044934612755661736037188677180593725912080979579584273357637652455832458),
    (3,169514585488173681466492625779457985847580610603964799950148502363376342599662344670556831062477),
    (163,5153463413291345235042738133),
    (43,3894260019552217457919382621103313717181781875413),
    (170,70852539361135953484137105124582635743839678670619864634269550393292443982026735300883569495685658340626425180398407325946330654800993861612055732905624933006855047002218662792114338)]
    _ _ (by decide +kernel)

set_option maxHeartbeats 35000000 in
private lemma qBatch7 : qEnd 5677682034006400585351238245786623604720041510263083 → qEnd 1888278003416774258620068795792839764016814039959560 :=
  qStep [(80,124914958708408689581707693616879352389807854742609288240636579227283797732582),
    (137,704901624209406872988878),
    (29,7314199675414757314023717918923899743578963543020665955292942501405897795074489789179022022352396545212751861336527251182675005657),
    (138,89),
    (58,1821924553980829932435517164170790842523579836550422765411541),
    (30,40670384395214021856542040059581239374606038144122772517451820944716771095416199450667530604389591192301),
    (87,78873537349801845225),
    (71,399661256212579474704786363810824145516135847404009),
    (42,96315648264552518412003326009206603495949735008713),
    (165,925005924731449427322934310730242741792003588743400775667809861605581),
    (144,209509160883264459182131966885683646460784224863842954945391218299296970166399013388984715831267641456837110142434219304025),
    (169,115085847567430495018012759757353408084159701524506400668247017271657),
    (14,81),
    (1,372172464156320312061659879334242695130403282165169223939368792217304251527107690222559927501050903410522445),
    (171,21930924617354205010829273),
    (66,107820164944267112965659127450143399905),
    (96,450168832792926860663493684531751565793343079266900909287395780285021),
    (128,143432064205),
    (44,463087236701594931971524919091665670862460263109),
    (159,2367826617277397),
    (12,497416362902035852737116102653866370047612692990811284630),
    (123,73),
    (151,11689965445023637213),
    (38,342027333822131718763946205),
    (51,930780892055502823878965392819673104339458953421),
    (93,77),
    (150,73),
    (21,1153978032203163541035411986207242322175652867286),
    (108,117445685163295540751876709727918601389305060749943106734),
    (156,81),
    (8,74949345),
    (5,21778611406),
    (70,5216077991747468169),
    (113,5564877959666768581),
    (106,1552429403459405620635022278954709),
    (139,85),
    (37,638554751998921),
    (126,163435962882928879398920669),
    (48,44679255137741),
    (158,73637581),
    (22,5115702577502669),
    (74,40869585),
    (143,41000921),
    (136,2617977466741956581),
    (45,178428548979657),
    (0,5585737094567261),
    (81,109),
    (131,97),
    (24,2),
    (77,87063370697),
    (135,2724305865)]
    _ _ (by decide +kernel)

set_option maxHeartbeats 35000000 in
private lemma qBatch8 : qEnd 11972621413014756705924586149611790497021399392059391 → qEnd 5677682034006400585351238245786623604720041510263083 :=
  qStep [(84,354293932598937194575919197),
    (155,81),
    (127,356922681619049),
    (19,101),
    (15,24273696682),
    (27,1508290905),
    (114,40606405),
    (88,81),
    (92,76090880597713),
    (49,1366267089),
    (146,73110761),
    (23,348025026637),
    (79,77),
    (64,763848176477),
    (54,85),
    (4,161427210410961),
    (78,79787977767356),
    (116,81),
    (172,81),
    (110,81),
    (59,42675406),
    (129,2720636881),
    (134,1558705745),
    (111,81),
    (10,42675406),
    (73,85),
    (109,97),
    (140,2721267626),
    (50,174161128130),
    (148,73),
    (46,97),
    (86,77),
    (120,77),
    (147,2),
    (157,69),
    (94,2),
    (99,41131985),
    (62,81),
    (107,77),
    (28,89),
    (90,93),
    (167,81),
    (67,73),
    (47,81),
    (95,89),
    (121,73),
    (68,73),
    (20,85),
    (112,73),
    (41,77),
    (117,69),
    (34,85),
    (63,69),
    (133,2),
    (166,69),
    (82,93),
    (13,101),
    (160,77),
    (56,73),
    (85,97),
    (7,69),
    (33,2),
    (32,2),
    (65,93),
    (39,69),
    (89,73),
    (100,69),
    (40,101),
    (76,69),
    (104,69),
    (6,2),
    (105,2),
    (115,73),
    (2,85),
    (57,81),
    (118,2),
    (119,77),
    (53,69),
    (124,2),
    (125,2),
    (52,2),
    (130,2),
    (18,2),
    (132,81),
    (9,77),
    (142,2),
    (98,2),
    (154,69),
    (161,2),
    (102,2),
    (164,2)]
    _ _ (by decide +kernel)

private lemma qNone : qEnd 0 :=
  qFirst0 (qFirst1 (qFirst2 (qBatch0 (qBatch1 (qBatch2 (qBatch3 (qBatch4 (qBatch5 (qBatch6 (qBatch7 (qBatch8 (qDone))))))))))))
private lemma qCellEq (i : ℕ) (a : i ∈ qI) :
    (qD.filter fun x => ∃ j ∈ range 3, qByte qTape i j = x+1) = qCell i := by
  ext x
  rw [mem_filter]
  constructor
  · rintro ⟨_,j,u,e⟩
    apply List.mem_toFinset.mpr
    apply List.mem_map.mpr
    exact ⟨x+1,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨j,List.mem_range.mpr
      (mem_range.mp u),e⟩,by simp⟩,by omega⟩
  intro m
  refine ⟨(qMut a m).1,?_⟩
  obtain ⟨r,h,g⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
  obtain ⟨p,k⟩ := List.mem_filter.mp h
  obtain ⟨j,l,w⟩ := List.mem_map.mp p
  refine ⟨j,mem_range.mpr (List.mem_range.mp l),?_⟩
  have : r ≠ 0 := bne_iff_ne.mp k
  omega

private lemma qTotal (closed : qEnd 0) (H : QF)
    (hs : H ⊆ qD.powerset) (ch : H.card = 175) (cg : (H ∩ qBase).card = 166)
    (t : fT qD H) (n : fNo qD H) : False := by
  let G := H ∩ qBase
  let K := H \ qBase
  change G.card = 166 at cg
  have g : G ⊆ qBase := inter_subset_right
  have ds : Disjoint G K := Finset.disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 (g a)
  have un : G ∪ K = H := by
    ext A
    simp only [G,K,mem_union,mem_inter,mem_sdiff]
    rw [← and_or_left]
    exact and_iff_left (Classical.em _)
  have h : QCfg qD G K := by
    refine ⟨by rw [un];exact n,by rw [un];exact t,?_,inter_subset_left.trans hs,?_,?_,ds,?_,
      sdiff_subset.trans hs⟩
    · intro A a B b ne
      obtain ⟨i,u,rfl⟩ := mem_image.mp (g a)
      obtain ⟨j,v,rfl⟩ := mem_image.mp (g b)
      exact qLinear u v (fun p => ne (congrArg qCell p))
    · intro A a
      obtain ⟨i,u,rfl⟩ := mem_image.mp (g a)
      exact (qCM u).1
    · intro x d
      exact (card_le_card (filter_subset_filter _ g)).trans (qStarAt d).2.le
    have e := card_union_of_disjoint ds
    rw [un,ch,cg] at e
    omega
  obtain ⟨core,f⟩ := qGlobal h g cg
  apply closed (qDel G) (filter_subset _ _) (qDeleted g cg)
  · rintro i d ⟨x,y⟩ m
    exact qForcedAt h g core f d m
  intro i _
  simp

theorem Conjectures.Cuts.Refute1669b5e503e95a4dc80210c1 : ¬ (open scoped Classical in
let test3 := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x ≠ y → x ≠ z → y ≠ z →
    2 ≤ (H.filter fun U => (x ∈ U ↔ y ∉ U) ∧ (x ∈ U ↔ z ∉ U)).card
let noFour := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ¬ ∃ W ∈ H.powerset, W.card = 4 ∧ ∃ m : ℕ → ℝ, (∀ x ∈ D, 0 < m x) ∧
    ∀ U ∈ W, 2 * (∑ x ∈ U, m x) = ∑ x ∈ D, m x
let D := Finset.range 171
let rel : ℕ := 1947006162945369443858205634890126033527866820221024
let S := D.filter fun x => (rel / 2^x) % 2 = 1
let tape : ℕ := 28909130065363589940378769380178242605963801500926375613279547741418311631938536238484260256027709690487399551283567147631629599043244397044646018938410129130422655221269790849745482387284177593992302011068400732346266456358572011624251469484379390577978019585792297794639172766306851433070970475199572450327100560581036369836931443663009823367666850489308542227658522616775960384338823771191503617273436925122836687897686165554685600295902662276055705833424102417353514153707000572002419421512369303731723071612667607976469312121512504160129159566222391732301699881804105496446245435927708787532072497141480383066235272006951654883818677244287573591876463442064544908689820725566321042813635790525023862872384984365209477469437552654082761542477326312394415300299280180614928859466523451196042438867661999573601358591046384559313589118685010791612177482690644788289325223573316624396764286956961629049078217186946810653386496001580964013947879229216984358693247100468101063043582858396585539198682652298622385859279541183047032969598932969369527645500652730495078761210960920143389025359258407414598973709643983404715123951543338266742966989763628411500861998516474815607682134607238429772363992932177672668267064324983964187801249230449871069150028
let cell := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 3, (tape / 2^(24*i + 8*j)) % 256 = x+1
let base := (Finset.range 173).image cell
∃ H : Finset (Finset ℕ), H ⊆ D.powerset ∧ H.card = 175 ∧
  (H ∩ base).card = 166 ∧ (∀ U ∈ H, Even (U ∩ S).card) ∧ test3 D H ∧ noFour D H) := by
  rintro ⟨H,s,c,g,_,t,n⟩
  have e : qI.image (fun i => qD.filter fun x =>
      ∃ j ∈ range 3, qByte qTape i j = x+1) = qBase := image_congr qCellEq
  apply qTotal qNone H s c _ t n
  rw [← e]
  exact g
