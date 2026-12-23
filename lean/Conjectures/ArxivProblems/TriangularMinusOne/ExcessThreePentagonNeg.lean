import Conjectures.ArxivProblems.TriangularMinusOne.ExcessThreeLoneMatch

/-! ### ExcessThreeRaisedRing -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

namespace Raised

variable {B : PhysPlane D V} {x y z u v k m : V} {H : HomotopyDiskPlane D V}
  {p : D} {a : V}

lemma list7 (ha : H.deg a = 7) (hp : H.T.vert p = a) {b : V}
    (ab : H.toPlaneTri.adj a b) : ∃ i, nbr7 H.T p i = b := by
  obtain ⟨d,hd,h⟩ := ab
  obtain ⟨j,hj,ej⟩ := rotVInv_trans H.toPlaneTri p d (hp.trans hd.symm)
  rw [hp,ha] at hj
  exact ⟨⟨j,hj⟩,by unfold nbr7; rw [ej,h]⟩

lemma around (hp : H.T.vert p = a) (i : Fin 7) : H.toPlaneTri.adj a (nbr7 H.T p i) :=
  ⟨_,by rw [vert_rotVInv_iter,hp],rfl⟩

lemma next (ha : H.deg a = 7) (hp : H.T.vert p = a) (i : Fin 7) :
    H.toPlaneTri.adj (nbr7 H.T p i) (nbr7 H.T p (i+1)) := by
  have h := rotVInv_pow_deg H.toPlaneTri p
  rw [hp,ha] at h
  have step : H.T.rotVInv (H.T.rotVInv^[i.val] p) = H.T.rotVInv^[(i+1).val] p := by
    fin_cases i <;> first | rfl | exact h
  have e : H.toPlaneTri.oppRight (H.T.rotVInv^[i.val] p) = nbr7 H.T p (i+1) := by
    unfold nbr7; rw [← step]
    unfold PlaneTri.oppRight DartTri.rotVInv DartTri.head
    rw [← H.T.vert_nextF]; rfl
  rw [← e]
  exact H.toPlaneTri.adj_head_oppRight _

lemma inject (ha : H.deg a = 7) (hp : H.T.vert p = a) (f : Fin 7 → V)
    (hf : Function.Injective f) (adj : ∀ i, H.toPlaneTri.adj a (f i)) :
    Function.Injective (nbr7 H.T p) := by
  choose g hg using fun i => list7 (H := H) ha hp (adj i)
  have inj : Function.Injective g := by
    intro i j h; apply hf; rw [← hg,← hg j,h]
  have sur : Function.Surjective g := Finite.injective_iff_surjective.mp inj
  intro i j e
  obtain ⟨l,rfl⟩ := sur i
  obtain ⟨r,rfl⟩ := sur j
  rw [hg,hg] at e; exact congrArg _ (hf e)

lemma zinj (R : Raised B H x y z u v k m) (hp : H.T.vert p = z) :
    Function.Injective (nbr7 H.T p) := by
  obtain ⟨q,hq⟩ := B.exists_dart z
  exact inject (H := H) R.hz hp _ (nbr7_inj B.toSimplePlaneTri R.dz hq)
    (fun i => (R.zrow _).mpr (nbr7_adj_center' B.toSimplePlaneTri hq i))

lemma vinj (R : Raised B H x y z u v k m) (hp : H.T.vert p = v) :
    Function.Injective (nbr7 H.T p) := by
  obtain ⟨q,hq⟩ := B.exists_dart v
  let f : Fin 7 → V := Fin.cases (motive := fun _ => V) u (Six.at6 B q)
  have ne : ∀ i, u ≠ Six.at6 B q i := by
    intro i e
    exact R.toLone.nov (B.toPlaneTri.adj_symm (e ▸ Six.adj hq i))
  refine inject (H := H) R.hv hp f ?_ ?_
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact fun _ => rfl
    · exact fun e => (ne _ e).elim
    · exact fun e => (ne _ e.symm).elim
    · exact fun e => congrArg Fin.succ (Six.inj hq R.dv e)
  intro i; rw [R.vzrow]
  cases i using Fin.cases
  · exact .inl rfl
  · exact .inr (Six.adj hq _)

lemma opposite (R : Raised B H x y z u v k m) {b : V}
    (bv : B.toPlaneTri.adj b v) (bu : B.toPlaneTri.adj b u) : b = x ∨ b = y := by
  by_contra! ne
  obtain ⟨N,hN⟩ := exists_nbr_finset' B u
  let S := N.filter (B.toPlaneTri.adj v)
  have hs : ∀ w, w ∈ S ↔ B.toPlaneTri.adj u w ∧ B.toPlaneTri.adj v w :=
    fun w => by simp [S,hN]
  have hx := (hs x).mpr ⟨B.toPlaneTri.adj_symm R.xu,B.toPlaneTri.adj_symm R.xv⟩
  have hy := (hs y).mpr ⟨B.toPlaneTri.adj_symm R.yu,B.toPlaneTri.adj_symm R.yv⟩
  have hb := (hs b).mpr ⟨B.toPlaneTri.adj_symm bu,B.toPlaneTri.adj_symm bv⟩
  have sub : ({b,x,y} : Finset V) ⊆ S := by
    intro w hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl|rfl <;> assumption
  have cn := B.lemma_common_neighbors R.uv R.toLone.nov S hs
  have card := Finset.card_le_card sub
  have xy := p3_ne (G := B) R.xy
  rw [show ({b,x,y} : Finset V).card = 3 by simp [ne,xy]] at card
  obtain ⟨l,c,r,e,_,_,_,dc,_,_,n⟩ := cn.2.2 (le_antisymm cn.1 card)
  simp only [e,Finset.mem_insert,Finset.mem_singleton] at hx hy
  have := R.dx; have := R.dy; have := R.xy; have := B.toPlaneTri.adj_symm R.xy
  grind only

lemma flank (R : Raised B H x y z u v k m) (hp : H.T.vert p = v) {i : Fin 7}
    (ei : nbr7 H.T p i = u) (j : Fin 7) (hj : j = i+1 ∨ j = i+6) :
    nbr7 H.T p j = x ∨ nbr7 H.T p j = y := by
  have n : nbr7 H.T p j ≠ u := by
    intro h
    have e := R.vinj hp (h.trans ei.symm)
    have test : ∀ i j : Fin 7, j = i+1 ∨ j = i+6 → j ≠ i := by decide
    exact test i j hj e
  have adj := ((R.vzrow _).mp (around (H := H) hp j)).resolve_left n
  have e : H.toPlaneTri.adj (nbr7 H.T p j) u := by
    rw [← ei]; rcases hj with rfl|rfl
    · exact H.toPlaneTri.adj_symm (next (H := H) R.hv hp i)
    · have h := next (H := H) R.hv hp (i+6)
      rwa [add_assoc,show (6:Fin 7)+1 = 0 by decide,add_zero] at h
  have vn := p3_ne (G := B) adj
  have := R.back _ _ e
  apply R.opposite (B.toPlaneTri.adj_symm adj)
  grind only

end Raised

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeSplit -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

structure Split (B : PhysPlane D V) (H : HomotopyDiskPlane D V)
    (x y z u v k m : V) : Prop extends Raised B H x y z u v k m where
  vk : H.toPlaneTri.adj v k
  zm : H.toPlaneTri.adj z m

namespace Split

variable {B : PhysPlane D V} {x y z u v k m : V} {H : HomotopyDiskPlane D V}
  {p q : D}

lemma vz (R : Split B H x y z u v k m) : v ≠ z := by
  have := R.dv; intro e; rw [e,R.dz] at this; omega

lemma strip (R : Split B H x y z u v k m) (hp : H.T.vert p = v) (ep : H.T.head p = k)
    (hq : H.T.vert q = z) (eq : H.T.head q = m)
    (L : List D) (short : IsShortestDartPath H.T v z L) :
    (∀ i : Fin (L.length - 1), H.T.rotV^[3] (H.T.twin (L[i.val]'(by omega))) =
      L[i.val+1]'(by omega)) ∧
    ((H.T.rotVInv^[5] p = L[0]'(List.length_pos_of_ne_nil short.1.1) ∧
      H.T.rotVInv^[2] (H.T.twin (L.getLast short.1.1)) = q) ∨
     (H.T.rotVInv^[2] p = L[0]'(List.length_pos_of_ne_nil short.1.1) ∧
      H.T.rotVInv^[5] (H.T.twin (L.getLast short.1.1)) = q)) := by
  have hv := R.hv; have hz := R.hz; have hk := R.hk; have hm := R.hm
  exact (lemma_strip H v z k m R.vz (fun e => by rw [e] at hv; omega)
    (fun e => by rw [e] at hv; omega) (fun e => by rw [e] at hz; omega)
    (fun e => by rw [e] at hz; omega) R.km hv hz hk hm R.onlyH p q hp ep hq eq L short).2.2

def Distant (H : HomotopyDiskPlane D V) (v z : V) :=
  ¬ H.toPlaneTri.adj v z ∧ ∀ w, H.toPlaneTri.adj v w → ¬ H.toPlaneTri.adj z w

lemma first (R : Split B H x y z u v k m) (far : Distant H v z)
    (hp : H.T.vert p = v) (ep : H.T.head p = k) {a b : V}
    (va : H.toPlaneTri.adj v a) (ab : H.toPlaneTri.adj a b) (zb : H.toPlaneTri.adj z b) :
    ∃ i : Fin 7, (i = 2 ∨ i = 5) ∧ nbr7 H.T p i = a ∧
      H.T.head (H.T.rotV^[3] (H.T.twin (H.T.rotVInv^[i.val] p))) = b := by
  obtain ⟨d,hd,ed⟩ := va
  obtain ⟨e,he,ee⟩ := ab
  obtain ⟨f,hf,ef⟩ := H.toPlaneTri.adj_symm zb
  have short : IsShortestDartPath H.T v z [d,e,f] := by
    refine ⟨⟨by simp,?_⟩,hd,ef,?_⟩
    · intro i; have : i.val < 2 := i.isLt
      rcases i with ⟨i,hi⟩; change i < 2 at this
      interval_cases i
      · exact ed.trans he.symm
      · exact ee.trans hf.symm
    · intro P h hs ht
      by_contra! bad
      have nn := h.1
      match P with
      | [] => exact nn rfl
      | [g] => exact far.1 ⟨g,hs,ht⟩
      | [g,j] => exact far.2 (H.T.head g) ⟨g,hs,rfl⟩ (H.toPlaneTri.adj_symm ⟨j,(h.2 ⟨0,by simp⟩).symm,ht⟩)
      | g::j::l::s => simp at bad; omega
  obtain ⟨q,hq,eq⟩ := R.zm
  obtain ⟨turn,dir⟩ := R.strip hp ep hq eq _ short
  have et : H.T.rotV^[3] (H.T.twin d) = e := turn ⟨0,by simp⟩
  have dir' : ∃ i : Fin 7, (i = 2 ∨ i = 5) ∧ H.T.rotVInv^[i.val] p = d := by
    rcases dir with l|r
    · exact ⟨5,.inr rfl,l.1⟩
    · exact ⟨2,.inl rfl,r.1⟩
  obtain ⟨i,hi,ei⟩ := dir'
  exact ⟨i,hi,by unfold nbr7; rw [ei,ed],by rw [ei,et,ee]⟩

lemma indices (R : Split B H x y z u v k m) (hp : H.T.vert p = v)
    (i j : Fin 7) (ai : nbr7 H.T p i = x ∨ nbr7 H.T p i = y)
    (aj : nbr7 H.T p j = x ∨ nbr7 H.T p j = y)
    (hi : i = 2 ∨ i = 5) (hj : j = 2 ∨ j = 5) : i = j := by
  obtain ⟨l,el⟩ := Raised.list7 (H := H) R.hv hp ((R.vzrow u).mpr (.inl rfl))
  have l1 := R.toRaised.flank hp el (l+1) (.inl rfl)
  have l6 := R.toRaised.flank hp el (l+6) (.inr rfl)
  have ne : nbr7 H.T p (l+1) ≠ nbr7 H.T p (l+6) :=
    fun e => absurd (add_left_cancel (R.toRaised.vinj hp e)) (by decide)
  have both : ∀ r, nbr7 H.T p r = x ∨ nbr7 H.T p r = y → r = l+1 ∨ r = l+6 := by
    intro r h
    have e : nbr7 H.T p r = nbr7 H.T p (l+1) ∨ nbr7 H.T p r = nbr7 H.T p (l+6) := by grind only
    exact e.imp (fun f => R.toRaised.vinj hp f) (fun f => R.toRaised.vinj hp f)
  have test : ∀ i j l : Fin 7, (i = 2 ∨ i = 5) → (j = 2 ∨ j = 5) →
      (i = l+1 ∨ i = l+6) → (j = l+1 ∨ j = l+6) → i = j := by decide
  exact test i j l hi hj (both i ai) (both j aj)

end Split

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeSplitFar -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

namespace Split
variable {B : PhysPlane D V} {x y z u v k m : V} {H : HomotopyDiskPlane D V}

lemma far (R : Split B H x y z u v k m) (h : Distant H v z) : False := by
  have vz : ¬ B.toPlaneTri.adj v z := fun e => h.1 ((R.vzrow _).mpr (.inr e))
  have P := R.toRaised.toLone.passive R.dv vz
  have T := R.toRaised.toLone.toTriple7
  have zm := (R.zrow _).mp R.zm
  obtain ⟨q,hq,eq⟩ := zm
  have h0 : nbr7 B.T q 0 = m := eq
  have neg : B.deg (nbr7 B.T q 0) < 6 := by rw [h0,R.neg]; exact .inr (.inr rfl)
  have only : ∀ i, B.deg (nbr7 B.T q i) < 6 → i = 0 := by
    intro i di
    have a := (R.zrow _).mpr (nbr7_adj_center' B.toSimplePlaneTri hq i)
    rcases (R.neg _).mp di with e|e|e
    · rw [e] at a; exact (h.2 _ ((R.vzrow u).mpr (.inl rfl)) a).elim
    · rw [e] at a; exact (h.2 _ R.vk a).elim
    · exact nbr7_inj B.toSimplePlaneTri R.dz hq (e.trans h0.symm)
  obtain ⟨p,hp,ep⟩ := R.vk
  let A := fun i => nbr7 B.T q i
  let S := fun b => b = x ∨ b = y ∨ b = v
  have cert : ∀ i b, S b → B.toPlaneTri.adj b (A i) →
      ∃ j : Fin 7, (j = 2 ∨ j = 5) ∧ (nbr7 H.T p j = x ∨ nbr7 H.T p j = y) ∧
        H.T.head (H.T.rotV^[3] (H.T.twin (H.T.rotVInv^[j.val] p))) = A i := by
    intro i b hb ba
    have za : B.toPlaneTri.adj z (A i) := nbr7_adj_center' B.toSimplePlaneTri hq i
    have za' := (R.zrow _).mpr za
    have ax : A i ≠ x := fun e => R.xz (B.toPlaneTri.adj_symm (e ▸ za))
    have ay : A i ≠ y := fun e => R.yz (B.toPlaneTri.adj_symm (e ▸ za))
    have bxy : b = x ∨ b = y := by
      rcases hb with hx|hy|rfl
      · exact .inl hx
      · exact .inr hy
      · exact (h.2 _ ((R.vzrow _).mpr (.inr ba)) za').elim
    have vb : H.toPlaneTri.adj v b := by
      rw [R.vzrow]; right
      rcases bxy with rfl|rfl
      · exact B.toPlaneTri.adj_symm R.xv
      · exact B.toPlaneTri.adj_symm R.yv
    obtain ⟨j,hj,ej,w⟩ := R.first h hp ep vb (R.keep _ _ (.inr ay) (.inr ax) ba) za'
    exact ⟨j,hj,by rw [ej]; exact bxy,w⟩
  by_cases yes : ∃ i b, S b ∧ B.toPlaneTri.adj b (A i)
  · obtain ⟨i,b,hb,bi⟩ := yes
    obtain ⟨j,hj,ej,w⟩ := cert i b hb bi
    apply P.singleton T hq neg only i
    intro l c hc cl
    obtain ⟨r,hr,er,e⟩ := cert l c hc cl
    rw [R.indices hp r j er ej hr hj] at e
    exact nbr7_inj B.toSimplePlaneTri R.dz hq (e.symm.trans w)
  exact P.singleton T hq neg only 0 (fun i b hb bi => (yes ⟨i,b,hb,bi⟩).elim)

end Split

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeSplitPatch -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

set_option maxHeartbeats 900000 in
lemma patch_contra (B : PhysPlane D V) (W : V → ℤ)
    (S H : V → Prop)
    (star : ∀ u, S u → ∃ p, B.T.vert p = u ∧ B.deg u = 7 ∧
      P3StarValid (W u) (fun i => W (nbr7 B.T p i)))
    (lim : ∀ a, -2 ≤ W a ∧ W a ≤ 6)
    (near : ∀ a b, H a → B.toPlaneTri.adj a b → 0 ≤ W b)
    (low : ∀ a b, W a < 0 → W b < 0 → a ≠ b → B.toPlaneTri.adj a b)
    (supp : ∀ a b, H a → ¬ S b → B.toPlaneTri.adj a b → 6 < W a + W b →
      ∃ t, B.toPlaneTri.adj a t ∧ B.toPlaneTri.adj b t ∧ W a + W b ≤ 6 + W t)
    (wall : ∀ a, ¬ S a → ¬ H a → W a ≤ 2)
    (score : 20 ≤ B.toPlaneTri.sigma (fun a => (W a : ℝ))) : False := by
  have big : ∀ a b l r, H a → ¬ S b → B.toPlaneTri.adj a b →
      B.toPlaneTri.adj a l → B.toPlaneTri.adj a r →
      (∀ t, B.toPlaneTri.adj a t → B.toPlaneTri.adj b t → t = l ∨ t = r) →
      W a + W b - W l - W r ≤ 6 := by
    intro a b l r h n e hl hr opp
    have := near _ _ h hl; have := near _ _ h hr
    by_contra! hbad
    obtain ⟨t,ht,ht',hw⟩ := supp a b h n e (by omega)
    rcases opp _ ht ht' with eq|eq <;> rw [eq] at hw <;> omega
  refine p3_star_contra B W S star ?_ ?_ ?_ score
  · intro d h k
    have := lim (B.T.vert d); have := lim (B.T.head d); have := lim (B.toPlaneTri.oppLeft d)
    by_cases s : H (B.T.vert d)
    · have := near _ _ s (B.toPlaneTri.adj_vert_oppLeft d); omega
    have := wall _ h s; omega
  · intro d h k
    have had : B.toPlaneTri.adj (B.T.vert d) (B.T.head d) := ⟨d,rfl,rfl⟩
    by_cases s : H (B.T.vert d)
    · exact big _ _ _ _ s k had (B.toPlaneTri.adj_vert_oppLeft d) (B.toPlaneTri.adj_vert_oppRight d)
        (fun _ => B.toSimplePlaneTri.common_nbr_of_adj_eq_opp (d := d) rfl rfl)
    by_cases t : H (B.T.head d)
    · rw [add_comm]
      exact big _ _ _ _ t h (B.toPlaneTri.adj_symm had)
        (B.toPlaneTri.adj_head_oppLeft d) (B.toPlaneTri.adj_head_oppRight d)
        (fun _ h1 h2 => B.toSimplePlaneTri.common_nbr_of_adj_eq_opp (d := d) rfl rfl h2 h1)
    have := wall _ h s; have := wall _ k t
    have := lim (B.toPlaneTri.oppLeft d); have := lim (B.toPlaneTri.oppRight d)
    by_contra! bad
    exact B.toSimplePlaneTri.not_adj_oppLeft_oppRight B.deg_ge_four d
      (low _ _ (by omega) (by omega) (B.toSimplePlaneTri.oppLeft_ne_oppRight B.deg_ge_four d))
  · intro a ha na
    have := lim a; have := lim (B.wPrev a); have := lim (B.wNext a)
    by_cases h : H a
    · obtain ⟨d,hd,hd',_⟩ := B.wall_three_sectors a ha
      have := near a (B.wPrev a) h ⟨d,hd,hd'⟩; omega
    have := wall _ na h; omega

namespace Split
variable {B : PhysPlane D V} {x y z u v k m : V} {H : HomotopyDiskPlane D V}

lemma off (R : Split B H x y z u v k m) :
    ¬ H.toPlaneTri.adj v m ∧ ¬ H.toPlaneTri.adj z k := by
  have hv := R.hv; have hz := R.hz; have hk := R.hk; have hm := R.hm
  have vk : v ≠ k := fun e => by rw [e] at hv; omega
  have vm : v ≠ m := fun e => by rw [e] at hv; omega
  have zk : z ≠ k := fun e => by rw [e] at hz; omega
  have zm : z ≠ m := fun e => by rw [e] at hz; omega
  constructor
  · exact no_homotopy_7755_star_7_55_7 H vk vm R.vz R.km zk.symm zm.symm hv hk hm hz
      (fun a h => by have := R.onlyH a h; tauto) R.vk
  · exact no_homotopy_7755_star_7_55_7 H zm zk R.vz.symm R.km.symm vm.symm vk.symm hz hm hk hv
      (fun a h => by have := R.onlyH a h; tauto) R.zm

lemma m5 (R : Split B H x y z u v k m) : B.deg m = 5 := by
  have ne : m ≠ u := fun e => R.off.1 ((R.vzrow _).mpr (.inl e))
  have h4 : B.deg m ≠ 4 := fun h => ne ((R.four m).mp h).1
  have := B.deg_ge_four m; have := (R.neg m).mpr (.inr (.inr rfl)); omega

lemma not4 (R : Split B H x y z u v k m) {a : V} (za : B.toPlaneTri.adj z a) :
    B.deg a ≠ 4 := by
  intro h
  obtain ⟨e,rfl|rfl⟩ := (R.four _).mp h
  · exact R.off.2 ((R.zrow _).mpr za)
  · have := R.m5; omega

lemma score (R : Split B H x y z u v k m) (W : V → ℤ)
    (wx : W x = 6) (wy : W y = 6) (wz : W z = 6)
    (wu : W u = 0) (wk : W k = 0) (wm : W m = -2) :
    20 ≤ B.toPlaneTri.sigma (fun a => (W a : ℝ)) := by
  have T := R.toRaised.toLone.toTriple7
  have nm := B.mem_negVerts_iff.mpr ((R.neg m).mpr (.inr (.inr rfl)))
  have e : ∑ a ∈ B.negVerts.erase m, (W a : ℝ) * B.toPlaneTri.defc a = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    obtain ⟨ne,na⟩ := Finset.mem_erase.mp ha
    rcases (R.neg _).mp (B.mem_negVerts_iff.mp na) with rfl|rfl|rfl
    · simp [wu]
    · simp [wk]
    · exact (ne rfl).elim
  rw [T.score,← Finset.add_sum_erase _ _ nm,e,wx,wy,wz,wm]
  norm_num [PlaneTri.defc,R.m5]

end Split

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeSplitJoined -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

namespace Split
variable {B : PhysPlane D V} {x y z u v k m : V} {H : HomotopyDiskPlane D V}

def flankIndex (i : Fin 7) : Fin 7 := if i = 2 ∨ i = 4 then 3 else 4

def joined (j i : Fin 7) : ℤ :=
  if i = j ∨ i = flankIndex j then 6 else if i = 0 then -2 else if i = 1 ∨ i = 6 then 0 else 2

lemma joined_ok : ∀ j : Fin 7, j ≠ 0 → ¬ (j = 1 ∨ j = 6) →
    P3StarValid 6 (joined j) ∧ (flankIndex j = j+1 ∨ flankIndex j = j+6) ∧
    ¬ (flankIndex j = 1 ∨ flankIndex j = 6) ∧ flankIndex j ≠ 0 := by
  unfold P3StarValid; decide +kernel

lemma share (R : Split B H x y z u v k m) {c a : V} (vz : B.toPlaneTri.adj v z)
    (cz : ¬ B.toPlaneTri.adj c z) (cn : c ≠ z) (cv : B.toPlaneTri.adj c v)
    (ca : B.toPlaneTri.adj c a) (za : B.toPlaneTri.adj z a) (ne : v ≠ a) :
    B.toPlaneTri.adj v a :=
  p3_common_link (G := B) cn cz cv (B.toPlaneTri.adj_symm vz) ca za ne
    (fun _ da h => R.not4 h.2 da)

set_option maxHeartbeats 1900000 in
lemma joined_case (R : Split B H x y z u v k m) (vz : B.toPlaneTri.adj v z) : False := by
  have sym : ∀ {a b}, B.toPlaneTri.adj a b → B.toPlaneTri.adj b a := fun h => B.toPlaneTri.adj_symm h
  have nd := R.nd; simp at nd
  have zx : ∀ {c}, B.toPlaneTri.adj x c → B.toPlaneTri.adj z c → v ≠ c → B.toPlaneTri.adj v c := fun {_} => R.share vz R.xz nd.1.2 R.xv
  have zy : ∀ {c}, B.toPlaneTri.adj y c → B.toPlaneTri.adj z c → v ≠ c → B.toPlaneTri.adj v c := fun {_} => R.share vz R.yz nd.2 R.yv
  have zv := sym vz
  have vm : ¬ B.toPlaneTri.adj v m := fun h => R.off.1 ((R.vzrow _).mpr (.inr h))
  have zk : ¬ B.toPlaneTri.adj z k := fun h => R.off.2 ((R.zrow _).mpr h)
  have zm := (R.zrow _).mp R.zm
  have ne : v ≠ m := fun e => by have := R.dv; rw [e,R.m5] at this; omega
  have xm : ¬ B.toPlaneTri.adj x m := fun h => vm (zx h zm ne)
  have ym : ¬ B.toPlaneTri.adj y m := fun h => vm (zy h zm ne)
  have zu : ¬ B.toPlaneTri.adj z u := fun h => R.toRaised.toLone.nov (sym (zx R.xu h R.uv.symm))
  obtain ⟨p,hp,h0'⟩ := zm
  let r := nbr7 B.T p
  have h0 : r 0 = m := h0'
  have inj : Function.Injective r := nbr7_inj B.toSimplePlaneTri R.dz hp
  have adj : ∀ i, B.toPlaneTri.adj z (r i) := nbr7_adj_center' B.toSimplePlaneTri hp
  obtain ⟨j,hj⟩ := (adj_center_iff_nbr7' B.toSimplePlaneTri R.dz hp v).mp zv
  change r j = v at hj
  have nj : j ≠ 0 := fun e => ne (hj.symm.trans (e ▸ h0))
  have far : ¬ (j = 1 ∨ j = 6) := by
    intro h; apply vm; apply sym; rw [← h0,← hj]
    exact (nbr7_adj_iff B.toSimplePlaneTri R.dz hp 0 j).mpr h
  obtain ⟨ok,step,af,an⟩ := joined_ok j nj far
  let a := r (flankIndex j)
  have za : B.toPlaneTri.adj z a := adj _
  have va : B.toPlaneTri.adj v a := by
    rw [← hj]; exact (nbr7_adj_iff B.toSimplePlaneTri R.dz hp j _).mpr step
  have am : ¬ B.toPlaneTri.adj a m := by
    intro e; apply af; apply (nbr7_adj_iff B.toSimplePlaneTri R.dz hp 0 _).mp
    rw [show nbr7 B.T p 0 = m from h0]; exact sym e
  let S := fun b => b = x ∨ b = y ∨ b = v ∨ b = a
  let W : V → ℤ := fun b => if b = z ∨ S b then 6 else if b = m then -2 else
    if B.toPlaneTri.adj z b ∧ ¬ B.toPlaneTri.adj m b then 2 else 0
  have lim : ∀ b, -2 ≤ W b ∧ W b ≤ 6 := by intro b; unfold W; split_ifs <;> omega
  have high : ∀ b, S b → W b = 6 := by intro b h; simp [W,h]
  have wz : W z = 6 := by simp [W]
  have wv := high _ (.inr (.inr (.inl rfl)))
  have wx := high _ (.inl rfl)
  have wy := high _ (.inr (.inl rfl))
  have light : ∀ b, b ≠ z → ¬ S b → W b ≤ 2 ∧ (0 < W b → B.toPlaneTri.adj z b) := by
    intro b bz nb; unfold W; rw [ite_eq_right (not_or.mpr ⟨bz,nb⟩)]
    split_ifs <;> grind only
  have off : ∀ b, B.deg b < 6 → ¬ B.toPlaneTri.adj z b → W b = 0 := by
    intro b db zb
    have := R.dx; have := R.dy; have := R.dz; have := R.dv
    have mz : B.toPlaneTri.adj z m := ⟨p,hp,h0'⟩
    unfold W S; split_ifs <;> grind only
  have wi : ∀ i, W (r i) = joined j i := by
    intro i
    have iz : r i ≠ z := (p3_ne (G := B) (adj i)).symm
    have ix : r i ≠ x := fun h => R.xz (sym (h ▸ adj i))
    have iy : r i ≠ y := fun h => R.yz (sym (h ▸ adj i))
    have iv : r i = v ↔ i = j := by rw [← hj,inj.eq_iff]
    have im : r i = m ↔ i = 0 := by rw [← h0,inj.eq_iff]
    have ia : r i = a ↔ i = flankIndex j := inj.eq_iff
    have mi : B.toPlaneTri.adj m (r i) ↔ i = 1 ∨ i = 6 := by
      rw [← h0]; exact nbr7_adj_iff B.toSimplePlaneTri R.dz hp 0 i
    simp only [W,S,iz,ix,iy,false_or,iv,ia,im,mi,adj,true_and,joined,ite_not]
  have wm : W m = -2 := by
    rw [← h0,wi]; simp [joined,Ne.symm nj,Ne.symm an]
  have low : ∀ b, W b < 0 → b = m := by intro b; unfold W; split_ifs <;> grind only
  have free : ∀ b, S b → ¬ B.toPlaneTri.adj b m := by
    rintro b (rfl|rfl|rfl|rfl) <;> assumption
  have toV : ∀ b, S b → b ≠ v → B.toPlaneTri.adj b v := by
    rintro b (rfl|rfl|rfl|rfl) h
    · exact R.xv
    · exact R.yv
    · exact (h rfl).elim
    · exact sym va
  refine patch_contra B W (fun b => b = z) S ?_ lim ?_ ?_ ?_ (fun b h n => (light _ h n).1)
    (R.score W wx wy wz (off _ R.du zu) (off k ((R.neg k).mpr (.inr (.inl rfl))) zk) wm)
  · rintro b rfl
    exact ⟨p,hp,R.dz,by rw [wz,show (fun i => W (nbr7 B.T p i)) = joined j from funext wi]; exact ok⟩
  · intro b c hb e
    by_contra! lt; rw [low _ lt] at e; exact free b hb e
  · intro b c hb hc ne; exact (ne ((low b hb).trans (low c hc).symm)).elim
  intro b c hb cz bc big
  have lb := lim b; have lc := lim c
  by_cases hv : b = v
  · subst b
    by_cases h : B.toPlaneTri.adj z c
    · exact ⟨z,vz,sym h,by omega⟩
    have sc : S c := by by_contra n; exact h ((light _ cz n).2 (by omega))
    rcases sc with rfl|rfl|rfl|rfl
    · exact ⟨y,sym R.yv,R.xy,by omega⟩
    · exact ⟨x,sym R.xv,sym R.xy,by omega⟩
    · exact (p3_ne (G := B) bc rfl).elim
    · exact (h za).elim
  have bv := toV b hb hv
  by_cases e : c = v
  · subst c; rcases hb with rfl|rfl|rfl|rfl
    · exact ⟨y,R.xy,sym R.yv,by omega⟩
    · exact ⟨x,sym R.xy,sym R.xv,by omega⟩
    · exact (hv rfl).elim
    · exact ⟨z,sym za,vz,by omega⟩
  by_cases sc : S c
  · exact ⟨v,bv,toV _ sc e,by omega⟩
  have zc := (light _ cz sc).2 (by omega)
  rcases hb with rfl|rfl|rfl|rfl
  · exact ⟨v,bv,sym (zx bc zc (Ne.symm e)),by omega⟩
  · exact ⟨v,bv,sym (zy bc zc (Ne.symm e)),by omega⟩
  · exact (hv rfl).elim
  · exact ⟨z,sym za,sym zc,by omega⟩

end Split

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreePentagon -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

variable {B : PhysPlane D V} {a b c d e : V}

set_option maxHeartbeats 1200000 in
lemma chordless_five (ab : B.toPlaneTri.adj a b) (bc : B.toPlaneTri.adj b c)
    (cd : B.toPlaneTri.adj c d) (de : B.toPlaneTri.adj d e) (ea : B.toPlaneTri.adj e a)
    (ac : ¬ B.toPlaneTri.adj a c) (bd : ¬ B.toPlaneTri.adj b d)
    (ce : ¬ B.toPlaneTri.adj c e) (da : ¬ B.toPlaneTri.adj d a) (eb : ¬ B.toPlaneTri.adj e b) :
    B.toPlaneTri.isChordless [a,b,c,d,e] := by
  refine ⟨by simp,?_,?_,?_⟩
  · have := p3_ne (G := B) ab; have := p3_ne (G := B) bc; have := p3_ne (G := B) cd
    have := p3_ne (G := B) de; have := p3_ne (G := B) ea
    have := B.toPlaneTri.adj_symm ab; have := B.toPlaneTri.adj_symm bc
    have := B.toPlaneTri.adj_symm cd; have := B.toPlaneTri.adj_symm de; have := B.toPlaneTri.adj_symm ea
    simp; grind only
  · intro ⟨i,h⟩
    change i < 5 at h
    interval_cases i
    · exact ab
    · exact bc
    · exact cd
    · exact de
    · simp only [List.length_cons,List.length_nil]; exact ea
  · intro ⟨i,h⟩ ⟨j,k⟩ h1 h2
    change i < 5 at h; change j < 5 at k
    change (i+1) % 5 ≠ j at h1
    change (j+1) % 5 ≠ i at h2
    interval_cases i <;> interval_cases j
    all_goals first
      | exact absurd rfl h1 | exact absurd rfl h2
      | exact fun t => p3_ne (G := B) t rfl
      | exact ac | exact ac ∘ B.toPlaneTri.adj_symm
      | exact bd | exact bd ∘ B.toPlaneTri.adj_symm
      | exact ce | exact ce ∘ B.toPlaneTri.adj_symm
      | exact da | exact da ∘ B.toPlaneTri.adj_symm
      | exact eb | exact eb ∘ B.toPlaneTri.adj_symm

namespace Pentagon

lemma through (B : PhysPlane D V) {p q r s t : V} (pq : p ≠ q)
    (closed : ∀ i w, i = p ∨ i = q → B.toPlaneTri.adj i w → B.toPlaneTri.adj r w →
      w = p ∨ w = q ∨ w = s ∨ w = t)
    (hit : B.toPlaneTri.adj p r ∨ B.toPlaneTri.adj q r) :
    (B.toPlaneTri.adj p r ∧ B.toPlaneTri.adj p s) ∨
    (B.toPlaneTri.adj q r ∧ B.toPlaneTri.adj q s) := by
  by_contra! no
  have force : ∀ i j, (i = p ∧ j = q) ∨ (i = q ∧ j = p) →
      B.toPlaneTri.adj i r → B.toPlaneTri.adj j r ∧ B.toPlaneTri.adj i t ∧ B.toPlaneTri.adj i j ∧ B.toPlaneTri.adj r t := by
    intro i j perm ir
    have ih : i = p ∨ i = q := by grind only
    obtain ⟨f,hf,gf⟩ := ir
    have opt : ∀ w, B.toPlaneTri.adj i w → B.toPlaneTri.adj r w → w = j ∨ w = t := by
      intro w iw rw'
      have := closed i w ih iw rw'
      have := p3_ne (G := B) iw
      have ir : B.toPlaneTri.adj i r := ⟨f,hf,gf⟩
      have h : ¬ B.toPlaneTri.adj i s := by rcases ih with rfl|rfl; exact no.1 ir; exact no.2 ir
      grind only
    have il : B.toPlaneTri.adj i (B.toPlaneTri.oppLeft f) := hf ▸ B.toPlaneTri.adj_vert_oppLeft f
    have rl : B.toPlaneTri.adj r (B.toPlaneTri.oppLeft f) := gf ▸ B.toPlaneTri.adj_head_oppLeft f
    have it : B.toPlaneTri.adj i (B.toPlaneTri.oppRight f) := hf ▸ B.toPlaneTri.adj_vert_oppRight f
    have rt : B.toPlaneTri.adj r (B.toPlaneTri.oppRight f) := gf ▸ B.toPlaneTri.adj_head_oppRight f
    have := opt _ il rl; have := opt _ it rt
    have := B.toSimplePlaneTri.oppLeft_ne_oppRight B.deg_ge_four f
    have := B.toPlaneTri.adj_symm rl; have := B.toPlaneTri.adj_symm rt
    grind only
  have pr : B.toPlaneTri.adj p r := hit.elim id fun h => (force q p (.inr ⟨rfl,rfl⟩) h).1
  obtain ⟨qr,pt,pq',rt⟩ := force p q (.inl ⟨rfl,rfl⟩) pr
  have qt := (force q p (.inr ⟨rfl,rfl⟩) qr).2.1
  obtain ⟨f,hf,gf⟩ := pq'
  have rr := B.toSimplePlaneTri.common_nbr_of_adj_eq_opp hf gf pr qr
  have tt := B.toSimplePlaneTri.common_nbr_of_adj_eq_opp hf gf pt qt
  have := p3_ne (G := B) rt; have := B.toPlaneTri.adj_symm rt
  have := B.toSimplePlaneTri.not_adj_oppLeft_oppRight B.deg_ge_four f
  grind only

end Pentagon

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreePentagonNeg -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

set_option maxHeartbeats 2000000 in
lemma pentagon_neg {G : PhysPlane D V} {a b c d e : V}
    (ab : G.toPlaneTri.adj a b) (bc : G.toPlaneTri.adj b c)
    (cd : G.toPlaneTri.adj c d) (de : G.toPlaneTri.adj d e) (ea : G.toPlaneTri.adj e a)
    (ac : ¬ G.toPlaneTri.adj a c) (bd : ¬ G.toPlaneTri.adj b d)
    (ce : ¬ G.toPlaneTri.adj c e) (da : ¬ G.toPlaneTri.adj d a) (eb : ¬ G.toPlaneTri.adj e b) :
    ∃ w, G.deg w < 6 ∧ G.toPlaneTri.adj a w ∧ G.toPlaneTri.adj b w := by
  let C := [a,b,c,d,e]
  have hC : G.toPlaneTri.isChordless C := chordless_five (B := G) ab bc cd de ea ac bd ce da eb
  have h5 : C.length = 5 := rfl
  obtain ⟨intV, e_i, hdisj, hclosed, hopp, heuler, ht0, ht1, ht2, ht3, hwheel⟩ :=
    G.cycle_enclosure C hC.1 hC.2.1 hC.2.2.1 hC.2.2.2
  have hdefc_le3 := G.chordless_cycle_interior_defc_le_three hC hdisj hclosed hopp
  have hdefc_eq : ∑ v ∈ intV, (-G.toPlaneTri.defc v) =
      3 * (intV.card : ℤ) - (C.length : ℤ) + 3 - (e_i : ℤ) := by
    have h1 : ∑ v ∈ intV, (-G.toPlaneTri.defc v) = 6 * (intV.card : ℤ) - ∑ v ∈ intV, (G.deg v : ℤ) := by
      unfold PlaneTri.defc
      rw [Finset.sum_congr rfl (fun v _ => show -((G.deg v : ℤ) - 6) = 6 - (G.deg v : ℤ) by ring),
          Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
    linarith
  have hne0 : 4 ≤ C.length → intV.card ≠ 0 := by
    intro h4 h0
    obtain ⟨i, j, hadj, h1, h2⟩ := ht0 h0 h4
    exact hC.2.2.2 i j h1 h2 hadj
  have hlt3 : C.length ≤ 5 → intV.card < 3 := by
    intro h5; by_contra hge; push Not at hge
    have he := ht3 hge
    omega
  have hne := hne0 (by omega)
  have hlt := hlt3 (by omega)
  rcases (by omega : intV.card = 1 ∨ intV.card = 2) with h1|h2
  · obtain ⟨w,rfl⟩ := Finset.card_eq_one.mp h1
    have hei0 := ht1 (Finset.card_singleton w)
    simp only [Finset.sum_singleton,Finset.card_singleton,h5,hei0] at heuler
    have hh := hwheel (Finset.card_singleton w) w (Finset.mem_singleton_self w)
    exact ⟨w,by omega,G.toPlaneTri.adj_symm (hh a (by simp [C])),G.toPlaneTri.adj_symm (hh b (by simp [C]))⟩
  obtain ⟨le,ex⟩ := ht2 h2
  obtain ⟨p,ip,q,iq,pq,pqa⟩ := ex (by omega)
  have all : intV = {p,q} := by
    apply Eq.symm; apply Finset.eq_of_subset_of_card_le _ (by simp [h2,pq])
    intro w hw; simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl <;> assumption
  rw [h2,all,Finset.sum_pair pq] at heuler
  have dp := G.deg_ge_four p; have dq := G.deg_ge_four q
  have closed : ∀ i w, i = p ∨ i = q → G.toPlaneTri.adj i w →
      w = p ∨ w = q ∨ w = a ∨ w = b ∨ w = c ∨ w = d ∨ w = e := by
    intro i w h iw
    have hh := hclosed i (by simpa [all] using h) w iw
    simp [all,C] at hh
    grind only
  let Hit := fun r => G.toPlaneTri.adj p r ∨ G.toPlaneTri.adj q r
  have step : ∀ r s t, (∀ w, w ∈ C → G.toPlaneTri.adj r w → w = s ∨ w = t) →
      Hit r → (G.toPlaneTri.adj p r ∧ G.toPlaneTri.adj p s) ∨
        (G.toPlaneTri.adj q r ∧ G.toPlaneTri.adj q s) := by
    intro r s t adj hit
    apply Pentagon.through G (t := t) pq _ hit
    intro i w hi iw rw'
    have hw := closed i w hi iw
    by_cases mem : w ∈ C
    · exact .inr (.inr (adj _ mem rw'))
    simp only [C,List.mem_cons,List.not_mem_nil,or_false] at mem
    grind only
  have sa := step a b e (by
    intro w hw rw'
    have := p3_ne (G := G) rw'
    have := G.toPlaneTri.adj_symm rw'
    simp only [C,List.mem_cons,List.not_mem_nil,or_false] at hw
    grind only)
  have sb := step b c a (by
    intro w hw rw'
    have := p3_ne (G := G) rw'
    have := G.toPlaneTri.adj_symm rw'
    simp only [C,List.mem_cons,List.not_mem_nil,or_false] at hw
    grind only)
  have sc := step c d b (by
    intro w hw rw'
    have := p3_ne (G := G) rw'
    have := G.toPlaneTri.adj_symm rw'
    simp only [C,List.mem_cons,List.not_mem_nil,or_false] at hw
    grind only)
  have sd := step d e c (by
    intro w hw rw'
    have := p3_ne (G := G) rw'
    have := G.toPlaneTri.adj_symm rw'
    simp only [C,List.mem_cons,List.not_mem_nil,or_false] at hw
    grind only)
  have se := step e a d (by
    intro w hw rw'
    have := p3_ne (G := G) rw'
    have := G.toPlaneTri.adj_symm rw'
    simp only [C,List.mem_cons,List.not_mem_nil,or_false] at hw
    grind only)
  have move : ∀ r s, ((G.toPlaneTri.adj p r ∧ G.toPlaneTri.adj p s) ∨
      (G.toPlaneTri.adj q r ∧ G.toPlaneTri.adj q s)) → Hit s :=
    fun _ _ h => h.elim (fun g => .inl g.2) (fun g => .inr g.2)
  obtain ⟨f,hf,gf⟩ := pqa
  let w := G.toPlaneTri.oppLeft f
  have pw : G.toPlaneTri.adj p w := hf ▸ G.toPlaneTri.adj_vert_oppLeft f
  have qw : G.toPlaneTri.adj q w := gf ▸ G.toPlaneTri.adj_head_oppLeft f
  have hw := closed p w (.inl rfl) pw
  have hp := p3_ne (G := G) pw; have hq := p3_ne (G := G) qw
  have wa : Hit a := by
    have hit : Hit w := .inl pw
    rcases hw with g|g|g|g|g|g|g <;> rw [g] at hit
    · exact (hp g.symm).elim
    · exact (hq g.symm).elim
    · exact hit
    · exact move _ _ (se (move _ _ (sd (move _ _ (sc (move _ _ (sb hit)))))))
    · exact move _ _ (se (move _ _ (sd (move _ _ (sc hit)))))
    · exact move _ _ (se (move _ _ (sd hit)))
    · exact move _ _ (se hit)
  rcases sa wa with ⟨pa,pb⟩|⟨qa,qb⟩
  · exact ⟨p,by omega,G.toPlaneTri.adj_symm pa,G.toPlaneTri.adj_symm pb⟩
  · exact ⟨q,by omega,G.toPlaneTri.adj_symm qa,G.toPlaneTri.adj_symm qb⟩


end Conjectures.ArxivProblems.TriangularMinusOneAux
