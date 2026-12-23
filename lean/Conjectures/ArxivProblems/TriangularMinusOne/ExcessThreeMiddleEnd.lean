import Conjectures.ArxivProblems.TriangularMinusOne.ExcessThreePentagonNeg

/-! ### ExcessThreeSplitRing -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

variable {B : PhysPlane D V} {x y z u v k m c : V} {H : HomotopyDiskPlane D V}

lemma only_two {a b l r t : V} (ab : B.toPlaneTri.adj a b)
    (al : B.toPlaneTri.adj a l) (bl : B.toPlaneTri.adj b l)
    (ar : B.toPlaneTri.adj a r) (br : B.toPlaneTri.adj b r) (lr : l ≠ r)
    (at' : B.toPlaneTri.adj a t) (bt : B.toPlaneTri.adj b t) : t = l ∨ t = r := by
  obtain ⟨p,hp,ep⟩ := ab
  have := B.toSimplePlaneTri.common_nbr_of_adj_eq_opp hp ep al bl
  have := B.toSimplePlaneTri.common_nbr_of_adj_eq_opp hp ep ar br
  have := B.toSimplePlaneTri.common_nbr_of_adj_eq_opp hp ep at' bt
  grind only

namespace Split

lemma pairs (R : Split B H x y z u v k m) (n : ¬ B.toPlaneTri.adj v z) :
    P3Pair H v z k m :=
  ⟨R.vz,R.km,R.hv,R.hz,R.hk,R.hm,R.onlyH,fun h =>
    n (B.toPlaneTri.adj_symm ((R.zrow _).mp (H.toPlaneTri.adj_symm h))),R.vk,R.zm⟩

lemma common_row (R : Split B H x y z u v k m) (n : ¬ B.toPlaneTri.adj v z)
    (vc : H.toPlaneTri.adj v c) (zc : B.toPlaneTri.adj z c) :
    ¬ B.toPlaneTri.adj m c ∧
    (∀ a, B.toPlaneTri.adj z a → H.toPlaneTri.adj v a → B.toPlaneTri.adj c a → False) ∧
    ∃ b, B.toPlaneTri.adj z b ∧ B.toPlaneTri.adj m b ∧ B.toPlaneTri.adj b c := by
  have P := (R.pairs n).rev
  obtain ⟨p,hp,ep⟩ := R.zm
  let f := nbr7 H.T p
  have inj : Function.Injective f := R.toRaised.zinj hp
  have az : ∀ i, B.toPlaneTri.adj z (f i) :=
    fun i => (R.zrow _).mp (Raised.around (H := H) hp i)
  have av : ∀ i, f i ≠ v := fun i e => n (B.toPlaneTri.adj_symm (e ▸ az i))
  have step : ∀ i, B.toPlaneTri.adj (f i) (f (i+1)) := by
    intro i
    rcases R.back _ _ (Raised.next (H := H) R.hz hp i) with h|h|h
    · exact h
    · exact (av _ h.2).elim
    · exact (av _ h.1).elim
  have consecutive : ∀ i j, B.toPlaneTri.adj (f i) (f j) → j = i-1 ∨ j = i+1 := by
    intro i j e
    have l := step (i-1); rw [sub_add_cancel] at l
    have ne : f (i-1) ≠ f (i+1) := fun g =>
      (by decide : ∀ t : Fin 7, t-1 ≠ t+1) i (inj g)
    exact (only_two (B := B) (az i) (az _) (B.toPlaneTri.adj_symm l) (az _) (step i) ne
      (az _) e).imp (fun h => inj h) (fun h => inj h)
  have at0 : f 0 = m := ep
  have ci : ∃ i : Fin 7, (i = 2 ∨ i = 5) ∧ c = f i := by
    rcases P.gap hp ep ((R.zrow c).mpr zc) vc with h|h
    · exact ⟨2,.inl rfl,h⟩
    · exact ⟨5,.inr rfl,h⟩
  obtain ⟨i,hi,rfl⟩ := ci
  refine ⟨?_,?_,?_⟩
  · rw [← at0]; intro e; have := consecutive _ _ e
    rcases hi with rfl|rfl <;> revert this <;> decide
  · intro a za va ca
    rcases P.gap hp ep ((R.zrow _).mpr za) va with g|g
    · have := consecutive i 2 (by rw [← show a = f 2 from g]; exact ca)
      rcases hi with rfl|rfl <;> revert this <;> decide
    · have := consecutive i 5 (by rw [← show a = f 5 from g]; exact ca)
      rcases hi with rfl|rfl <;> revert this <;> decide
  · rw [← at0]
    rcases hi with rfl|rfl
    · exact ⟨_,az 1,step 0,step 1⟩
    · exact ⟨_,az 6,B.toPlaneTri.adj_symm (step 6),B.toPlaneTri.adj_symm (step 5)⟩

lemma tips (R : Split B H x y z u v k m) (n : ¬ B.toPlaneTri.adj v z)
    (vc : B.toPlaneTri.adj v c) (zc : B.toPlaneTri.adj z c) :
    ¬ B.toPlaneTri.adj k c := by
  have P := R.pairs n
  obtain ⟨p,hp,ep⟩ := R.vk
  let f := nbr7 H.T p
  have inj : Function.Injective f := R.toRaised.vinj hp
  have at0 : f 0 = k := ep
  have ci : ∃ i : Fin 7, (i = 2 ∨ i = 5) ∧ c = f i := by
    rcases P.gap hp ep ((R.vzrow _).mpr (.inr vc)) ((R.zrow _).mpr zc) with h|h
    · exact ⟨2,.inl rfl,h⟩
    · exact ⟨5,.inr rfl,h⟩
  obtain ⟨i,hi,ei⟩ := ci
  have side : ∀ j : Fin 7, j = i-1 ∨ j = i+1 →
      B.toPlaneTri.adj v (f j) ∧ B.toPlaneTri.adj c (f j) := by
    intro j hj
    have adj : H.toPlaneTri.adj c (f j) := by
      rw [ei]
      rcases hj with rfl|rfl
      · have h := Raised.next (H := H) R.hv hp (i-1); rw [sub_add_cancel] at h
        exact H.toPlaneTri.adj_symm h
      · exact Raised.next (H := H) R.hv hp i
    have cv := p3_ne (G := B) vc
    have cu : c ≠ u := fun e => R.toRaised.toLone.nov (B.toPlaneTri.adj_symm (e ▸ vc))
    have h : B.toPlaneTri.adj c (f j) := by have := R.back _ _ adj; grind only
    rcases (R.vzrow _).mp (Raised.around (H := H) hp j) with e|e
    · have := R.toRaised.opposite (B.toPlaneTri.adj_symm vc) (show B.toPlaneTri.adj c u by rw [← e]; exact h)
      rcases this with rfl|rfl
      · exact (R.xz (B.toPlaneTri.adj_symm zc)).elim
      · exact (R.yz (B.toPlaneTri.adj_symm zc)).elim
    · exact ⟨e,h⟩
  intro kc
  have vk : B.toPlaneTri.adj v k := by
    have n : k ≠ u := by
      intro e
      have := R.toRaised.opposite (B.toPlaneTri.adj_symm vc) (B.toPlaneTri.adj_symm (e ▸ kc))
      rcases this with rfl|rfl
      · exact R.xz (B.toPlaneTri.adj_symm zc)
      · exact R.yz (B.toPlaneTri.adj_symm zc)
    exact ((R.vzrow _).mp R.vk).resolve_left n
  have l := side _ (.inl rfl); have r := side _ (.inr rfl)
  have ne : f (i-1) ≠ f (i+1) := fun e =>
    (by decide : ∀ t : Fin 7, t-1 ≠ t+1) i (inj e)
  have h := only_two (B := B) vc l.1 l.2 r.1 r.2 ne vk (B.toPlaneTri.adj_symm kc)
  rw [← at0,inj.eq_iff,inj.eq_iff] at h
  rcases hi with rfl|rfl <;> revert h <;> decide

end Split

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeMiddle -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

structure Middle (B : PhysPlane D V) (H : HomotopyDiskPlane D V)
    (x y z u v k m c : V) : Prop extends Split B H x y z u v k m where
  apart : ¬ B.toPlaneTri.adj v z
  vc : B.toPlaneTri.adj v c
  zc : B.toPlaneTri.adj z c

namespace Middle
variable {B : PhysPlane D V} {x y z u v k m c : V} {H : HomotopyDiskPlane D V}

lemma reverse (R : Middle B H x y z u v k m c) : Middle B H y x z u v k m c :=
  ⟨⟨⟨R.toSplit.toRaised.toLone.reverse,R.du,R.dv,R.km,R.hv,R.hz,R.hk,R.hm,R.onlyH,R.neg,R.four,
    R.vzrow,R.zrow,R.back,fun a b l r => R.keep a b r l⟩,R.vk,R.zm⟩,R.apart,R.vc,R.zc⟩

lemma cu (R : Middle B H x y z u v k m c) : ¬ B.toPlaneTri.adj c u := by
  have h := R.toSplit.toRaised
  intro e
  rcases h.opposite (B.toPlaneTri.adj_symm R.vc) e with rfl|rfl
  · exact R.xz (B.toPlaneTri.adj_symm R.zc)
  · exact R.yz (B.toPlaneTri.adj_symm R.zc)

lemma unique (R : Middle B H x y z u v k m c) {a : V}
    (va : B.toPlaneTri.adj v a) (za : B.toPlaneTri.adj z a) : a = c := by
  by_contra ne
  have e := p3_common_link (G := B) R.toSplit.vz R.apart R.vc R.zc va za (Ne.symm ne)
    (fun w d h => R.toSplit.not4 h.2 d)
  exact (R.toSplit.common_row R.apart ((R.vzrow _).mpr (.inr R.vc)) R.zc).2.1 a za
    ((R.vzrow _).mpr (.inr va)) e

lemma vm (R : Middle B H x y z u v k m c) : ¬ B.toPlaneTri.adj v m :=
  fun h => R.toSplit.off.1 ((R.vzrow _).mpr (.inr h))

lemma cm (R : Middle B H x y z u v k m c) : ¬ B.toPlaneTri.adj c m := fun h =>
  (R.toSplit.common_row R.apart ((R.vzrow _).mpr (.inr R.vc)) R.zc).1 (B.toPlaneTri.adj_symm h)

lemma support (R : Middle B H x y z u v k m c) {a : V}
    (va : B.toPlaneTri.adj v a) (ca : B.toPlaneTri.adj c a) : 6 ≤ B.deg a := by
  by_contra! bad
  rcases (R.neg _).mp bad with rfl|rfl|rfl
  · exact R.cu ca
  · exact R.toSplit.tips R.apart R.vc R.zc (B.toPlaneTri.adj_symm ca)
  · exact R.vm va

lemma share (R : Middle B H x y z u v k m c) {a : V}
    (xa : B.toPlaneTri.adj x a) (za : B.toPlaneTri.adj z a) (ne : a ≠ c) :
    B.toPlaneTri.adj x c ∧ B.toPlaneTri.adj c a := by
  have nd := R.nd; simp at nd
  have sym : ∀ {r s}, B.toPlaneTri.adj r s → B.toPlaneTri.adj s r := fun h => B.toPlaneTri.adj_symm h
  have va : ¬ B.toPlaneTri.adj v a := fun h => ne (R.unique h za)
  have cx : c ≠ x := fun e => R.xz (sym (e ▸ R.zc))
  have xc : B.toPlaneTri.adj x c := by
    by_contra n
    have ca : ¬ B.toPlaneTri.adj c a := by
      intro h
      have ve : v ≠ a := fun e => R.apart (sym (e ▸ za))
      apply va
      refine p3_common_link (G := B) (Ne.symm cx) n R.xv (sym R.vc) xa h ve ?_
      intro w dw hw
      have := (R.four w).mp dw
      exact R.cu (this.1 ▸ hw.2)
    obtain ⟨w,dw,vw,cw⟩ := pentagon_neg (G := B) R.vc (sym R.zc) za (sym xa) R.xv
      R.apart ca (fun h => R.xz (sym h)) (fun h => va (sym h)) n
    exact not_le.mpr dw (R.support vw cw)
  exact ⟨xc,p3_common_link (G := B) nd.1.2 R.xz xc R.zc xa za (Ne.symm ne)
    (fun _ d h => R.toSplit.not4 h.2 d)⟩

lemma zu (R : Middle B H x y z u v k m c) : ¬ B.toPlaneTri.adj z u := by
  intro h
  have uc : u ≠ c := fun e => R.toSplit.toRaised.toLone.nov
    (B.toPlaneTri.adj_symm (e ▸ R.vc))
  exact R.cu (R.share R.xu h uc).2

lemma xm (R : Middle B H x y z u v k m c) : ¬ B.toPlaneTri.adj x m := by
  intro h
  have mc : m ≠ c := fun e => R.vm (e ▸ R.vc)
  exact R.cm (R.share h ((R.zrow _).mp R.zm) mc).2

end Middle

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeMiddleEnd -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

namespace Middle
variable {B : PhysPlane D V} {x y z u v k m c : V} {H : HomotopyDiskPlane D V}

def ring (i : Fin 7) : ℤ := if i = 0 then -2 else if i = 1 ∨ i = 6 then 0 else 2

lemma ring_valid : P3StarValid 6 ring := by unfold P3StarValid; decide

set_option maxHeartbeats 1500000 in
lemma impossible (R : Middle B H x y z u v k m c) : False := by
  have sym : ∀ {a b}, B.toPlaneTri.adj a b → B.toPlaneTri.adj b a := fun h => B.toPlaneTri.adj_symm h
  let S := fun a => a = x ∨ a = y ∨ a = v
  let L := fun a => B.toPlaneTri.adj v a ∧ B.toPlaneTri.adj c a
  let W := fun a => if a = z ∨ S a then (6:ℤ) else if a = m then -2 else
    if (B.toPlaneTri.adj z a ∧ ¬ B.toPlaneTri.adj m a) ∨ L a then 2 else 0
  have zm := (R.zrow _).mp R.zm
  have zk : ¬ B.toPlaneTri.adj z k := fun h => R.toSplit.off.2 ((R.zrow _).mpr h)
  have cz := (p3_ne (G := B) R.zc).symm
  have vc := p3_ne (G := B) R.vc
  have dz := R.dz; have dx := R.dx; have dy := R.dy; have dv := R.dv
  have lim : ∀ a, -2 ≤ W a ∧ W a ≤ 6 := by intro a; unfold W; split_ifs <;> omega
  have low : ∀ a, W a < 0 → a = m := by intro a; unfold W; split_ifs <;> grind only
  have hi : ∀ a, S a → W a = 6 := by intro a h; simp [W,h]
  have wx := hi _ (.inl rfl)
  have wy := hi _ (.inr (.inl rfl))
  have wv := hi _ (.inr (.inr rfl))
  have wz : W z = 6 := by simp [W]
  have far : ∀ a, S a → ¬ B.toPlaneTri.adj a z := by
    rintro a (rfl|rfl|rfl)
    · exact R.xz
    · exact R.yz
    · exact R.apart
  have near : ∀ a, S a → ¬ B.toPlaneTri.adj a m := by
    rintro a (rfl|rfl|rfl)
    · exact R.xm
    · exact R.reverse.xm
    · exact R.vm
  have aux : ∀ a, L a → 2 ≤ W a := by
    intro a h
    have am : a ≠ m := fun e => R.vm (e ▸ h.1)
    unfold W; rw [ite_eq_right am,ite_eq_left (Or.inr h)]; split_ifs <;> omega
  have small : ∀ a, a ≠ z → ¬ S a → W a ≤ 2 ∧ (0 < W a → B.toPlaneTri.adj z a ∨ L a) := by
    intro a az off
    unfold W; rw [ite_eq_right (not_or.mpr ⟨az,off⟩)]
    split_ifs <;> grind only
  have zero : ∀ a, B.deg a < 6 → ¬ B.toPlaneTri.adj z a → W a = 0 := by
    intro a da za
    have na : ¬ L a := fun h => not_le.mpr da (R.support h.1 h.2)
    unfold W S; split_ifs <;> grind only
  obtain ⟨p,hp,ep⟩ := zm
  have h0 : nbr7 B.T p 0 = m := ep
  have wi : ∀ i, W (nbr7 B.T p i) = ring i := by
    intro i
    have za := nbr7_adj_center' B.toSimplePlaneTri hp i
    have az := (p3_ne (G := B) za).symm
    have ha : ¬ S (nbr7 B.T p i) := fun h => far _ h (sym za)
    have nl : ¬ L (nbr7 B.T p i) := fun h => p3_ne (G := B) h.2 (R.unique h.1 za).symm
    have eq : nbr7 B.T p i = m ↔ i = 0 := by rw [← h0,(nbr7_inj B.toSimplePlaneTri dz hp).eq_iff]
    have adj : B.toPlaneTri.adj m (nbr7 B.T p i) ↔ i = 1 ∨ i = 6 := by
      rw [← h0]; exact nbr7_adj_iff B.toSimplePlaneTri dz hp 0 i
    simp only [W,az,ha,or_self,ite_false,eq,adj,za,nl,true_and,or_false,ring,ite_not]
  have wm : W m = -2 := by rw [← h0,wi]; rfl
  have wc : W c = 2 := by
    have nc : ¬ S c := fun h => far _ h (sym R.zc)
    have cm : c ≠ m := fun e => R.vm (e ▸ R.vc)
    have mc : ¬ B.toPlaneTri.adj m c := fun h => R.cm (sym h)
    simp [W,cz,nc,cm,R.zc,mc]
  refine patch_contra B W (fun a => a = z) S ?_ lim ?_ ?_ ?_ (fun a h n => (small _ h n).1)
    (R.toSplit.score W wx wy wz (zero _ R.du R.zu) (zero k ((R.neg _).mpr (.inr (.inl rfl))) zk) wm)
  · rintro a rfl; exact ⟨p,hp,dz,by rw [wz,funext wi]; exact ring_valid⟩
  · intro a b ha ab; by_contra! neg; rw [low _ neg] at ab; exact near _ ha ab
  · intro a b ha hb ne; exact (ne ((low _ ha).trans (low _ hb).symm)).elim
  intro a b ha bz ab big
  have := lim a; have := lim b
  have toV : ∀ a, S a → a ≠ v → B.toPlaneTri.adj a v := by
    rintro a (rfl|rfl|rfl) h
    · exact R.xv
    · exact R.yv
    · exact (h rfl).elim
  by_cases sb : S b
  · by_cases av : a = v
    · subst a; rcases sb with rfl|rfl|rfl
      · exact ⟨y,sym R.yv,R.xy,by omega⟩
      · exact ⟨x,sym R.xv,sym R.xy,by omega⟩
      · exact (p3_ne (G := B) ab rfl).elim
    by_cases bv : b = v
    · subst b; rcases ha with rfl|rfl|rfl
      · exact ⟨y,R.xy,sym R.yv,by omega⟩
      · exact ⟨x,sym R.xy,sym R.xv,by omega⟩
      · exact (av rfl).elim
    exact ⟨v,toV a ha av,toV b sb bv,by omega⟩
  obtain ⟨lb,alt⟩ := small b bz sb
  by_cases av : a = v
  · subst a
    by_cases be : b = c
    · subst b
      obtain ⟨q,hq,eq⟩ := ab
      have l : L (B.toPlaneTri.oppLeft q) :=
        ⟨hq ▸ B.toPlaneTri.adj_vert_oppLeft q,eq ▸ B.toPlaneTri.adj_head_oppLeft q⟩
      have := aux _ l; exact ⟨_,l.1,l.2,by omega⟩
    rcases alt (by omega) with zb|h
    · exact (be (R.unique ab zb)).elim
    · exact ⟨c,R.vc,sym h.2,by omega⟩
  have aV := toV _ ha av
  by_cases bv : B.toPlaneTri.adj v b
  · exact ⟨v,aV,sym bv,by omega⟩
  have bc : b ≠ c := fun e => bv (e ▸ R.vc)
  have zb := (alt (by omega)).resolve_right (fun l => bv l.1)
  have cut : B.toPlaneTri.adj a c ∧ B.toPlaneTri.adj c b := by
    rcases ha with rfl|rfl|rfl
    · exact R.share ab zb bc
    · exact R.reverse.share ab zb bc
    · exact (av rfl).elim
  exact ⟨c,cut.1,sym cut.2,by omega⟩

end Middle

end Conjectures.ArxivProblems.TriangularMinusOneAux
