import Conjectures.AbelianCayleyHamilton.EvenStronglyMinimal.Satellite

namespace EvenLift
open Equiv Finset
open scoped Fin.CommRing

variable {A Q I : Type} {w : ℕ} [NeZero w] {v : Perm A} {π : A → Q}
  {r : I → Perm A} {p : I → Perm Q} {i : I} {x : Q}

namespace Sat
variable [DecidableEq Q] (hx : Space (p i) x) (T : Strip w)
  (C : Chart v (r i) π (p i) (p i (p i (p i x))) w)

lemma one (e : ↥(field (p i) x T.more)) (j) (h : (plot hx T).useAt e j) :
    (e.val=x ∧ T.side false j) ∨ (e.val=p i x ∧ T.side true j) ∨
      (e.val=p i (p i x) ∧ T.tail j) := by
  change use (p i) x T e.val j at h
  rcases member.mp e.property with g|g|⟨g,_⟩
  · rw [g,atA] at h; exact .inl ⟨g,h⟩
  · rw [g,atB hx] at h; exact .inr (.inl ⟨g,h⟩)
  rw [g,atC hx] at h; exact .inr (.inr ⟨g,h⟩)

lemma one_busy (e : ↥(field (p i) x T.more)) (j) (h : (plot hx T).useAt e j) : T.busy j := by
  rcases one hx T e j h with ⟨_,u⟩|⟨_,u⟩|⟨_,u⟩
  · exact .inl (.inl u)
  · exact .inl (.inr u)
  exact .inr u

lemma unique {e d : ↥(field (p i) x T.more)} {j}
    (h : (plot hx T).useAt e j) (k : (plot hx T).useAt d j) : e=d := by
  apply Subtype.ext
  have c := one hx T e _ h
  have g := one hx T d _ k
  have s : T.side false j → ¬T.side true j := fun m => T.arms_disjoint m
  have u : T.tail j → ¬ (T.side false j ∨ T.side true j) := fun t => T.tip_out t
  grind only

lemma cover {j} (h : T.busy j) : ∃ e : ↥(field (p i) x T.more), (plot hx T).useAt e j := by
  rcases h with (h|h)|h
  · exact ⟨⟨_,member.mpr (.inl rfl)⟩,(atA _ _ _ _).mpr h⟩
  · exact ⟨⟨_,member.mpr (.inr (.inl rfl))⟩,(atB hx _ _).mpr h⟩
  exact ⟨⟨_,member.mpr (.inr (.inr ⟨rfl,h.1⟩))⟩,(atC hx _ _).mpr h⟩

lemma run {q : Q} (C : Chart v (r i) π (p i) q w) (B : Bands v (r i) w) (cnt : T.n+1=B.t ∨ T.n=B.t ∧ Odd B.t) :
    Nonempty (((plot hx T).patch C).D.Run i B T.n) := by
  letI : NeZero B.t := ⟨by have := B.large; omega⟩
  let step (k : Fin T.n) := T.level k.val
  have go (k : Fin T.n) : ∃ e : ↥(field (p i) x T.more), (plot hx T).useAt e (step k) :=
    cover hx T (T.level_busy k.isLt)
  choose edge live using go
  refine ⟨⟨cnt,B.label (C.pt x T.s),edge,step,fun _ => rfl,live,fun _ => id,?_,?_⟩⟩
  · intro k
    exact C.band_num B (edge k).val x T.s k.val
  intro e j _ hu
  obtain ⟨k,rfl⟩ := T.busy_level (one_busy hx T e _ hu)
  exact ⟨k,unique hx T (live k) hu,rfl⟩

lemma block :
    ∃ e g, ((plot hx T).patch C).Block C T x e g := by
  let e : ↥(field (p i) x T.more) := ⟨x,member.mpr (.inl rfl)⟩
  let g : ↥(field (p i) x T.more) := ⟨_,member.mpr (.inr (.inl rfl))⟩
  refine ⟨e,g,⟨hx.ab,hx.ac,hx.bc⟩,rfl,rfl,funext fun j => C.step x j hx.ad,
    funext fun j => C.step _ j hx.bd,⟨id,id⟩,atA _ _ _,atB hx _,?_⟩
  intro b he hg
  have hc : b.val = p i (p i x) := by
    rcases member.mp b.property with h|h|h
    · exact (he (Subtype.ext h)).elim
    · exact (hg (Subtype.ext h)).elim
    exact h.1
  refine ⟨id,?_⟩
  intro j k u z
  change use (p i) x T b.val j at u
  change use (p i) x T b.val k at z
  rw [hc,atC hx] at u z
  exact u.2.symm.trans z.2

lemma sound [Fintype A] (B : Bands v (r i) w) (cnt : T.n+1=B.t ∨ T.n=B.t ∧ Odd B.t) :
    ((plot hx T).patch C).Sound (group (p i) x) := by
  obtain ⟨e,g,H⟩ := block hx T C
  have V := H.vertical (group (p i) x) (.inl rfl) (.inr (.inl rfl)) (.inr (.inr rfl))
  refine ⟨?_,V.1,V.2,?_⟩
  · apply Plot.apart
    · exact fun y hy _ => ⟨id,linear hx T y hy⟩
    intro b t
    exact ((straight hx T _ b.property).1 t).elim
  obtain ⟨R⟩ := run hx T C B cnt
  exact R.conn

lemma write {u} (h : ((plot hx T).patch C).D.writes u) :
    ∃ j, (u=C.pt x j ∧ T.side false j) ∨ (u=C.pt (p i x) j ∧ T.mid j) ∨
      (u=C.pt (p i (p i x)) j ∧ (T.side true j ∨ T.tail j)) ∨
      (u=C.pt (p i (p i (p i x))) j ∧ T.tail j) := by
  obtain ⟨y,hy,j,hj,eq⟩ := (plot hx T).flat_write C (straight hx T) h
  have c := one hx T ⟨y,hy⟩ j hj
  simp only at c
  refine ⟨j,?_⟩
  unfold Strip.mid
  grind only

lemma in_area {u} (h : ((plot hx T).patch C).D.writes u) : area (p i) x T.more (π u) := by
  obtain ⟨j,⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,t⟩⟩ := write hx T C h
  · rw [C.col]; exact .inl (.inl rfl)
  · rw [C.col]; exact .inl (.inr (.inl rfl))
  · rw [C.col]; exact .inl (.inr (.inr rfl))
  · rw [C.col]; exact .inr ⟨t.1,rfl⟩

lemma safeFour (W : A → Prop) (a b c d e : Fin w) (safe : T.avoids a b c d e)
    (wa : ∀ j, W (C.pt x j) → j=a)
    (wb : ∀ j, W (C.pt (p i x) j) → j=b)
    (wc : ∀ j, W (C.pt (p i (p i x)) j) → j=c)
    (wd : ∀ j, W (C.pt (p i (p i (p i x))) j) → j=d ∨ j=e) :
    ∀ u, W u → ¬ ((plot hx T).patch C).D.writes u := by
  obtain ⟨sa,sb,sc,sc',sd,se⟩ := safe
  intro u hu hh
  obtain ⟨j,⟨rfl,t⟩|⟨rfl,t⟩|⟨rfl,t⟩|⟨rfl,t⟩⟩ := write hx T C hh
  · exact sa (wa _ hu ▸ t)
  · exact sb (wb _ hu ▸ t)
  · rw [wc _ hu] at t
    exact t.elim sc sc'
  · exact (wd _ hu).elim (fun z => sd (z ▸ t)) (fun z => se (z ▸ t))

lemma safeThree (W : A → Prop) (a b c : Fin w) (short : T.more=false)
    (safe : ¬T.side false a ∧ ¬T.mid b ∧ ¬T.mid (b+1) ∧ ¬T.side true c)
    (wa : ∀ j, W (C.pt x j) → j=a)
    (wb : ∀ j, W (C.pt (p i x) j) → j=b ∨ j=b+1)
    (wc : ∀ j, W (C.pt (p i (p i x)) j) → j=c) :
    ∀ u, W u → ¬ ((plot hx T).patch C).D.writes u := by
  obtain ⟨sa,sb,sb',sc⟩ := safe
  have no {j} (h : T.tail j) : False := by have := h.1; simp [short] at this
  intro u hu hh
  obtain ⟨j,⟨rfl,t⟩|⟨rfl,t⟩|⟨rfl,t⟩|⟨rfl,t⟩⟩ := write hx T C hh
  · exact sa (wa _ hu ▸ t)
  · exact (wb _ hu).elim (fun z => sb (z ▸ t)) (fun z => sb' (z ▸ t))
  · exact t.elim (fun z => sc (wc _ hu ▸ z)) no
  exact no t

end Sat

end EvenLift
