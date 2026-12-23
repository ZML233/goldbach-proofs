import Conjectures.ArxivProblems.TriangularMinusOne.ExcessThreeLoneEnd

/-! ### ExcessThreeIndependent -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

structure Apart7 (B : PhysPlane D V) (x y z : V) : Prop extends Triple7 B x y z where
  xy : ¬ B.toPlaneTri.adj x y
  yz : ¬ B.toPlaneTri.adj y z
  zx : ¬ B.toPlaneTri.adj z x

namespace Apart7
variable {B : PhysPlane D V} {x y z a b : V}

lemma rot (T : Apart7 B x y z) : Apart7 B y z x :=
  ⟨T.toTriple7.rot,T.yz,T.zx,T.xy⟩

lemma swap (T : Apart7 B x y z) : Apart7 B z y x :=
  ⟨T.toTriple7.swap,T.yz ∘ B.toPlaneTri.adj_symm,T.xy ∘ B.toPlaneTri.adj_symm,
    T.zx ∘ B.toPlaneTri.adj_symm⟩

lemma independent (T : Apart7 B x y z) :
    ∀ u ∈ B.posVerts, ∀ v ∈ B.posVerts, ¬ B.toPlaneTri.adj u v := by
  intro u hu v hv e
  simp only [T.pos,Finset.mem_insert,Finset.mem_singleton] at hu hv
  have := p3_ne (G := B) e; have := B.toPlaneTri.adj_symm e
  have := T.xy; have := T.yz; have := T.zx
  grind only

lemma cover (T : Apart7 B x y z) (da : B.deg a < 6) :
    B.toPlaneTri.adj x a ∨ B.toPlaneTri.adj y a ∨ B.toPlaneTri.adj z a := by
  obtain ⟨u,hu,h⟩ := excess_three_dominates B B.posVerts T.independent
    (fun _ e => B.mem_posVerts_iff.mp e) (by rw [B.sum_defc_posVerts_eq_totalP,T.hp]; rfl) da
  simp only [T.pos,Finset.mem_insert,Finset.mem_singleton] at hu
  grind only

lemma positive (T : Apart7 B x y z) {u : V} (hu : u ∈ B.posVerts) : B.deg u = 7 := by
  simp only [T.pos,Finset.mem_insert,Finset.mem_singleton] at hu
  rcases hu with rfl|rfl|rfl
  · exact T.dx
  · exact T.dy
  · exact T.dz

set_option maxHeartbeats 1400000 in
lemma no_four (T : Apart7 B x y z) (da : B.deg a = 4) (db : B.deg b = 5)
    (ab : a ≠ b) (ng : B.negVerts = {a,b}) : False := by
  let W := fun u => if u ∈ B.posVerts then (6:ℤ) else if u = a then -2
    else if B.toPlaneTri.adj u a then 0 else 2
  have high : ∀ u ∈ B.posVerts, W u = 6 := by intro u h; simp [W,h]
  have low : ∀ u, u ∉ B.posVerts → -2 ≤ W u ∧ W u ≤ 2 := by
    intro u h; unfold W; rw [ite_eq_right h]; split_ifs <;> omega
  have neg : ∀ u, W u < 0 → u = a := by intro u; unfold W; split_ifs <;> grind only
  have wa : W a = -2 := by simp [W,B.mem_posVerts_iff,da]
  have uniq : ∀ u, B.deg u = 4 → u = a := by
    intro u du
    have := B.mem_negVerts_iff.mpr (show B.deg u < 6 by omega)
    simp only [ng,Finset.mem_insert,Finset.mem_singleton] at this
    grind only
  refine patch_contra B W (fun u => u ∈ B.posVerts) (fun _ => False) ?_ ?_
    (fun _ _ h => h.elim) (fun u v hu hv n => (n ((neg u hu).trans (neg v hv).symm)).elim)
    (fun _ _ h => h.elim) (fun u h _ => (low u h).2) ?_
  · intro u hu
    have du := T.positive hu
    have out : ∀ t, B.toPlaneTri.adj u t → t ∉ B.posVerts :=
      fun t e h => T.independent u hu t h e
    by_cases ua : B.toPlaneTri.adj u a
    · obtain ⟨p,hp,ep⟩ := ua
      have h0 : nbr7 B.T p 0 = a := ep
      have eq : ∀ i, W (nbr7 B.T p i) = Middle.ring i := by
        intro i
        have e : nbr7 B.T p i = a ↔ i = 0 := by rw [← h0,(nbr7_inj B.toSimplePlaneTri du hp).eq_iff]
        have adj : B.toPlaneTri.adj (nbr7 B.T p i) a ↔ i = 1 ∨ i = 6 := by
          rw [← h0,nbr7_adj_iff B.toSimplePlaneTri du hp]
          exact (by decide : ∀ i : Fin 7, 0 = i+1 ∨ 0 = i+6 ↔ i = 1 ∨ i = 6) i
        unfold W; rw [ite_eq_right (out _ (nbr7_adj_center' B.toSimplePlaneTri hp i))]
        simp only [Middle.ring,e,adj]
      exact ⟨p,hp,du,by rw [high u hu,funext eq]; exact Middle.ring_valid⟩
    obtain ⟨p,hp⟩ := B.exists_dart u
    let f := nbr7 B.T p
    have adj : ∀ i, B.toPlaneTri.adj u (f i) := nbr7_adj_center' B.toSimplePlaneTri hp
    have off : ∀ i, W (f i) = if B.toPlaneTri.adj (f i) a then 0 else 2 := by
      intro i
      have n : f i ≠ a := fun e => ua (e ▸ adj i)
      unfold W; rw [ite_eq_right (out _ (adj i)),ite_eq_right n]
    have bds : ∀ i, 0 ≤ W (f i) ∧ W (f i) ≤ 2 := by intro i; rw [off]; split_ifs <;> decide
    refine ⟨p,hp,du,?_⟩; rw [high u hu]
    change P3StarValid 6 (fun i => W (f i))
    refine ⟨?_,?_,?_⟩
    · intro i; dsimp only; have := bds i; have := bds (i+6); omega
    · intro i; dsimp only; have := bds i
      have n : ¬ (B.toPlaneTri.adj (f (i+6)) a ∧ B.toPlaneTri.adj (f (i+1)) a) := by
        rintro ⟨l,r⟩
        have test : ∀ i : Fin 7, i+6 ≠ i+1 ∧ ¬ (i+1 = i+6+1 ∨ i+1 = i+6+6) := by decide
        have ne : u ≠ a := fun e => by rw [e] at du; omega
        have link := p3_common_link (G := B) ne ua (adj _) (B.toPlaneTri.adj_symm l)
          (adj _) (B.toPlaneTri.adj_symm r)
          (fun e => (test i).1 (nbr7_inj B.toSimplePlaneTri du hp e))
          (fun t dt h => ua (uniq _ dt ▸ h.1))
        exact (test i).2 ((nbr7_adj_iff B.toSimplePlaneTri du hp _ _).mp link)
      rw [off (i+6),off (i+1)]; split_ifs <;> grind only
    · intro i; dsimp only; have := bds i; have := bds (i+3); omega
  · intro u; by_cases h : u ∈ B.posVerts
    · rw [high _ h]; decide
    · have := low _ h; omega
  · have hx := high x (by simp [T.pos])
    have hy := high y (by simp [T.pos])
    have hz := high z (by simp [T.pos])
    have hb : (W b : ℝ) ≤ 2 := by
      exact_mod_cast (low b (by simp [B.mem_posVerts_iff,db])).2
    rw [T.toTriple7.score,ng,Finset.sum_pair ab,wa,hx,hy,hz]
    norm_num [PlaneTri.defc,da,db]; linarith

lemma d5 (T : Apart7 B x y z) (v : V) : 5 ≤ B.deg v := by
  rcases excess_three_neg B T.hp with ⟨a,b,ab,da,db,ng⟩|⟨a,b,c,_,_,_,da,db,dc,ng⟩
  · exact (T.no_four da db ab ng).elim
  by_contra! bad
  have := B.mem_negVerts_iff.mpr (show B.deg v < 6 by omega)
  simp only [ng,Finset.mem_insert,Finset.mem_singleton] at this
  grind only

end Apart7

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeConnected -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

def Overlap (B : PhysPlane D V) (x y : V) : Prop :=
  ∃ a, B.toPlaneTri.adj x a ∧ B.toPlaneTri.adj y a

variable {B : PhysPlane D V} {x y z : V}

lemma Overlap.symm (h : Overlap B x y) : Overlap B y x := by
  obtain ⟨a,xa,ya⟩ := h; exact ⟨a,ya,xa⟩

namespace Apart7
lemma passive (T : Apart7 B x y z) : Passive B x y z (fun a => a = x ∨ a = y) := by
  have nd := T.nd; simp at nd
  refine ⟨.inl rfl,.inr rfl,by grind only,?_,?_,?_⟩
  · rintro a (rfl|rfl)
    · exact T.zx ∘ B.toPlaneTri.adj_symm
    · exact T.yz
  · rintro a (rfl|rfl)
    · rw [T.dx]; decide
    · rw [T.dy]; decide
  · rintro a b (rfl|rfl) (rfl|rfl) e
    · exact (p3_ne (G := B) e rfl).elim
    · exact (T.xy e).elim
    · exact (T.xy (B.toPlaneTri.adj_symm e)).elim
    · exact (p3_ne (G := B) e rfl).elim

lemma link (T : Apart7 B x y z) {a b : V}
    (xa : B.toPlaneTri.adj x a) (ya : B.toPlaneTri.adj y a)
    (xb : B.toPlaneTri.adj x b) (yb : B.toPlaneTri.adj y b) (ne : a ≠ b) :
    B.toPlaneTri.adj a b := by
  have nd := T.nd; simp at nd
  exact p3_common_link (G := B) nd.1.1 T.xy xa ya xb yb ne
    (fun w dw => by have := T.d5 w; omega)

lemma connected (T : Apart7 B x y z) (zx : ¬ Overlap B z x) (zy : ¬ Overlap B z y) : False := by
  have many : Crowded B z := by
    by_contra few
    apply T.passive.clique T.toTriple7
    have n : ∀ a, ActiveRim B (fun t => t = x ∨ t = y) z a → B.deg a < 6 := by
      rintro a ⟨za,da|⟨w,(rfl|rfl),wa⟩⟩
      · exact da
      · exact (zx ⟨_,za,wa⟩).elim
      · exact (zy ⟨_,za,wa⟩).elim
    intro a b ha hb ne
    exact (few ⟨a,b,ne,ha.1,hb.1,n _ ha,n _ hb⟩).elim
  have sparse := (T.rot.toTriple7.sparse many).2
  have miss : ∀ a, B.toPlaneTri.adj x a → B.deg a < 6 → B.toPlaneTri.adj y a := by
    intro a xa da
    by_contra ya
    apply T.rot.rot.passive.clique T.rot.rot.toTriple7
    have n : ∀ b, ActiveRim B (fun t => t = z ∨ t = x) y b → B.toPlaneTri.adj x b := by
      rintro b ⟨yb,db|⟨w,(rfl|rfl),wb⟩⟩
      · have e := sparse b a db da (fun h => zy ⟨_,h,yb⟩) (fun h => zx ⟨_,h,xa⟩)
        exact (ya (e ▸ yb)).elim
      · exact (zy ⟨_,wb,yb⟩).elim
      · exact wb
    exact fun b c hb hc ne => T.link (n _ hb) hb.1 (n _ hc) hc.1 ne
  apply T.rot.passive.clique T.rot.toTriple7
  have n : ∀ b, ActiveRim B (fun t => t = y ∨ t = z) x b → B.toPlaneTri.adj y b := by
    rintro b ⟨xb,db|⟨w,(rfl|rfl),wb⟩⟩
    · exact miss _ xb db
    · exact wb
    · exact (zx ⟨_,wb,xb⟩).elim
  exact fun b c hb hc ne => T.link hb.1 (n _ hb) hc.1 (n _ hc) ne

end Apart7

end Conjectures.ArxivProblems.TriangularMinusOneAux
