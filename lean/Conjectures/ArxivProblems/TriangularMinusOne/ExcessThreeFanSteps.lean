import Conjectures.ArxivProblems.TriangularMinusOne.ExcessThreeCoreEnd

/-! ### ExcessThreePath -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}


namespace Triple7
variable {B : PhysPlane D V} {x y z : V}

lemma sigma (T : Triple7 B x y z) (W : V → ℤ) (hn : ∀ v, B.deg v < 6 → W v = 0) :
    B.toPlaneTri.sigma (fun v => (W v : ℝ)) = (W x : ℝ) + ((W y : ℝ) + W z) := by
  have nd := T.nd
  simp at nd
  unfold PlaneTri.sigma
  rw [← Finset.sum_subset (show B.posVerts ⊆ B.suppV from Finset.filter_subset _ _) (by
    intro v _ hv
    rw [B.mem_posVerts_iff] at hv
    rcases lt_or_eq_of_le (le_of_not_gt hv) with h|h
    · simp [hn v h]
    · simp [PlaneTri.defc,h] : ∀ v ∈ B.suppV, v ∉ B.posVerts →
      (W v : ℝ) * B.toPlaneTri.defc v = 0),T.pos,Finset.sum_insert (by simp [nd]),Finset.sum_pair nd.2]
  norm_num [PlaneTri.defc,T.dx,T.dy,T.dz]

lemma supported (T : Triple7 B x y z) (W : V → ℤ) (S : V → Prop)
    (hstar : ∀ u, S u → ∃ e, B.T.vert e = u ∧ B.deg u = 7 ∧
      P3StarValid (W u) (fun i => W (nbr7 B.T e i)))
    (lo : ∀ v, 0 ≤ W v) (up : ∀ v, ¬ S v → W v ≤ 6)
    (large : ∀ u v, ¬ S u → ¬ S v → B.toPlaneTri.adj u v → 6 < W u + W v →
      ∃ c, B.toPlaneTri.adj c u ∧ B.toPlaneTri.adj c v ∧ W u + W v ≤ 6 + W c)
    (hn : ∀ v, B.deg v < 6 → W v = 0) (score : 20 ≤ W x + (W y + W z)) : False := by
  apply p3_star_contra B W S hstar
  · intro d h k
    have := up _ h; have := up _ k; have := lo (B.toPlaneTri.oppLeft d); omega
  · intro d h k
    have := lo (B.toPlaneTri.oppLeft d); have := lo (B.toPlaneTri.oppRight d)
    by_contra! bad
    obtain ⟨c,hc,hc',hle⟩ := large _ _ h k ⟨d,rfl,rfl⟩ (by omega)
    rcases B.toSimplePlaneTri.common_nbr_of_adj_eq_opp (d := d) rfl rfl
      (B.toPlaneTri.adj_symm hc) (B.toPlaneTri.adj_symm hc') with e|e <;> rw [e] at hle <;> omega
  · intro v _ h
    have := up _ h; have := lo (B.wNext v); have := lo (B.wPrev v); omega
  · rw [T.sigma W hn]; exact_mod_cast score

def pathList (k i : Fin 7) : ℤ :=
  if i = 0 ∨ i = k then 6 else
  if i = 1 ∨ i = 6 ∨ i = k+1 ∨ i = k+6 then 4 else 0

lemma path_valid : ∀ k : Fin 7, k ≠ 0 → k ≠ 1 → k ≠ 6 → P3StarValid 8 (pathList k) := by
  unfold P3StarValid; decide

lemma regular_path (T : Triple7 B x y z)
    (xy : B.toPlaneTri.adj y x) (yz : B.toPlaneTri.adj y z) (xz : ¬ B.toPlaneTri.adj x z)
    (reg : ∀ u, B.toPlaneTri.adj y u → (B.toPlaneTri.adj x u ∨ B.toPlaneTri.adj z u) →
      6 ≤ B.deg u) : False := by
  obtain ⟨p,hp,hp'⟩ := xy
  obtain ⟨k,hk⟩ := (adj_center_iff_nbr7' B.toSimplePlaneTri T.dy hp _).mp yz
  have h0 : nbr7 B.T p 0 = x := hp'
  have nd := T.nd
  simp at nd
  have nk : k ≠ 0 := fun h => nd.1.2 (h0.symm.trans (h ▸ hk))
  have bad : ¬ (k = 1 ∨ k = 6) := by
    intro h
    apply xz; rw [← hk,← h0,nbr7_adj_iff B.toSimplePlaneTri T.dy hp]; exact h
  let W : V → ℤ := fun v => if v = y then 8 else if h : ∃ i, nbr7 B.T p i = v then pathList k h.choose else 0
  have wy : W y = 8 := by simp [W]
  have wr : ∀ i, W (nbr7 B.T p i) = pathList k i := by
    intro i
    have h : ∃ j, nbr7 B.T p j = nbr7 B.T p i := ⟨i,rfl⟩
    unfold W; rw [ite_eq_right (nbr7_ne_center B.toSimplePlaneTri hp i),dite_eq_left h,
      nbr7_inj B.toSimplePlaneTri T.dy hp h.choose_spec]
  have wx : W x = 6 := by rw [← h0,wr]; simp [pathList]
  have wz : W z = 6 := by rw [← hk,wr]; simp [pathList]
  have hup : ∀ u, u ≠ y → W u ≤ 6 ∧ (0 < W u → B.toPlaneTri.adj y u) := by
    intro u hu; unfold W; rw [ite_eq_right hu]
    split_ifs with h
    · exact ⟨by unfold pathList; split_ifs <;> omega,
        fun _ => (adj_center_iff_nbr7' B.toSimplePlaneTri T.dy hp u).mpr h⟩
    · simp
  refine T.supported W (fun u => u = y) ?_ ?_ (fun u h => (hup u h).1) ?_ ?_ (by omega)
  · rintro u rfl; exact ⟨p,hp,T.dy,by rw [wy,funext wr]; exact path_valid k nk (fun h => bad (.inl h)) (fun h => bad (.inr h))⟩
  · intro u; unfold W pathList; split_ifs <;> omega
  · intro u v hu hv _ h
    obtain ⟨a,a'⟩ := hup u hu; obtain ⟨b,b'⟩ := hup v hv
    exact ⟨y,a' (by omega),b' (by omega),by omega⟩
  · intro u hu
    have hdy := T.dy
    have ny : u ≠ y := by intro e; rw [e] at hu; omega
    by_contra hn
    obtain ⟨i,rfl⟩ : ∃ i, nbr7 B.T p i = u := by
      by_contra h; simp [W,ny,h] at hn
    rw [wr] at hn
    have r := reg _ (nbr7_adj_center' B.toSimplePlaneTri hp i)
    rw [← h0,← hk,nbr7_adj_iff B.toSimplePlaneTri T.dy hp,nbr7_adj_iff B.toSimplePlaneTri T.dy hp] at r
    have dx := T.dx; have dz := T.dz
    unfold pathList at hn
    split_ifs at hn with h1 h2
    · rcases h1 with rfl|rfl
      · rw [h0,dx] at hu; omega
      · rw [hk,dz] at hu; omega
    · have := r (by simpa [or_assoc] using h2); omega
    · contradiction

end Triple7

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreePatch -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}


lemma p3_patch (B : PhysPlane D V) (hp : B.toPlaneTri.totalP = 3)
    (S : V → Prop) (hpos : ∀ v ∈ B.posVerts, S v) (hn : ∀ v, S v → 6 ≤ B.deg v)
    (support : ∀ u v, S u → S v → B.toPlaneTri.adj u v →
      ∃ w, S w ∧ B.toPlaneTri.adj u w ∧ B.toPlaneTri.adj v w)
    {z : V} (hz : B.deg z < 6) : ∃ v, S v ∧ B.toPlaneTri.adj v z := by
  by_contra! far
  have nz : ¬ S z := by intro h; have := hn _ h; omega
  let W : V → ℤ := fun u => if S u then 6 else if u = z then -2 else 0
  have lo : ∀ v, -2 ≤ W v ∧ W v ≤ 6 := by intro v; unfold W; split_ifs <;> omega
  have up : ∀ v, ¬ S v → W v ≤ 0 := by intro v hv; unfold W; rw [ite_eq_right hv]; split_ifs <;> omega
  have near : ∀ u v, S u → B.toPlaneTri.adj u v → 0 ≤ W v := by
    intro u v hu hv
    have h : v ≠ z := fun h => far _ hu (h ▸ hv)
    unfold W; rw [ite_eq_right h]; split_ifs <;> omega
  apply p3_star_contra B W (fun _ => False) (fun _ h => h.elim)
  · intro d _ _
    have := lo (B.T.vert d); have := lo (B.T.head d); have := lo (B.toPlaneTri.oppLeft d)
    by_cases h : S (B.T.vert d)
    · have := near _ _ h (B.toPlaneTri.adj_vert_oppLeft d); omega
    have := up _ h; omega
  · intro d _ _
    have := lo (B.T.vert d); have := lo (B.T.head d)
    by_cases h : S (B.T.vert d)
    · have := near _ _ h (B.toPlaneTri.adj_vert_oppLeft d)
      have := near _ _ h (B.toPlaneTri.adj_vert_oppRight d)
      by_cases k : S (B.T.head d)
      · obtain ⟨w,hw,h₁,h₂⟩ := support _ _ h k ⟨d,rfl,rfl⟩
        have ww : W w = 6 := by simp [W,hw]
        rcases B.toSimplePlaneTri.common_nbr_of_adj_eq_opp (d := d) rfl rfl h₁ h₂ with e|e <;>
          rw [e] at ww <;> omega
      have := up _ k; omega
    have := up _ h
    by_cases k : S (B.T.head d)
    · have := near _ _ k (B.toPlaneTri.adj_head_oppLeft d)
      have := near _ _ k (B.toPlaneTri.adj_head_oppRight d)
      omega
    have := up _ k
    have := lo (B.toPlaneTri.oppLeft d)
    have := lo (B.toPlaneTri.oppRight d); omega
  · intro v hv _
    have := lo v; have := lo (B.wPrev v); have := lo (B.wNext v)
    by_cases h : S v
    · obtain ⟨d,hd,hd',_⟩ := B.wall_three_sectors v hv
      have := near v (B.wPrev v) h ⟨d,hd,hd'⟩
      omega
    have := up _ h; omega
  · have nz' : z ∉ B.posVerts := fun h => nz (hpos _ h)
    have sub : insert z B.posVerts ⊆ B.suppV :=
      Finset.insert_subset (mem_suppV_of_ne6 B.toPlaneTri (by omega)) (Finset.filter_subset _ _)
    unfold PlaneTri.sigma
    rw [← Finset.sum_subset sub (by
      intro u _ h
      simp only [Finset.mem_insert,not_or] at h
      by_cases k : S u
      · have he : B.deg u = 6 := le_antisymm (le_of_not_gt fun g => h.2 (B.mem_posVerts_iff.mpr g)) (hn u k)
        simp [PlaneTri.defc,he]
      simp [W,h.1,k] : ∀ u ∈ B.suppV, u ∉ insert z B.posVerts →
        (W u : ℝ) * B.toPlaneTri.defc u = 0), Finset.sum_insert nz']
    have s : ∑ u ∈ B.posVerts, (W u : ℝ) * B.toPlaneTri.defc u = 18 := by
      calc
        _ = 6 * ((∑ u ∈ B.posVerts, B.toPlaneTri.defc u : ℤ) : ℝ) := by
          rw [Int.cast_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun u hu => by simp [W,hpos u hu])
        _ = _ := by rw [B.sum_defc_posVerts_eq_totalP,hp]; norm_num
    rw [s,show W z = -2 by simp [W,nz]]
    have h : (B.toPlaneTri.defc z : ℝ) ≤ -1 := by
      exact_mod_cast (show B.toPlaneTri.defc z ≤ -1 by unfold PlaneTri.defc; omega)
    push_cast; linarith

namespace Triple7
variable {B : PhysPlane D V} {x y z : V}

lemma path_cover (T : Triple7 B x y z) {v w : V}
    (xv : B.toPlaneTri.adj x v) (yv : B.toPlaneTri.adj y v)
    (yw : B.toPlaneTri.adj y w) (zw : B.toPlaneTri.adj z w)
    (yx : B.toPlaneTri.adj y x) (yz : B.toPlaneTri.adj y z)
    (dv : 6 ≤ B.deg v) (dw : 6 ≤ B.deg w) {a : V} (ha : B.deg a < 6) :
    B.toPlaneTri.adj y a ∨ B.toPlaneTri.adj x a ∨ B.toPlaneTri.adj z a ∨
    B.toPlaneTri.adj v a ∨ B.toPlaneTri.adj w a := by
  let S := fun t => t = y ∨ t = x ∨ t = z ∨ t = v ∨ t = w
  have hx := T.dx; have hy := T.dy; have hz := T.dz
  have hs : ∀ {u t}, B.toPlaneTri.adj u t → B.toPlaneTri.adj t u := fun h => B.toPlaneTri.adj_symm h
  have aux : ∀ u, S u → u ≠ y → ∃ t, S t ∧ B.toPlaneTri.adj y t ∧ B.toPlaneTri.adj u t := by
    rintro u (h|rfl|rfl|rfl|rfl) hn
    · exact (hn h).elim
    · exact ⟨v,by simp [S],yv,xv⟩
    · exact ⟨w,by simp [S],yw,zw⟩
    · exact ⟨x,by simp [S],yx,hs xv⟩
    · exact ⟨z,by simp [S],yz,hs zw⟩
  have near : ∀ u, S u → u ≠ y → B.toPlaneTri.adj y u := by
    unfold S; grind only
  obtain ⟨u,hu,hua⟩ := p3_patch B T.hp S (by simp [T.pos,S])
    (by unfold S; grind only) (by
      intro u t hu ht h
      have n := p3_ne (G := B) h
      by_cases a : u = y
      · subst u; exact aux t ht n.symm
      by_cases b : t = y
      · subst t; obtain ⟨l,hl,h1,h2⟩ := aux u hu a
        exact ⟨l,hl,h2,h1⟩
      exact ⟨y,by simp [S],hs (near _ hu a),hs (near _ ht b)⟩) ha
  unfold S at hu; grind only

end Triple7

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeFanBase -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}


namespace Slit
variable {T : DartTri D V} {C : Finset D} {S : Finset V}

lemma Trace.append {a b c : D} {L M : List D} {ns ms : List ℕ}
    (h : Trace T C a b L ns) (k : Trace T C b c M ms) :
    Trace T C a c (L ++ M) (ns ++ ms) := by
  induction h with
  | nil => exact k
  | cons ht _ ih => exact .cons ht (ih k)

def both (T : DartTri D V) (L : List D) := L.flatMap (fun d => [d,T.twin d])

lemma both_mem {d : D} {L : List D} : d ∈ both T L ↔ d ∈ L ∨ T.twin d ∈ L := by
  simp only [both,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨e,he,rfl|rfl⟩
    · exact .inl he
    · rw [T.twin_invol]; exact .inr he
  · rintro (h|h)
    · exact ⟨d,h,.inl rfl⟩
    · exact ⟨T.twin d,h,.inr (T.twin_invol _).symm⟩

lemma Tree.grow (H : Tree T C S) {M : List D} (hn : M.Nodup) (he : M.toFinset = C)
    (L : List D) (hL : (L.map T.head).Nodup)
    (src : ∀ d ∈ L, T.vert d ∈ S) (fresh : ∀ d ∈ L, T.head d ∉ S) :
    Tree T (both T L ++ M).toFinset ((L.map T.head).toFinset ∪ S) ∧ (both T L ++ M).Nodup := by
  induction L with
  | nil => simpa [both,he] using And.intro H hn
  | cons a L ih =>
    rw [List.map_cons,List.nodup_cons] at hL
    obtain ⟨h,n⟩ := ih hL.2 (fun d h => src d (by simp [h])) (fun d h => fresh d (by simp [h]))
    have hs := src a (by simp)
    have ht := fresh a (by simp)
    let S' := (L.map T.head).toFinset ∪ S
    have hy : T.head a ∉ S' := by simp [S',hL.1,ht]
    have hx : T.vert a ∈ S' := Finset.mem_union_right _ hs
    have ha : a ∉ both T L ++ M := fun k =>
      hy (h.src _ (h.tw _ (List.mem_toFinset.mpr k)))
    have hb : T.twin a ∉ both T L ++ M := fun k => hy (h.src _ (List.mem_toFinset.mpr k))
    have ab : a ≠ T.twin a := fun e => hy (show T.vert (T.twin a) ∈ S' by rw [← e]; exact hx)
    rw [show both T (a::L) ++ M = a :: T.twin a :: (both T L ++ M) by simp [both]]
    constructor
    · simpa only [List.map_cons,List.toFinset_cons,Finset.insert_union] using h.leaf (d := a) rfl rfl hx hy
    · simp [ab,ha,hb,n]

def visit (T : DartTri D V) (p : D) (L : List D) : List D :=
  p :: (both T L ++ [T.twin p])

lemma visit_perm {I : Type*} (T : DartTri D V) (f : I → D) (g : I → List D) (L : List I) :
    (L.flatMap fun i => visit T (f i) (g i)).Perm
      (both T (L.flatMap g) ++ both T (L.map f)) := by
  induction L with
  | nil => simp [both]
  | cons i L ih =>
    have h : (visit T (f i) (g i)).Perm (both T (g i) ++ [f i,T.twin (f i)]) :=
      (List.perm_middle).symm
    have k := h.append ih
    let a := both T (g i)
    let b := [f i,T.twin (f i)]
    let c := both T (L.flatMap g)
    let d := both T (L.map f)
    have sw : ((a ++ b) ++ (c ++ d)).Perm ((a ++ c) ++ (b ++ d)) := by
      rw [List.append_assoc,List.append_assoc a c,← List.append_assoc b,← List.append_assoc c]
      exact List.Perm.append_left _ (List.perm_append_comm.append_right _)
    simpa only [a,b,c,d,List.flatMap_cons,List.map_cons,both,List.flatMap_append] using k.trans sw

end Slit

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeFan -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}


namespace Slit
abbrev Seven := Fin 7

def run7 {α : Type*} (g : Seven → List α) := (List.finRange 7).flatMap g

lemma mem_run {α : Type*} {g : Seven → List α} {u : α} : u ∈ run7 g ↔ ∃ i, u ∈ g i := by
  simp [run7]

lemma run7_eq {α : Type*} (l : Seven → List α) :
      run7 l = l 0 ++ (l 1 ++ (l 2 ++ (l 3 ++ (l 4 ++ (l 5 ++ (l 6 ++ [])))))) := by
    rw [run7,show List.finRange 7 = [0,1,2,3,4,5,6] by decide]
    simp

lemma trace7 {T : DartTri D V} {C : Finset D}
    {f : Seven → D} {g : Seven → List D} {ns : Seven → List ℕ}
    (tr : ∀ i, Trace T C (f i) (f (i+1)) (g i) (ns i)) :
    Trace T C (f 0) (f 0) (run7 g) (run7 ns) := by
  rw [run7_eq,run7_eq]
  exact (tr 0).append ((tr 1).append ((tr 2).append ((tr 3).append
    ((tr 4).append ((tr 5).append ((tr 6).append (.nil _)))))))

set_option maxHeartbeats 1000000 in
theorem fan_contour (G : HomotopyDiskPlane D V) (y : V)
    (f : Seven → D) (g : Seven → List D) (ns : Seven → List ℕ)
    (src : ∀ i, G.T.vert (f i) = y)
    (ne : ∀ i, G.T.head (f i) ≠ y)
    (inj : Function.Injective (fun i => G.T.head (f i)))
    (sub : ∀ i d, d ∈ g i → G.T.vert d = G.T.head (f i))
    (fresh : ∀ d ∈ run7 g, G.T.head d ≠ y ∧ ∀ i, G.T.head d ≠ G.T.head (f i))
    (nod : ((run7 g).map G.T.head).Nodup)
    (exc : ∀ v, G.deg v ≠ 6 → v = y ∨ (∃ i, G.T.head (f i) = v) ∨ ∃ d ∈ run7 g, G.T.head d = v)
    (localTr : ∀ (i : Seven) (C : Finset D),
      (∀ d ∈ C, G.T.vert d = G.T.head (f i) → d = G.T.twin (f i) ∨ d ∈ g i) →
      (∀ e ∈ g i, ∀ d ∈ C, G.T.vert d = G.T.head e → d = G.T.twin e) →
      Trace G.T C (f i) (f (i+1)) (visit G.T (f i) (g i)) (ns i)) :
    sweep (run7 ns) 0 = ((0,0),-2) := by
  let L := (List.finRange 7).map f
  let A := run7 g
  let C := (both G.T A ++ both G.T L).toFinset
  let S := (L.map G.T.head).toFinset ∪ {y}
  have mem : ∀ d, d ∈ L ↔ ∃ i, f i = d := by simp [L]
  have hv : ∀ u, u ∈ S ↔ (∃ i, G.T.head (f i) = u) ∨ u = y := by simp [S,L,or_comm]
  have nl : (L.map G.T.head).Nodup := by
    unfold L; rw [List.map_map]
    exact (List.nodup_finRange _).map inj
  obtain ⟨h,n⟩ := (Tree.root G.T y).grow (M := []) (by simp) (by simp) L nl
    (by intro d hd; obtain ⟨i,rfl⟩ := (mem _).mp hd; simp [src])
    (by intro d hd; obtain ⟨i,rfl⟩ := (mem _).mp hd; simp [ne])
  rw [List.append_nil] at h n
  have av : ∀ d ∈ A, G.T.vert d ∈ S := by
    intro d hd
    obtain ⟨i,hi⟩ := mem_run.mp hd
    exact (hv _).mpr (.inl ⟨i,(sub i d hi).symm⟩)
  have ah : ∀ d ∈ A, G.T.head d ∉ S := by
    intro d hd hh
    rcases (hv _).mp hh with ⟨i,e⟩|e
    · exact (fresh d hd).2 i e.symm
    · exact (fresh d hd).1 e
  obtain ⟨H,N⟩ := h.grow n rfl A nod av ah
  have perm := visit_perm G.T f g (List.finRange 7)
  have tr : ∀ d, d ∈ C → d ∈ A ∨ G.T.twin d ∈ A ∨ d ∈ L ∨ G.T.twin d ∈ L := by
    simp only [C,List.mem_toFinset,List.mem_append,both_mem]; tauto
  have sh : ∀ d ∈ L, G.T.vert d = y := by
    intro d hd; obtain ⟨i,rfl⟩ := (mem _).mp hd; exact src i
  have tp : ∀ d, G.T.head (G.T.twin d) = G.T.vert d := by
    intro d; unfold DartTri.head; rw [G.T.twin_invol]
  have trc : ∀ i, Trace G.T C (f i) (f (i+1)) (visit G.T (f i) (g i)) (ns i) := by
    intro i; apply localTr
    · intro d hd he
      have hm := (hv _).mpr (.inl ⟨i,he.symm⟩)
      rcases tr _ hd with a|a|a|a
      · obtain ⟨j,hj⟩ := mem_run.mp a
        have hji := inj ((sub _ _ hj).symm.trans he)
        subst j; exact .inr hj
      · exact (ah _ a ((tp d).symm ▸ hm)).elim
      · exact (ne i (he.symm.trans (sh _ a))).elim
      · obtain ⟨j,hj⟩ := (mem _).mp a
        have hji := inj (show G.T.head (f j) = G.T.head (f i) by rw [hj,tp,he])
        subst j; left; rw [hj,G.T.twin_invol]
    · intro e he d hd hvd
      have ea : e ∈ A := mem_run.mpr ⟨i,he⟩
      have no : G.T.vert d ∉ S := by rw [hvd]; exact ah _ ea
      rcases tr _ hd with a|a|a|a
      · exact (no (av _ a)).elim
      · have de := List.inj_on_of_nodup_map nod a ea ((tp d).trans hvd)
        rw [← de,G.T.twin_invol]
      · exact (no ((hv _).mpr (.inr (sh _ a)))).elim
      · obtain ⟨j,hj⟩ := (mem _).mp a
        exact (no ((hv _).mpr (.inl ⟨j,by rw [hj,tp]⟩))).elim
  refine contour G H ?_ (trace7 trc) (perm.nodup_iff.mpr N) ?_
  · intro v h₆
    rcases exc v h₆ with hy|hs|ha
    · exact Finset.mem_union_right _ ((hv v).mpr (.inr hy))
    · exact Finset.mem_union_right _ ((hv v).mpr (.inl hs))
    · exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ha))
  · ext d; exact (List.mem_toFinset.trans (perm.mem_iff.trans List.mem_toFinset.symm))

end Slit

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeFanSteps -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}


namespace Slit

abbrev Tip := ℕ × ℕ

def twig (T : DartTri D V) (d : D) (a : Tip) := T.rotVInv^[a.1] (T.twin d)

def sectors (m : ℕ) : List Tip → List ℕ
  | [] => [m,1]
  | [a] => [a.1,a.2,m-a.1,1]
  | [a,b] => [a.1,a.2,b.1-a.1,b.2,m-b.1,1]
  | _ => []

def proper (m : ℕ) : List Tip → Bool
  | [] => true
  | [a] => decide (0 < a.1 ∧ a.1 < m)
  | [a,b] => decide (0 < a.1 ∧ a.1 < b.1 ∧ b.1 < m)
  | _ => false

lemma visit_trace (G : PlaneTri D V) (d e : D) (L : List Tip) (C : Finset D)
    (rot : G.T.rotVInv d = e) (hl : proper (G.deg (G.T.head d)) L)
    (deg : ∀ a ∈ L, G.deg (G.T.head (twig G.T d a)) = a.2)
    (out : ∀ t ∈ C, G.T.vert t = G.T.head d → t = G.T.twin d ∨ t ∈ L.map (twig G.T d))
    (leaf : ∀ s ∈ L.map (twig G.T d), ∀ t ∈ C, G.T.vert t = G.T.head s → t = G.T.twin s) :
    Trace G.T C d e (visit G.T d (L.map (twig G.T d))) (sectors (G.deg (G.T.head d)) L) := by
  have last : Turn G.T C (G.T.twin d) e 1 :=
    ⟨by decide,by rw [G.T.twin_invol]; exact rot,fun j h k => by omega⟩
  have tail := Trace.cons last (.nil _)
  have endTurn : ∀ a ∈ L, Turn G.T C (twig G.T d a) (G.T.twin (twig G.T d a)) a.2 :=
    fun a ha => at_leaf G rfl (deg a ha) (leaf _ (List.mem_map.mpr ⟨a,ha,rfl⟩))
  rcases L with _|⟨a,_|⟨b,_|⟨c,L⟩⟩⟩
  · exact .cons (at_leaf G rfl rfl (by simpa using out)) tail
  · simp only [proper,decide_eq_true_eq] at hl
    obtain ⟨h,k⟩ := at_two G (C := C) (a := d) (b := twig G.T d a) rfl hl.1 hl.2 rfl
      (by simpa using out)
    exact .cons h (.cons (endTurn a (by simp)) (.cons k tail))
  · simp only [proper,decide_eq_true_eq] at hl
    obtain ⟨h,k,l⟩ := at_three G (C := C) (a := G.T.twin d) (b := twig G.T d a) (c := twig G.T d b)
      (show G.T.vert (G.T.twin d) = G.T.head d from rfl) hl.1 hl.2.1 hl.2.2 rfl rfl (by simpa using out)
    rw [G.T.twin_invol] at h
    exact .cons h (.cons (endTurn a (by simp)) (.cons k (.cons (endTurn b (by simp)) (.cons l tail))))
  · simp [proper] at hl

def fanSteps (m : Seven → ℕ) (L : Seven → List Tip) : List ℕ :=
  run7 (fun i => sectors (m i) (L i))

lemma fan (G : HomotopyDiskPlane D V) (B : PhysPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) {y : V} {p : D} (dy : B.deg y = 7) (hp : B.T.vert p = y)
    (m : Seven → ℕ) (L : Seven → List Tip)
    (hm : ∀ i, B.deg (nbr7 B.T p i) = m i)
    (hl : ∀ i, proper (m i) (L i))
    (hd : ∀ i, ∀ a ∈ L i, B.deg (B.T.head (twig B.T (B.T.rotVInv^[i.val] p) a)) = a.2)
    (fresh : ∀ i, ∀ a ∈ L i, let v := B.T.head (twig B.T (B.T.rotVInv^[i.val] p) a)
                             v ≠ y ∧ ¬ B.toPlaneTri.adj y v)
    (hn : (run7 (fun i => (L i).map (fun a => B.T.head (twig B.T (B.T.rotVInv^[i.val] p) a)))).Nodup)
    (hexc : ∀ v, B.deg v ≠ 6 → v = y ∨ B.toPlaneTri.adj y v ∨
      ∃ i, ∃ a ∈ L i, B.T.head (twig B.T (B.T.rotVInv^[i.val] p) a) = v) :
    sweep (fanSteps m L) 0 = ((0,0),-2) := by
  let f := fun i : Seven => B.T.rotVInv^[i.val] p
  let g := fun i => (L i).map (twig B.T (f i))
  have ht : G.T = B.T := congrArg PlaneTri.T hG
  have hg : G.deg = B.deg := congrArg PlaneTri.deg hG
  have h := fan_contour G y f g (fun i => sectors (m i) (L i))
  rw [ht,hg] at h
  apply h
  · intro i; unfold f; rw [vert_rotVInv_iter,hp]
  · exact nbr7_ne_center B.toSimplePlaneTri hp
  · exact nbr7_inj B.toSimplePlaneTri dy hp
  · intro i d hmem
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hmem
    unfold twig; rw [vert_rotVInv_iter]; rfl
  · intro d hd'
    obtain ⟨i,hi⟩ := mem_run.mp hd'
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
    exact ⟨(fresh _ _ ha).1,fun j e => (fresh _ _ ha).2
      ((adj_center_iff_nbr7' B.toSimplePlaneTri dy hp _).mpr ⟨j,e.symm⟩)⟩
  · simpa only [run7,g,f,List.map_flatMap,List.map_map,Function.comp_def] using hn
  · intro v hv
    rcases hexc _ hv with e|he|⟨i,a,ha,he⟩
    · exact .inl e
    · exact .inr (.inl ((adj_center_iff_nbr7' B.toSimplePlaneTri dy hp v).mp he))
    · exact .inr (.inr ⟨_,mem_run.mpr ⟨i,List.mem_map.mpr ⟨a,ha,rfl⟩⟩,he⟩)
  · intro i C out leaf
    have hrot : B.T.rotVInv (f i) = f (i+1) := by
      unfold f
      rw [add_comm i 1]
      exact rotVInv_add_fin7' B.toPlaneTri dy hp 1 i
    have e : B.deg (B.T.head (f i)) = m i := hm i
    rw [← e]
    exact visit_trace B.toPlaneTri _ _ _ _ hrot (by rw [e]; exact hl i) (hd i) out leaf

end Slit

end Conjectures.ArxivProblems.TriangularMinusOneAux
