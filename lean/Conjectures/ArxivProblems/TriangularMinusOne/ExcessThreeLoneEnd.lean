import Conjectures.ArxivProblems.TriangularMinusOne.ExcessThreeWebWeight

/-! ### ExcessThreeNegative -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

variable {B : PhysPlane D V} {x y z u v k m : V} {H : HomotopyDiskPlane D V}
  {f g h : Fin 7 → V}

namespace Web7
set_option maxHeartbeats 1500000 in
lemma impossible (A : Web7 B x y z u v k m f g h) (R : Split B H x y z u v k m)
    (apart : ¬ B.toPlaneTri.adj v z) : False := by
  let W := weight f g h z
  let S := fun a => a = x ∨ a = y ∨ a = z
  obtain ⟨F,G,J,wz⟩ := A.vals
  change ∀ i, W (f i) = fw i at F
  change ∀ i, W (g i) = gw i at G
  change ∀ i, W (h i) = hw i at J
  change W z = 6 at wz
  have wx : W x = 6 := by rw [← A.g1,G]; rfl
  have wy : W y = 6 := by rw [← A.f1,F]; rfl
  have wv : W v = 6 := by rw [← A.f2,F]; rfl
  have wu : W u = 0 := by rw [← A.f0,F]; rfl
  have wm : W m = -2 := by rw [← A.h2,J]; rfl
  have wk : W k = 0 := by
    by_cases e : ∃ i, f i = k
    · obtain ⟨i,ei⟩ := e
      have adj := A.vk
      rw [← ei,← A.f2,A.F.link] at adj
      rcases adj with rfl|rfl
      · rw [← ei,F]; rfl
      · have : y = k := A.f1.symm.trans ei
        have := R.dy; have := R.hk; have := R.neg k; have := (R.neg k).mpr (.inr (.inl rfl))
        grind only
    have ng : ¬ ∃ i, g i = k := fun ⟨i,ei⟩ => A.yk (ei ▸ A.G.adj i)
    have nh : ¬ ∃ i, h i = k := fun ⟨i,ei⟩ => A.zk (ei ▸ A.J.adj i)
    have nz : k ≠ z := fun e => apart (e ▸ A.vk)
    simp [W,weight,e,ng,nh,nz]
  have classify : ∀ a, W a = 6 ∨ W a = 2 ∨ W a = 0 ∨ W a = -2 := by
    intro a; unfold W weight fw gw hw; split_ifs <;> decide
  have lim : ∀ a, -2 ≤ W a ∧ W a ≤ 6 := by intro a; have := classify a; omega
  have neg : ∀ a, W a < 0 → a = h 1 ∨ a = h 2 := by
    intro a lt
    unfold W weight at lt; split_ifs at lt with i j l
    · have : ∀ i, 0 ≤ fw i := by decide
      exact (not_le.mpr lt (this _)).elim
    · have aux : ∀ i, gw i < 0 → i = 6 := by decide
      left; rw [← j.choose_spec,aux _ lt,A.g6]
    · have aux : ∀ i, hw i < 0 → i = 1 ∨ i = 2 := by decide
      rw [← l.choose_spec]; rcases aux _ lt with e|e <;> rw [e] <;> simp
    · omega
    · omega
  have support : ∀ a, 2 < W a → S a ∨ a = v := by
    intro a lt
    unfold W weight at lt; split_ifs at lt with i j l e
    · have aux : ∀ i, 2 < fw i → i = 1 ∨ i = 2 := by decide
      rw [← i.choose_spec]; rcases aux _ lt with h|h
      · rw [h,A.f1]; exact .inl (.inr (.inl rfl))
      · rw [h,A.f2]; exact .inr rfl
    · have aux : ∀ i, 2 < gw i → i = 1 ∨ i = 2 := by decide
      rw [← j.choose_spec]; rcases aux _ lt with h|h
      · rw [h,A.g1]; exact .inl (.inl rfl)
      · rw [h,A.g2]; exact .inr rfl
    · exact (not_le.mpr lt ((by decide : ∀ i, hw i ≤ 2) _)).elim
    · exact .inl (.inr (.inr e))
    · omega
  refine patch_contra B W S (fun a => a = v) ?_ lim ?_ ?_ ?_ ?_ (R.score W wx wy wz wu wk wm)
  · rintro a (rfl|rfl|rfl)
    · exact A.F.test W fw F (by rw [wx]; exact tests.1)
    · exact A.G.test W gw G (by rw [wy]; exact tests.2.1)
    · exact A.J.test W hw J (by rw [wz]; exact tests.2.2)
  · rintro _ b rfl vb
    by_contra! lt
    rcases neg _ lt with rfl|rfl <;> exact A.noC _ vb (A.J.adj _)
  · intro a b ha hb ne
    rcases neg a ha with rfl|rfl <;> rcases neg b hb with rfl|rfl
    · exact (ne rfl).elim
    · rw [A.J.link]; decide
    · rw [A.J.link]; decide
    · exact (ne rfl).elim
  · rintro _ b rfl off vb big
    have := lim b
    have nz : b ≠ z := fun e => apart (e ▸ vb)
    by_cases i : ∃ i, f i = b
    · exact ⟨x,B.toPlaneTri.adj_symm R.xv,B.toPlaneTri.adj_symm (i.choose_spec ▸ A.F.adj _),by omega⟩
    by_cases j : ∃ j, g j = b
    · exact ⟨y,B.toPlaneTri.adj_symm R.yv,B.toPlaneTri.adj_symm (j.choose_spec ▸ A.G.adj _),by omega⟩
    by_cases l : ∃ l, h l = b
    · exact (A.noC b vb (l.choose_spec ▸ A.J.adj _)).elim
    have val : W b = 0 := by simp [W,weight,i,j,l,nz]
    omega
  · intro a ha e; by_contra! lt; exact e ((support a lt).resolve_left ha)

end Web7

lemma Split.impossible (R : Split B H x y z u v k m) (G : HomotopyDiskPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) : False := by
  by_cases vz : B.toPlaneTri.adj v z
  · exact R.joined_case vz
  by_cases zu : B.toPlaneTri.adj z u
  · obtain ⟨p,j,N|N⟩ := R.orient vz zu
    · obtain ⟨f,g,h,A⟩ := N.web G hG; exact A.impossible R vz
    · obtain ⟨f,g,h,A⟩ := N.web G hG; exact A.impossible R.reverse vz
  apply R.far
  refine ⟨(R.pairs vz).apart,?_⟩
  intro a va za
  rw [R.zrow] at za
  rcases (R.vzrow _).mp va with rfl|e
  · exact zu za
  · exact Middle.impossible (c := a) ⟨R,vz,e,za⟩

lemma Lone.negative (L : Lone B x y z u v) (G : HomotopyDiskPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) (du : B.deg u < 6) : False := by
  obtain ⟨H,k,m,R⟩ := L.raise G hG du
  obtain ⟨a,b,Q,va,zb⟩ := R.matched G hG
  exact Split.impossible (H := H) (B := B) (x := x) (y := y) (z := z) (u := u) (v := v)
    (k := a) (m := b) ⟨Q,va,zb⟩ G hG


end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeRegular -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

variable {B : PhysPlane D V} {x y z u v a b c d : V}

lemma square_four (ab : B.toPlaneTri.adj a b) (bc : B.toPlaneTri.adj b c)
    (cd : B.toPlaneTri.adj c d) (da : B.toPlaneTri.adj d a) (ac : ¬ B.toPlaneTri.adj a c)
    (bd : ¬ B.toPlaneTri.adj b d) (an : a ≠ c) (bn : b ≠ d) :
    ∃ w, B.deg w = 4 ∧ B.toPlaneTri.adj w a ∧ B.toPlaneTri.adj w b ∧
      B.toPlaneTri.adj w c ∧ B.toPlaneTri.adj w d := by
  have h : B.toPlaneTri.isChordless [a,b,c,d] := by
    refine ⟨by simp,?_,?_,?_⟩
    · have := p3_ne (G := B) ab; have := p3_ne (G := B) bc; have := p3_ne (G := B) cd
      have := p3_ne (G := B) da; simp; grind only
    · intro ⟨i,h⟩; change i < 4 at h
      interval_cases i
      · exact ab
      · exact bc
      · exact cd
      · simp only [List.length_cons,List.length_nil]; exact da
    · intro ⟨i,h⟩ ⟨j,k⟩ h1 h2
      change i < 4 at h; change j < 4 at k
      change (i+1) % 4 ≠ j at h1; change (j+1) % 4 ≠ i at h2
      interval_cases i <;> interval_cases j
      all_goals first
        | exact absurd rfl h1 | exact absurd rfl h2
        | exact fun t => p3_ne (G := B) t rfl
        | exact ac | exact ac ∘ B.toPlaneTri.adj_symm
        | exact bd | exact bd ∘ B.toPlaneTri.adj_symm
  obtain ⟨w,_,dw,hw,_⟩ := (B.lemma_cycles_4_5 h).1 rfl
  exact ⟨w,dw,hw _ (by simp),hw _ (by simp),hw _ (by simp),hw _ (by simp)⟩

lemma Ring7.long_gap {f : Fin 7 → V} (F : Ring7 B x f) (i j : Fin 7)
    (gap : j = i+3 ∨ j = i+4) (ax : a ≠ x) (off : ¬ B.toPlaneTri.adj x a)
    (ai : B.toPlaneTri.adj a (f i)) (aj : B.toPlaneTri.adj a (f j)) : False := by
  have test : ∀ i j : Fin 7, j = i+3 ∨ j = i+4 →
      i ≠ j ∧ ¬ (j = i+1 ∨ j = i+6) ∧
        ∀ k, (i = k+1 ∨ i = k+6) → ¬ (j = k+1 ∨ j = k+6) := by decide
  obtain ⟨ne,na,h⟩ := test i j gap
  obtain ⟨w,_,wx,wi,_,wj⟩ := square_four (B := B) (F.adj i) (B.toPlaneTri.adj_symm ai)
    aj (B.toPlaneTri.adj_symm (F.adj j)) off (fun e => na ((F.link _ _).mp e))
    ax.symm (fun e => ne (F.inj e))
  obtain ⟨k,rfl⟩ := F.onto w (B.toPlaneTri.adj_symm wx)
  exact h _ ((F.link _ _).mp wi) ((F.link _ _).mp wj)

structure RegularEdge (B : PhysPlane D V) (x y z u v : V) : Prop extends Lone B x y z u v where
  du : B.deg u = 6
  dv : B.deg v = 6

namespace RegularEdge

lemma rev (R : RegularEdge B x y z u v) : RegularEdge B y x z u v :=
  ⟨R.toLone.reverse,R.du,R.dv⟩

lemma swap (R : RegularEdge B x y z u v) : RegularEdge B x y z v u :=
  ⟨R.toLone.switch,R.dv,R.du⟩

lemma only (R : RegularEdge B x y z u v) (xa : B.toPlaneTri.adj x a)
    (ya : B.toPlaneTri.adj y a) : a = u ∨ a = v :=
  only_two (B := B) R.xy R.xu R.yu R.xv R.yv R.uv xa ya

lemma safe (R : RegularEdge B x y z u v) (xa : B.toPlaneTri.adj x a)
    (ya : B.toPlaneTri.adj y a) : B.deg a = 6 := by
  rcases R.only xa ya with rfl|rfl
  · exact R.du
  · exact R.dv

lemma separated (R : RegularEdge B x y z u v) (zu : ¬ B.toPlaneTri.adj z u)
    (zv : ¬ B.toPlaneTri.adj z v) :
    (∀ a, B.toPlaneTri.adj x a → ¬ B.toPlaneTri.adj z a) ∨
    (∀ b, B.toPlaneTri.adj y b → ¬ B.toPlaneTri.adj z b) := by
  by_contra! bad
  obtain ⟨⟨a,xa,za⟩,b,yb,zb⟩ := bad
  have sym : ∀ {l r}, B.toPlaneTri.adj l r → B.toPlaneTri.adj r l := fun h => B.toPlaneTri.adj_symm h
  have miss : ∀ t, B.toPlaneTri.adj z t → B.toPlaneTri.adj x t → B.toPlaneTri.adj y t → False := by
    intro t zt xt yt
    rcases R.only xt yt with rfl|rfl
    · exact zu zt
    · exact zv zt
  have xb := fun h => miss b zb h yb
  have ya := miss a za xa
  have ba : ¬ B.toPlaneTri.adj b a := by
    intro h
    have xn : x ≠ b := fun e => R.xz (sym (e ▸ zb))
    have yn : y ≠ a := fun e => R.yz (sym (e ▸ za))
    obtain ⟨w,dw,wx,wy,_⟩ := square_four (B := B) R.xy yb h (sym xa) xb ya xn yn
    have := R.safe (sym wx) (sym wy); omega
  obtain ⟨w,dw,xw,yw⟩ := pentagon_neg (G := B) R.xy yb (sym zb) za (sym xa)
    xb R.yz ba (fun e => R.xz (sym e)) (fun e => ya (sym e))
  have := R.safe xw yw; omega

lemma frame (R : RegularEdge B x y z u v) :
    ∃ f, Ring7 B x f ∧ f 0 = y ∧ f 1 = u ∧ f 6 = v := by
  obtain ⟨f,F,h0,h1⟩ := Ring7.build (B := B) R.dx R.xy R.xu R.yu
  exact ⟨f,F,h0,h1,F.last h0 h1 R.xv R.yv R.uv.symm⟩

end RegularEdge

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeRegularProfile -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

variable {B : PhysPlane D V} {x y z u v a b : V} {f : Fin 7 → V}

def Backed (B : PhysPlane D V) (W : V → ℤ) (a b : V) : Prop :=
  ∀ l r, (∀ c, B.toPlaneTri.adj a c → B.toPlaneTri.adj b c → c = l ∨ c = r) →
    W a + W b ≤ 6 + W l + W r

lemma Backed.symm {W : V → ℤ} (h : Backed B W a b) : Backed B W b a := by
  intro l r f
  rw [add_comm (W b)]
  exact h l r (fun c p q => f c q p)

lemma Backed.one {W : V → ℤ} (lo : ∀ t, 0 ≤ W t) {c : V}
    (ac : B.toPlaneTri.adj a c) (bc : B.toPlaneTri.adj b c)
    (le : W a + W b ≤ 6 + W c) : Backed B W a b := by
  intro l r h
  have := lo l; have := lo r
  rcases h _ ac bc with e|e <;> rw [e] at le <;> omega

lemma Backed.two {W : V → ℤ} {c d : V} (cd : c ≠ d)
    (ac : B.toPlaneTri.adj a c) (bc : B.toPlaneTri.adj b c)
    (ad : B.toPlaneTri.adj a d) (bd : B.toPlaneTri.adj b d)
    (le : W a + W b ≤ 6 + W c + W d) : Backed B W a b := by
  intro l r h
  have := h _ ac bc; have := h _ ad bd; grind only

namespace RegularEdge

def profile (i j : Fin 7) : ℤ :=
  if j = 0 then 6 else if j = 1 ∨ j = 6 then 4 else
  if i = 2 then (if j = 5 then 4 else if j = 4 then 2 else 0)
  else if i = 3 then (if j = 2 ∨ j = 5 then 2 else 0)
  else if j = 2 then 4 else if j = 3 then 2 else 0

def Valid (w : Fin 7 → ℤ) : Prop :=
  P3StarValid 8 w ∧ w 0 = 6 ∧ w 1 = 4 ∧ w 6 = 4 ∧
  (∀ i, 0 ≤ w i ∧ w i ≤ 6 ∧ (i ≠ 0 → w i ≤ 4) ∧ (2 < w i → i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 5 ∨ i = 6))

lemma valid : ∀ i, Valid (profile i) := by unfold Valid P3StarValid; decide +kernel

set_option maxHeartbeats 1000000 in
lemma choose (F : Ring7 B x f) (f0 : f 0 = y)
    (f1 : f 1 = u) (f6 : f 6 = v) (P : V → Prop)
    (hy : ¬ P y) (hu : ¬ P u) (hv : ¬ P v)
    (one : ∀ a b, B.toPlaneTri.adj x a → B.toPlaneTri.adj x b → P a → P b →
      a = b ∨ B.toPlaneTri.adj a b) :
    ∃ w, Valid w ∧ ∀ i, P (f i) → w i = 0 := by
  let Q : Fin 7 → Prop := fun i => P (f i)
  have off : ¬ Q 0 ∧ ¬ Q 1 ∧ ¬ Q 6 := by simp only [Q,f0,f1,f6]; exact ⟨hy,hu,hv⟩
  have link : ∀ i j, Q i → Q j → i = j ∨ j = i+1 ∨ j = i+6 := by
    intro i j hi hj
    exact (one _ _ (F.adj i) (F.adj j) hi hj).imp (fun e => F.inj e) (F.link _ _).mp
  have test : ∀ s : Finset (Fin 7), 0 ∉ s → 1 ∉ s → 6 ∉ s →
      (∀ i j : Fin 7, i ∈ s → j ∈ s → i = j ∨ j = i+1 ∨ j = i+6) →
      ∃ r, ∀ i ∈ s, profile r i = 0 := by
    intro s
    have : ∀ q : Fin 7 → Bool, q 0 = false → q 1 = false → q 6 = false →
        (∀ i j : Fin 7, q i = true → q j = true → i = j ∨ j = i+1 ∨ j = i+6) →
        ∃ r, ∀ i, q i = true → profile r i = 0 := by
      intro q
      have small : ∀ a b c d : Bool,
          let g := fun i : Fin 7 => if i = 2 then a else if i = 3 then b else if i = 4 then c
            else if i = 5 then d else false
          (∀ i j : Fin 7, g i = true → g j = true → i = j ∨ j = i+1 ∨ j = i+6) →
          ∃ r, ∀ i, g i = true → profile r i = 0 := by decide +kernel
      intro h0 h1 h6
      have eq : q = fun i => if i = 2 then q 2 else if i = 3 then q 3 else if i = 4 then q 4
          else if i = 5 then q 5 else false := by
        funext i; fin_cases i <;> first | rfl | exact h0 | exact h1 | exact h6
      rw [eq]; exact small _ _ _ _
    simpa using this (fun i => decide (i ∈ s))
  let s := Finset.univ.filter Q
  obtain ⟨r,hr⟩ := test s (by simp [s,off.1]) (by simp [s,off.2.1]) (by simp [s,off.2.2])
    (by simpa [s] using link)
  exact ⟨_,valid r,fun i h => hr _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)⟩

end RegularEdge

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeAttack -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

namespace RegularEdge
variable {B : PhysPlane D V} {x y z u v : V} {f : Fin 7 → V}

set_option maxHeartbeats 1800000 in
lemma attack (R : RegularEdge B x y z u v) (F : Ring7 B x f)
    (f0 : f 0 = y) (f1 : f 1 = u) (f6 : f 6 = v)
    (w : Fin 7 → ℤ) (validW : Valid w)
    (nr : ∀ i, B.deg (f i) < 6 → w i = 0)
    (r : V) (t : ℤ) (ht : 0 ≤ t ∧ t ≤ 4)
    (extra : 0 < t → r ≠ x ∧ r ≠ z ∧ ¬ B.toPlaneTri.adj x r ∧
      B.toPlaneTri.adj z r ∧ B.toPlaneTri.adj u r ∧ ¬ B.toPlaneTri.adj v r ∧
      6 ≤ B.deg r ∧ B.toPlaneTri.adj z u)
    (spokes : ∀ i, B.toPlaneTri.adj z (f i) → 0 < w i →
      B.toPlaneTri.adj z u ∧ (i = 1 ∨ i = 2))
    (balance : B.toPlaneTri.adj z u → t = 4 ∨
      (B.toPlaneTri.adj z (f 2) ∧ t + w 2 = 4)) : False := by
  obtain ⟨star,w0,w1,w6,bds⟩ := validW
  have nd := R.nd; simp at nd
  let W : V → ℤ := fun a => if a = x then 8 else if a = z then 6 else
    if h : ∃ i, f i = a then w h.choose else if a = r then t else 0
  have wx : W x = 8 := by simp [W]
  have wz : W z = 6 := by simp [W,Ne.symm nd.1.2]
  have wi : ∀ i, W (f i) = w i := by
    intro i
    have n : f i ≠ z := fun e => R.xz (e ▸ F.adj i)
    have h : ∃ j, f j = f i := ⟨i,rfl⟩
    unfold W
    rw [ite_eq_right (p3_ne (G := B) (F.adj i)).symm,ite_eq_right n,dite_eq_left h,
      F.inj h.choose_spec]
  have wy : W y = 6 := by rw [← f0,wi,w0]
  have wu : W u = 4 := by rw [← f1,wi,w1]
  have wr : 0 < t → W r = t := by
    intro h
    obtain ⟨n,m,q,_⟩ := extra h
    have ne : ¬ ∃ i, f i = r := fun ⟨i,e⟩ => q (e ▸ F.adj i)
    simp [W,n,m,ne]
  have lo : ∀ a, 0 ≤ W a := by
    intro a; unfold W; split_ifs <;> first | omega | exact (bds _).1
  have up : ∀ a, a ≠ x → W a ≤ 6 := by
    intro a h; unfold W; rw [ite_eq_right h]; split_ifs <;> first | omega | exact (bds _).2.1
  have active : ∀ a, a ≠ x → a ≠ z → 0 < W a → (∃ i, f i = a) ∨ (a = r ∧ 0 < t) := by
    intro a n m h
    unfold W at h; rw [ite_eq_right n,ite_eq_right m] at h; split_ifs at h <;> grind only
  have mid : ∀ i, B.toPlaneTri.adj z (f i) → 0 < w i → Backed B W z (f i) := by
    intro i e h
    obtain ⟨zu,rfl|rfl⟩ := spokes i e h
    · rw [f1]
      rcases balance zu with a|⟨b,c⟩
      · have g : 0 < t := by omega
        obtain ⟨_,_,_,zr,ur,_⟩ := extra g; have := wr g
        exact Backed.one lo zr ur (by omega)
      have u2 : B.toPlaneTri.adj u (f 2) := by rw [← f1,F.link]; decide
      have := wi 2
      by_cases g : 0 < t
      · obtain ⟨_,_,nx,zr,ur,_⟩ := extra g
        have ne : r ≠ f 2 := fun e => nx (e ▸ F.adj 2)
        have := wr g
        exact Backed.two ne zr ur b u2 (by omega)
      exact Backed.one lo b u2 (by omega)
    · have := (bds 2).2.2.1 (by decide); have := wi 2
      exact Backed.one lo zu (by rw [← f1,F.link]; decide) (by omega)
  have edgeZ : ∀ a, a ≠ x → B.toPlaneTri.adj z a → 0 < W a → Backed B W z a := by
    intro a n e h
    rcases active a n (p3_ne (G := B) e).symm h with ⟨i,rfl⟩|⟨rfl,g⟩
    · exact mid i e (by rwa [wi] at h)
    obtain ⟨_,_,_,_,ur,_,_,zu⟩ := extra g; have := wr g
    exact Backed.one lo zu (B.toPlaneTri.adj_symm ur) (by omega)
  have edgeR : ∀ i, 0 < t → B.toPlaneTri.adj r (f i) → 6 < W r + W (f i) →
      Backed B W r (f i) := by
    intro i g a big
    obtain ⟨rx,_,xr,zr,ur,vr,_,zu⟩ := extra g
    have := wr g; have := wi i; have := (bds i).2.1
    rcases (bds i).2.2.2 (by omega) with rfl|rfl|rfl|rfl|rfl
    · exact Backed.one lo (B.toPlaneTri.adj_symm ur) (by rw [f0]; exact R.yu) (by omega)
    · exact Backed.one lo (B.toPlaneTri.adj_symm zr) (by rw [f1]; exact B.toPlaneTri.adj_symm zu) (by omega)
    · exact Backed.one lo (B.toPlaneTri.adj_symm ur) (by rw [← f1,F.link]; decide) (by omega)
    · exact (F.long_gap 1 5 (by decide) rx xr (by rw [f1]; exact B.toPlaneTri.adj_symm ur) a).elim
    · rw [f6] at a; exact (vr (B.toPlaneTri.adj_symm a)).elim
  have large : ∀ a b, a ≠ x → b ≠ x → B.toPlaneTri.adj a b → 6 < W a + W b → Backed B W a b := by
    intro a b n m e big
    have := up a n; have := up b m
    by_cases az : a = z
    · subst a; exact edgeZ b m e (by omega)
    by_cases bz : b = z
    · subst b; exact (edgeZ a n (B.toPlaneTri.adj_symm e) (by omega)).symm
    rcases active a n az (by omega) with ⟨i,rfl⟩|⟨rfl,g⟩ <;>
      rcases active b m bz (by omega) with ⟨j,rfl⟩|⟨e',g'⟩
    · exact Backed.one lo (B.toPlaneTri.adj_symm (F.adj _)) (B.toPlaneTri.adj_symm (F.adj _)) (by omega)
    · subst b; exact (edgeR i g' (B.toPlaneTri.adj_symm e) (by omega)).symm
    · exact edgeR j g e big
    · exact (p3_ne (G := B) e e'.symm).elim
  have neg : ∀ a, B.deg a < 6 → W a = 0 := by
    intro a da
    have := R.dx; have := R.dz
    by_contra ne
    have := lo a
    rcases active a (by grind only) (by grind only) (by omega) with ⟨i,rfl⟩|⟨rfl,g⟩
    · exact ne ((wi i).trans (nr i da))
    · exact not_le.mpr da (extra g).2.2.2.2.2.2.1
  apply p3_star_contra B W (fun a => a = x)
  · rintro _ rfl; exact F.test W w wi (by rw [wx]; exact star)
  · intro d h k; have := up _ h; have := up _ k; have := lo (B.toPlaneTri.oppLeft d); omega
  · intro d h k
    have := lo (B.toPlaneTri.oppLeft d); have := lo (B.toPlaneTri.oppRight d)
    by_contra! bad
    have := large _ _ h k ⟨d,rfl,rfl⟩ (by omega) _ _
      (fun t => B.toSimplePlaneTri.common_nbr_of_adj_eq_opp (d := d) rfl rfl)
    omega
  · intro a _ h; have := up _ h; have := lo (B.wNext a); have := lo (B.wPrev a); omega
  · rw [R.toLone.toTriple7.sigma W neg,wx,wy,wz]; norm_num

end RegularEdge

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeFarClean -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

variable {B : PhysPlane D V} {x y z u v : V}

def Crowded (B : PhysPlane D V) (x : V) : Prop :=
  ∃ a b, a ≠ b ∧ B.toPlaneTri.adj x a ∧ B.toPlaneTri.adj x b ∧ B.deg a < 6 ∧ B.deg b < 6

lemma Triple7.sparse (T : Triple7 B x y z) (h : Crowded B y) :
    (∀ a, B.deg a = 4 → B.toPlaneTri.adj y a) ∧
    ∀ a b, B.deg a < 6 → B.deg b < 6 → ¬ B.toPlaneTri.adj y a →
      ¬ B.toPlaneTri.adj y b → a = b := by
  obtain ⟨c,d,cd,yc,yd,dc,dd⟩ := h
  have nc := B.mem_negVerts_iff.mpr dc
  have nd := B.mem_negVerts_iff.mpr dd
  rcases excess_three_neg B T.hp with ⟨r,s,_,dr,ds,ng⟩|⟨r,s,t,_,_,_,dr,ds,dt,ng⟩
  all_goals
    constructor
    · intro a da; have na := B.mem_negVerts_iff.mpr (show B.deg a < 6 by omega)
      simp only [ng,Finset.mem_insert,Finset.mem_singleton] at nc nd na
      grind only
    · intro a b da db ya yb
      have na := B.mem_negVerts_iff.mpr da; have nb := B.mem_negVerts_iff.mpr db
      simp only [ng,Finset.mem_insert,Finset.mem_singleton] at nc nd na nb
      grind only

namespace RegularEdge

def leanRing (k i : Fin 7) : ℤ :=
  if i = 0 then 6 else if i = 1 ∨ i = 6 then 3 else if i = k then 0 else 2

lemma lean_ok : ∀ k, P3StarValid 6 (leanRing k) := by unfold P3StarValid; decide +kernel

lemma far_clean (R : RegularEdge B x y z u v)
    (sep : ∀ a, B.toPlaneTri.adj y a → ¬ B.toPlaneTri.adj z a)
    (many : Crowded B y) (clean : ∀ a, B.toPlaneTri.adj z a → 6 ≤ B.deg a) : False := by
  have T := R.toLone.toTriple7
  have nd := T.nd; simp at nd
  have dx := R.dx; have dy := R.dy; have dz := R.dz
  have du := R.du; have dv := R.dv
  let W : V → ℤ := fun a => if a = z then 8 else if a = x ∨ a = y then 6 else
    if a = u ∨ a = v then 3 else if B.deg a < 6 ∨ B.toPlaneTri.adj y a then 0 else 2
  have wx : W x = 6 := by simp [W,nd]
  have wy : W y = 6 := by simp [W,nd]
  have wz : W z = 8 := by simp [W]
  have wu : W u = 3 := by unfold W; split_ifs <;> grind only
  have wv : W v = 3 := by unfold W; split_ifs <;> grind only
  have lo : ∀ a, 0 ≤ W a := by intro a; unfold W; split_ifs <;> omega
  have up : ∀ a, ¬(a = x ∨ a = z) → W a ≤ 6 ∧ (3 < W a → a = y) := by
    intro a n; unfold W; split_ifs <;> grind only
  have pos : ∀ a, ¬(a = x ∨ a = z) → B.toPlaneTri.adj y a → 0 < W a → B.toPlaneTri.adj x a := by
    intro a n ya ha
    have ne := p3_ne (G := B) ya
    have := R.xu; have := R.xv
    unfold W at ha; split_ifs at ha <;> grind only
  apply T.supported W (fun a => a = x ∨ a = z) _ lo (fun a h => (up a h).1) _ _ (by omega)
  · rintro a (ea|ea) <;> subst a
    · obtain ⟨f,F,f0,f1,f6⟩ := R.frame
      have cut : ∃ k, ∀ i, B.deg (f i) < 6 ↔ (k ≠ 0 ∧ i = k) := by
        by_cases someNeg : ∃ k, B.deg (f k) < 6
        · obtain ⟨k,dk⟩ := someNeg
          have off : ∀ i, B.deg (f i) < 6 → ¬ B.toPlaneTri.adj y (f i) :=
            fun i h e => by rw [R.safe (F.adj _) e] at h; omega
          refine ⟨k,fun i => ⟨fun di => ⟨?_,F.inj ((T.sparse many).2 _ _ di dk (off _ di) (off _ dk))⟩,?_⟩⟩
          · intro e; rw [e,f0,dy] at dk; omega
          · rintro ⟨_,rfl⟩; exact dk
        · exact ⟨0,fun i => by simp [show ¬ B.deg (f i) < 6 from fun h => someNeg ⟨_,h⟩]⟩
      obtain ⟨k,hk⟩ := cut
      refine F.test W (leanRing k) ?_ (by rw [wx]; exact lean_ok k)
      intro i
      have nx := (p3_ne (G := B) (F.adj i)).symm
      have nz : f i ≠ z := fun e => R.xz (e ▸ F.adj i)
      have ny : B.toPlaneTri.adj y (f i) ↔ i = 1 ∨ i = 6 := by rw [← f0]; exact F.link 0 i
      have ey : f i = y ↔ i = 0 := by rw [← f0,F.inj.eq_iff]
      have eu : f i = u ↔ i = 1 := by rw [← f1,F.inj.eq_iff]
      have ev : f i = v ↔ i = 6 := by rw [← f6,F.inj.eq_iff]
      simp only [W,nz,nx,ey,eu,ev,ny,hk,ite_false,false_or,leanRing]
      split_ifs <;> grind only
    · obtain ⟨p,hp⟩ := B.exists_dart z
      have hw : ∀ i, W (nbr7 B.T p i) = 2 := by
        intro i
        have hz := nbr7_adj_center' B.toSimplePlaneTri hp i
        have ne := p3_ne (G := B) hz
        have no : ¬ B.toPlaneTri.adj y (nbr7 B.T p i) := fun e => sep _ e hz
        have := clean _ hz; have := B.toPlaneTri.adj_symm hz
        have := R.xz; have := R.yz; have := R.yu; have := R.yv
        unfold W; split_ifs <;> grind only
      exact ⟨p,hp,dz,by rw [wz,funext hw]; unfold P3StarValid; decide⟩
  · intro a b na nb ab big
    obtain ⟨ua,ha⟩ := up a na
    obtain ⟨ub,hb⟩ := up b nb
    have alt : a = y ∨ b = y := by by_contra! h; have := mt ha h.1; have := mt hb h.2; omega
    rcases alt with rfl|rfl
    · exact ⟨x,R.xy,pos _ nb ab (by omega),by omega⟩
    · exact ⟨x,pos _ na (B.toPlaneTri.adj_symm ab) (by omega),R.xy,by omega⟩
  · intro a da; unfold W; split_ifs <;> grind only

end RegularEdge

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeRegFar -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

namespace RegularEdge
variable {B : PhysPlane D V} {x y z u v : V}

lemma far_profile (R : RegularEdge B x y z u v)
    (zu : ¬ B.toPlaneTri.adj z u) (zv : ¬ B.toPlaneTri.adj z v)
    (cover : ∀ a b, B.toPlaneTri.adj x a → B.toPlaneTri.adj x b →
      (B.deg a < 6 ∨ B.toPlaneTri.adj z a) → (B.deg b < 6 ∨ B.toPlaneTri.adj z b) →
      a = b ∨ B.toPlaneTri.adj a b) : False := by
  obtain ⟨f,F,f0,f1,f6⟩ := R.frame
  obtain ⟨w,hw,zero⟩ := choose F f0 f1 f6 (fun a => B.deg a < 6 ∨ B.toPlaneTri.adj z a)
    (not_or.mpr ⟨by rw [R.dy]; decide,fun e => R.yz (B.toPlaneTri.adj_symm e)⟩)
    (not_or.mpr ⟨by rw [R.du]; decide,zu⟩) (not_or.mpr ⟨by rw [R.dv]; decide,zv⟩) cover
  exact R.attack F f0 f1 f6 w hw (fun i h => zero i (.inl h)) z 0 (by decide)
    (fun h => (lt_irrefl _ h).elim)
    (fun i a g => (lt_irrefl _ ((zero i (.inr a)) ▸ g)).elim) (fun e => (zu e).elim)

lemma far_side (R : RegularEdge B x y z u v)
    (zu : ¬ B.toPlaneTri.adj z u) (zv : ¬ B.toPlaneTri.adj z v)
    (sep : ∀ a, B.toPlaneTri.adj y a → ¬ B.toPlaneTri.adj z a) : False := by
  by_cases many : Crowded B y
  · by_cases clean : ∀ a, B.toPlaneTri.adj z a → 6 ≤ B.deg a
    · exact R.far_clean sep many clean
    push Not at clean
    obtain ⟨m,zm,dm⟩ := clean
    obtain ⟨four,one⟩ := R.toLone.toTriple7.sparse many
    have share : ∀ a, B.toPlaneTri.adj x a → (B.deg a < 6 ∨ B.toPlaneTri.adj z a) →
        B.toPlaneTri.adj z a := by
      rintro a xa (da|za)
      · have ya : ¬ B.toPlaneTri.adj y a := fun e => by rw [R.safe xa e] at da; omega
        rw [one a m da dm ya (fun e => sep m e zm)]; exact zm
      · exact za
    apply R.far_profile zu zv
    intro a b xa xb da db
    by_cases e : a = b
    · exact .inl e
    have nd := R.nd; simp at nd
    exact .inr (p3_common_link (G := B) nd.1.2 R.xz xa (share _ xa da) xb (share _ xb db) e
      (fun w dw h => sep w (four w dw) h.2))
  apply R.rev.far_profile zu zv
  intro a b ya yb da db
  exact .inl (by
    by_contra e
    exact many ⟨a,b,e,ya,yb,da.resolve_right (sep _ ya),db.resolve_right (sep _ yb)⟩)

lemma far (R : RegularEdge B x y z u v) (zu : ¬ B.toPlaneTri.adj z u)
    (zv : ¬ B.toPlaneTri.adj z v) : False := by
  rcases R.separated zu zv with h|h
  · exact R.rev.far_side zu zv h
  · exact R.far_side zu zv h

end RegularEdge

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeBridge -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

variable {B : PhysPlane D V} {x y z u v a b q : V}

lemma common_edge (uv : u ≠ v) (nov : ¬ B.toPlaneTri.adj u v)
    (xy : B.toPlaneTri.adj x y) (dx : 5 ≤ B.deg x) (dy : 5 ≤ B.deg y)
    (xu : B.toPlaneTri.adj x u) (xv : B.toPlaneTri.adj x v)
    (yu : B.toPlaneTri.adj y u) (yv : B.toPlaneTri.adj y v)
    (bv : B.toPlaneTri.adj b v) (bu : B.toPlaneTri.adj b u) : b = x ∨ b = y := by
  by_contra! ne
  obtain ⟨N,hN⟩ := exists_nbr_finset' B u
  let S := N.filter (B.toPlaneTri.adj v)
  have hs : ∀ w, w ∈ S ↔ B.toPlaneTri.adj u w ∧ B.toPlaneTri.adj v w :=
    fun w => by simp [S,hN]
  have hx := (hs x).mpr ⟨B.toPlaneTri.adj_symm xu,B.toPlaneTri.adj_symm xv⟩
  have hy := (hs y).mpr ⟨B.toPlaneTri.adj_symm yu,B.toPlaneTri.adj_symm yv⟩
  have hb := (hs b).mpr ⟨B.toPlaneTri.adj_symm bu,B.toPlaneTri.adj_symm bv⟩
  have sub : ({b,x,y} : Finset V) ⊆ S := by
    intro w hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl|rfl <;> assumption
  have cn := B.lemma_common_neighbors uv nov S hs
  have card := Finset.card_le_card sub
  have nxy := p3_ne (G := B) xy
  rw [show ({b,x,y} : Finset V).card = 3 by simp [ne,nxy]] at card
  obtain ⟨l,c,r,e,_,_,_,dc,_,_,n⟩ := cn.2.2 (le_antisymm cn.1 card)
  simp only [e,Finset.mem_insert,Finset.mem_singleton] at hx hy
  have := dx; have := dy; have := xy; have := B.toPlaneTri.adj_symm xy
  grind only


structure Bridge (B : PhysPlane D V) (x y z u v a q : V) : Prop extends RegularEdge B x y z u v where
  zu : B.toPlaneTri.adj z u
  za : B.toPlaneTri.adj z a
  zq : B.toPlaneTri.adj z q
  ua : B.toPlaneTri.adj u a
  uq : B.toPlaneTri.adj u q
  ya : B.toPlaneTri.adj y a
  xa : ¬ B.toPlaneTri.adj x a
  xq : ¬ B.toPlaneTri.adj x q
  yq : ¬ B.toPlaneTri.adj y q
  aq : a ≠ q
  unique : ∀ r, B.toPlaneTri.adj x r → B.toPlaneTri.adj z r → r = u

namespace RegularEdge
open Six

lemma bridge (R : RegularEdge B x y z u v) (zu : B.toPlaneTri.adj z u) :
    ∃ a q, Bridge B x y z u v a q ∨ Bridge B y x z u v a q := by
  obtain ⟨p,hp,ep⟩ := B.toPlaneTri.adj_symm zu
  let g := at6 B p
  have e0 : g 0 = z := ep
  have link : ∀ i j, B.toPlaneTri.adj (g i) (g j) ↔ j = i-1 ∨ j = i+1 := consecutive hp R.du
  have near : ∀ i, B.toPlaneTri.adj u (g i) := adj hp
  have inj : Function.Injective g := Six.inj hp R.du
  have sym : ∀ {r t}, B.toPlaneTri.adj r t → B.toPlaneTri.adj t r := fun h => B.toPlaneTri.adj_symm h
  have gap : ∀ r, B.toPlaneTri.adj (g 3) r → B.toPlaneTri.adj z r → r = u := by
    intro r xr zr
    by_contra ne
    have xn : g 3 ≠ z := fun e => absurd (inj (e.trans e0.symm)) (by decide)
    have xz : ¬ B.toPlaneTri.adj (g 3) z := by rw [← e0,link]; decide
    have off : ¬ B.toPlaneTri.adj u r := by
      rintro ⟨d,hd,ed⟩
      obtain ⟨i,hi,ei⟩ := rotVInv_trans B.toPlaneTri p d (hp.trans hd.symm)
      rw [hp,R.du] at hi
      have ri : g ⟨i,hi⟩ = r := by unfold g at6; rw [ei]; exact ed
      rw [← ri,link] at xr
      rw [← ri,← e0,link] at zr
      exact (by decide : ∀ i : Fin 6, (i = 3-1 ∨ i = 3+1) → ¬ (i = 0-1 ∨ i = 0+1)) _ xr zr
    obtain ⟨w,_,wx,wu,wz,_⟩ := square_four (B := B) (sym (near 3)) (show B.toPlaneTri.adj u z from ⟨p,hp,ep⟩)
      zr (sym xr) xz off xn (Ne.symm ne)
    obtain ⟨d,hd,ed⟩ := sym wu
    obtain ⟨i,hi,ei⟩ := rotVInv_trans B.toPlaneTri p d (hp.trans hd.symm)
    rw [hp,R.du] at hi
    have wi : g ⟨i,hi⟩ = w := by unfold g at6; rw [ei]; exact ed
    rw [← wi,link] at wx; rw [← wi,← e0,link] at wz
    exact (by decide : ∀ i : Fin 6, (3 = i-1 ∨ 3 = i+1) → ¬ (0 = i-1 ∨ 0 = i+1)) _ wx wz
  have loc : ∀ t, B.toPlaneTri.adj t u → ¬ B.toPlaneTri.adj t z → t ≠ z →
      ∃ i : Fin 6, g i = t ∧ (i = 2 ∨ i = 3 ∨ i = 4) := by
    intro t tu tz ne
    obtain ⟨d,hd,ed⟩ := sym tu
    obtain ⟨i,hi,ei⟩ := rotVInv_trans B.toPlaneTri p d (hp.trans hd.symm)
    rw [hp,R.du] at hi
    have et : g ⟨i,hi⟩ = t := by unfold g at6; rw [ei]; exact ed
    rw [← et,← e0,link] at tz
    have ni : (⟨i,hi⟩ : Fin 6) ≠ 0 := fun e => ne (et.symm.trans (e ▸ e0))
    exact ⟨_,et,(by decide : ∀ j : Fin 6, j ≠ 0 → ¬ (0 = j-1 ∨ 0 = j+1) →
      j = 2 ∨ j = 3 ∨ j = 4) _ ni tz⟩
  have nd := R.nd; simp at nd
  obtain ⟨i,ei,hi⟩ := loc _ R.xu R.xz nd.1.2
  obtain ⟨j,ej,hj⟩ := loc _ R.yu R.yz nd.2
  have ij := R.xy; rw [← ei,← ej,link] at ij
  have test : ∀ i j : Fin 6, (i = 2 ∨ i = 3 ∨ i = 4) → (j = 2 ∨ j = 3 ∨ j = 4) →
      (j = i-1 ∨ j = i+1) →
      (i = 3 ∧ j = 2) ∨ (i = 3 ∧ j = 4) ∨ (i = 2 ∧ j = 3) ∨ (i = 4 ∧ j = 3) := by decide
  rcases test i j hi hj ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine ⟨g 1,g 5,.inl ⟨R,sym ⟨p,hp,ep⟩,?_,?_,near _,near _,?_,?_,?_,?_,?_,?_⟩⟩
    · rw [← e0,link]; decide
    · rw [← e0,link]; decide
    · rw [← ej,link]; decide
    · rw [← ei,link]; decide
    · rw [← ei,link]; decide
    · rw [← ej,link]; decide
    · exact fun e => absurd (inj e) (by decide)
    · rw [← ei]; exact gap
  · refine ⟨g 5,g 1,.inl ⟨R,sym ⟨p,hp,ep⟩,?_,?_,near _,near _,?_,?_,?_,?_,?_,?_⟩⟩
    · rw [← e0,link]; decide
    · rw [← e0,link]; decide
    · rw [← ej,link]; decide
    · rw [← ei,link]; decide
    · rw [← ei,link]; decide
    · rw [← ej,link]; decide
    · exact fun e => absurd (inj e) (by decide)
    · rw [← ei]; exact gap
  · refine ⟨g 1,g 5,.inr ⟨R.rev,sym ⟨p,hp,ep⟩,?_,?_,near _,near _,?_,?_,?_,?_,?_,?_⟩⟩
    · rw [← e0,link]; decide
    · rw [← e0,link]; decide
    · rw [← ei,link]; decide
    · rw [← ej,link]; decide
    · rw [← ej,link]; decide
    · rw [← ei,link]; decide
    · exact fun e => absurd (inj e) (by decide)
    · rw [← ej]; exact gap
  · refine ⟨g 5,g 1,.inr ⟨R.rev,sym ⟨p,hp,ep⟩,?_,?_,near _,near _,?_,?_,?_,?_,?_,?_⟩⟩
    · rw [← e0,link]; decide
    · rw [← e0,link]; decide
    · rw [← ei,link]; decide
    · rw [← ej,link]; decide
    · rw [← ej,link]; decide
    · rw [← ei,link]; decide
    · exact fun e => absurd (inj e) (by decide)
    · rw [← ej]; exact gap

end RegularEdge

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeBridgeFlip -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

namespace Bridge
variable {B : PhysPlane D V} {x y z u v a q : V}

lemma noV (R : Bridge B x y z u v a q) {b : V} (bu : B.toPlaneTri.adj b u)
    (zb : B.toPlaneTri.adj z b) : ¬ B.toPlaneTri.adj v b := by
  intro vb
  rcases common_edge (B := B) R.uv R.toRegularEdge.toLone.nov R.xy (by rw [R.dx]; decide)
    (by rw [R.dy]; decide) R.xu R.xv R.yu R.yv (B.toPlaneTri.adj_symm vb) bu with rfl|rfl
  · exact R.xz (B.toPlaneTri.adj_symm zb)
  · exact R.yz (B.toPlaneTri.adj_symm zb)

lemma regular (R : Bridge B x y z u v a q) (G : HomotopyDiskPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) : 6 ≤ B.deg a ∨ 6 ≤ B.deg q := by
  by_contra! bad
  obtain ⟨da,dq⟩ := bad
  have nd := R.nd; simp at nd
  have dx := R.dx; have dy := R.dy; have dz := R.dz; have du := R.du
  obtain ⟨d,hp,ep⟩ := R.zu
  have opp : (B.toPlaneTri.oppLeft d = a ∧ B.toPlaneTri.oppRight d = q) ∨
      (B.toPlaneTri.oppLeft d = q ∧ B.toPlaneTri.oppRight d = a) := by
    have := B.toSimplePlaneTri.common_nbr_of_adj_eq_opp hp ep R.za R.ua
    have := B.toSimplePlaneTri.common_nbr_of_adj_eq_opp hp ep R.zq R.uq
    have := R.aq; grind only
  obtain ⟨H,h4,deg,_,keep,_⟩ := flip_ge_five G B hG (d := d)
    ⟨by rw [hp,dz]; decide,by rw [ep,du]; decide⟩
  have e := flip_excess B H.toPlaneTri (d := d) deg
  rw [hp,ep,dz,du,R.hp] at e
  have two : H.toPlaneTri.totalP = 2 := by
    rcases opp with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r] at e <;> split_ifs at e <;> omega
  have deg' : ∀ w, (H.deg w : ℤ) = (B.deg w : ℤ) -
      (if w = z ∨ w = u then 1 else 0) + (if w = a ∨ w = q then 1 else 0) := by
    intro w; rw [deg,hp,ep]
    rcases opp with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r]
    split_ifs <;> grind only
  have hx : H.deg x = 7 := by have h := deg' x; split_ifs at h <;> grind only
  have hy : H.deg y = 7 := by have h := deg' y; split_ifs at h <;> grind only
  have hu : H.deg u = 5 := by have h := deg' u; split_ifs at h <;> grind only
  have h5 := no_deg4_after_flip H two h4 nd.1.1 hx hy
  obtain ⟨b,bx,by',bu,hb,all⟩ := second_deg5_of_flip H two h5 nd.1.1 hx hy hu
  rw [hp,ep] at keep
  have xu := p3_ne (G := B) R.xu
  have yu := p3_ne (G := B) R.yu
  have xu' := keep x u (.inl nd.1.2) (.inl xu) R.xu
  have yu' := keep y u (.inl nd.2) (.inl yu) R.yu
  have yb := lemma_pairs H x y u b nd.1.1 xu bx.symm yu by'.symm bu.symm hx hy hu hb all xu'
  exact no_homotopy_7755_star_7_55_7 H yu by'.symm (Ne.symm nd.1.1) bu.symm xu.symm bx
    hy hu hb hx (fun w hw => by have := all w hw; grind only) yu' yb

end Bridge

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeLoneEnd -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

variable {B : PhysPlane D V} {x y z u v a q : V}

namespace Bridge

lemma light (R : Bridge B x y z u v a q) (G : HomotopyDiskPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) (few : ¬ Crowded B x) : False := by
  obtain ⟨f,F,f0,f1,f6⟩ := R.toRegularEdge.frame
  obtain ⟨w,hw,zero⟩ := RegularEdge.choose F f0 f1 f6 (fun t => B.deg t < 6)
    (by rw [R.dy]; decide) (by rw [R.du]; decide) (by rw [R.dv]; decide)
    (fun s t xs xt ds dt => .inl (by by_contra e; exact few ⟨s,t,e,xs,xt,ds,dt⟩))
  have existsR : ∃ b, B.toPlaneTri.adj z b ∧ B.toPlaneTri.adj u b ∧
      ¬ B.toPlaneTri.adj x b ∧ 6 ≤ B.deg b := by
    rcases R.regular G hG with da|dq
    · exact ⟨a,R.za,R.ua,R.xa,da⟩
    · exact ⟨q,R.zq,R.uq,R.xq,dq⟩
  obtain ⟨b,zb,ub,xb,db⟩ := existsR
  have bx : b ≠ x := fun e => R.xz (B.toPlaneTri.adj_symm (e ▸ zb))
  apply R.toRegularEdge.attack F f0 f1 f6 w hw zero b 4 (by decide)
  · exact fun _ => ⟨bx,(p3_ne (G := B) zb).symm,xb,zb,ub,
      R.noV (B.toPlaneTri.adj_symm ub) zb,db,R.zu⟩
  · exact fun i zi _ => ⟨R.zu,.inl (F.inj ((R.unique _ (F.adj _) zi).trans f1.symm))⟩
  · exact fun _ => .inl rfl

lemma heavy (R : Bridge B x y z u v a q) (many : Crowded B x) : False := by
  have L := R.toRegularEdge.rev
  obtain ⟨four,sparse⟩ := L.toLone.toTriple7.sparse many
  have da : 5 ≤ B.deg a := by
    have := B.deg_ge_four a
    by_contra! bad; exact R.xa (four a (by omega))
  have nd := R.nd; simp at nd
  have ax : a ≠ x := fun e => R.xz (B.toPlaneTri.adj_symm (e ▸ R.za))
  obtain ⟨f,F,f0,f1,f6⟩ := L.frame
  have f2 := F.second f0 f1 R.ya R.ua ax
  have off : ∀ b, B.toPlaneTri.adj y b → B.deg b < 6 → ¬ B.toPlaneTri.adj x b := by
    intro b yb db xb; rw [L.safe yb xb] at db; omega
  have ex : ∃ w, RegularEdge.Valid w ∧ (∀ i, B.deg (f i) < 6 → w i = 0) ∧
      (B.deg q < 6 → w 2 = 4) := by
    by_cases dq : B.deg q < 6
    · refine ⟨_,RegularEdge.valid 4,?_,fun _ => rfl⟩
      intro i di
      have e := sparse _ _ di dq (off _ (F.adj i) di) R.xq
      exact (R.yq (e ▸ F.adj i)).elim
    obtain ⟨w,hw,zero⟩ := RegularEdge.choose F f0 f1 f6 (fun t => B.deg t < 6)
      (by rw [R.dx]; decide) (by rw [R.du]; decide) (by rw [R.dv]; decide)
      (fun s t ys yt ds dt => .inl (sparse _ _ ds dt (off _ ys ds) (off _ yt dt)))
    exact ⟨w,hw,zero,fun h => (dq h).elim⟩
  obtain ⟨w,hw,zero,full⟩ := ex
  have wt := (hw.2.2.2.2 2).2.2.1 (by decide)
  have lo := (hw.2.2.2.2 2).1
  apply L.attack F f0 f1 f6 w hw zero q (4-w 2) (by omega)
  · intro g
    exact ⟨fun e => R.yz (B.toPlaneTri.adj_symm (e ▸ R.zq)),(p3_ne (G := B) R.zq).symm,
      R.yq,R.zq,R.uq,R.noV (B.toPlaneTri.adj_symm R.uq) R.zq,by omega,R.zu⟩
  · intro i zi _
    have sym : ∀ {s t}, B.toPlaneTri.adj s t → B.toPlaneTri.adj t s :=
      fun h => B.toPlaneTri.adj_symm h
    have h := common_edge (B := B) nd.2 R.yz R.ua (by rw [R.du]; decide) da (sym R.yu)
      (sym R.zu) (sym R.ya) (sym R.za) (sym zi) (sym (F.adj i))
    exact ⟨R.zu,h.imp (fun e => F.inj (e.trans f1.symm)) (fun e => F.inj (e.trans f2.symm))⟩
  · exact fun _ => .inr ⟨by rw [f2]; exact R.za,by omega⟩

lemma impossible (R : Bridge B x y z u v a q) (G : HomotopyDiskPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) : False := by
  by_cases h : Crowded B x
  · exact R.heavy h
  · exact R.light G hG h

end Bridge

lemma RegularEdge.impossible (R : RegularEdge B x y z u v) (G : HomotopyDiskPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) : False := by
  by_cases zu : B.toPlaneTri.adj z u
  · obtain ⟨a,q,h|h⟩ := R.bridge zu <;> exact h.impossible G hG
  by_cases zv : B.toPlaneTri.adj z v
  · obtain ⟨a,q,h|h⟩ := R.swap.bridge zv <;> exact h.impossible G hG
  exact R.far zu zv

lemma Triple7.no_lone (T : Triple7 B x y z) (G : HomotopyDiskPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri)
    (xy : B.toPlaneTri.adj x y) (xz : ¬ B.toPlaneTri.adj x z) (yz : ¬ B.toPlaneTri.adj y z) :
    False := by
  obtain ⟨p,hp,ep⟩ := xy
  let l := B.toPlaneTri.oppLeft p
  let r := B.toPlaneTri.oppRight p
  have L : Lone B x y z l r :=
    ⟨T,⟨p,hp,ep⟩,xz,yz,hp ▸ B.toPlaneTri.adj_vert_oppLeft p,
      ep ▸ B.toPlaneTri.adj_head_oppLeft p,hp ▸ B.toPlaneTri.adj_vert_oppRight p,
      ep ▸ B.toPlaneTri.adj_head_oppRight p,B.toSimplePlaneTri.oppLeft_ne_oppRight B.deg_ge_four p⟩
  rcases L.upper.eq_or_lt with hl|hl
  · rcases L.switch.upper.eq_or_lt with hr|hr
    · exact RegularEdge.impossible (x := x) (y := y) (z := z) (u := l) (v := r) ⟨L,hl,hr⟩ G hG
    · exact L.switch.negative G hG hr
  · exact L.negative G hG hl


end Conjectures.ArxivProblems.TriangularMinusOneAux
