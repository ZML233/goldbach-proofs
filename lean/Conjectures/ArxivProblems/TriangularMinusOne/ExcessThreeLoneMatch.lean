import Conjectures.ArxivProblems.TriangularMinusOne.ExcessThreePathEnd

/-! ### ExcessThreePassive -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

namespace Triple7

variable {B : PhysPlane D V} {x y z : V}

lemma offset_score (T : Triple7 B x y z) (W : V → ℤ) (t : ℤ)
    (hp : 20 + 2*t ≤ W x + (W y + W z)) (ht : 0 ≤ t)
    (neg : ∀ a, B.deg a < 6 → W a ≤ t)
    (save : t = 0 ∨ ∃ a, B.deg a < 6 ∧ W a ≤ 0) :
    20 ≤ B.toPlaneTri.sigma (fun a => (W a : ℝ)) := by
  have one : ∃ a, B.deg a < 6 ∧ W a ≤ 0 := by
    rcases save with rfl|h
    · rcases excess_three_neg B T.hp with ⟨a,b,_,da,_⟩|⟨a,b,c,_,_,_,da,_⟩ <;>
        exact ⟨a,by omega,neg a (by omega)⟩
    exact h
  obtain ⟨a,da,wa⟩ := one
  have ha := B.mem_negVerts_iff.mpr da
  have total : ∑ v ∈ B.negVerts, B.toPlaneTri.negExc v = 3 := by
    rw [← T.hp,B.toPlaneTri.totalP_eq_totalN]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro v _ hn
    have : ¬ B.deg v < 6 := fun h => hn (B.mem_negVerts_iff.mpr h)
    unfold PlaneTri.negExc; omega
  rw [← Finset.add_sum_erase _ _ ha] at total
  have two : ∑ v ∈ B.negVerts.erase a, B.toPlaneTri.negExc v ≤ 2 := by
    have : 1 ≤ B.toPlaneTri.negExc a := by unfold PlaneTri.negExc; omega
    omega
  have cost : -(2 * (t : ℝ)) ≤ ∑ v ∈ B.negVerts.erase a, (W v : ℝ) * B.toPlaneTri.defc v := by
    calc
      _ ≤ -(t : ℝ) * ↑(∑ v ∈ B.negVerts.erase a, B.toPlaneTri.negExc v) := by
        have hh : (↑(∑ v ∈ B.negVerts.erase a, B.toPlaneTri.negExc v) : ℝ) ≤ 2 := by exact_mod_cast two
        nlinarith [show (0:ℝ) ≤ ↑t by exact_mod_cast ht]
      _ ≤ _ := by
        rw [Nat.cast_sum,Finset.mul_sum]
        refine Finset.sum_le_sum fun v hv => ?_
        have dv := B.mem_negVerts_iff.mp (Finset.mem_of_mem_erase hv)
        have ed : (B.toPlaneTri.defc v : ℝ) = -(B.toPlaneTri.negExc v : ℝ) := by
          unfold PlaneTri.defc PlaneTri.negExc
          push_cast [Nat.cast_sub (by omega : B.deg v ≤ 6)]; ring
        rw [ed,neg_mul,mul_neg,neg_le_neg_iff]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast neg v dv) (by positivity)
  have ha0 : 0 ≤ (W a : ℝ) * B.toPlaneTri.defc a := by
    apply mul_nonneg_of_nonpos_of_nonpos (by exact_mod_cast wa)
    exact_mod_cast (show B.toPlaneTri.defc a ≤ 0 by unfold PlaneTri.defc; omega)
  have h : 20 + 2*(t : ℝ) ≤ (W x : ℝ) + (W y + (W z : ℝ)) := by exact_mod_cast hp
  rw [T.score,← Finset.add_sum_erase _ _ ha]
  linarith

end Triple7

structure Passive (B : PhysPlane D V) (x y z : V) (S : V → Prop) : Prop where
  xmem : S x
  ymem : S y
  outside : ¬ S z
  far : ∀ u, S u → ¬ B.toPlaneTri.adj u z
  high : ∀ u, S u → 6 ≤ B.deg u
  support : ∀ u v, S u → S v → B.toPlaneTri.adj u v →
    ∃ w, S w ∧ B.toPlaneTri.adj u w ∧ B.toPlaneTri.adj v w

namespace Passive

variable {B : PhysPlane D V} {x y z : V} {S : V → Prop}

set_option maxHeartbeats 1000000 in
lemma test (P : Passive B x y z S) (T : Triple7 B x y z) (W : V → ℤ) (t : ℤ)
    (ht : 0 ≤ t ∧ t ≤ 4) (high : ∀ u, S u → W u = 6 + t)
    (near : ∀ u v, S u → B.toPlaneTri.adj u v → ¬ S v → W v = t)
    (lo : ∀ v, 0 ≤ W v) (up : ∀ v, ¬ S v → v ≠ z → W v ≤ 4)
    (star : ∃ p, B.T.vert p = z ∧ P3StarValid (W z) (fun i => W (nbr7 B.T p i)))
    (big : ∀ e, ¬ S (B.T.vert e) → B.T.vert e ≠ z → ¬ S (B.T.head e) → B.T.head e ≠ z →
      6 < W (B.T.vert e) + W (B.T.head e) →
      2 ≤ W (B.toPlaneTri.oppLeft e) + W (B.toPlaneTri.oppRight e))
    (sc : 20 ≤ B.toPlaneTri.sigma (fun a => (W a : ℝ))) : False := by
  have lower : ∀ u v, S u → B.toPlaneTri.adj u v → t ≤ W v := by
    intro u v h a
    by_cases k : S v
    · rw [high v k]; omega
    · exact (near u v h a k).ge
  have upper : ∀ u, u ≠ z → W u ≤ 6 + t := by
    intro u n; by_cases h : S u
    · exact (high u h).le
    · have := up u h n; omega
  apply p3_star_contra B W (fun v => v = z) _ _ _ _ sc
  · rintro v rfl
    obtain ⟨p,hp,h⟩ := star
    exact ⟨p,hp,T.dz,h⟩
  · intro d h k
    have := upper _ h; have := upper _ k
    by_cases a : S (B.T.vert d)
    · have := lower _ _ a (B.toPlaneTri.adj_vert_oppLeft d); omega
    by_cases b : S (B.T.head d)
    · have := lower _ _ b (B.toPlaneTri.adj_head_oppLeft d); omega
    have := up _ a h; have := up _ b k; have := lo (B.toPlaneTri.oppLeft d); omega
  · intro d h k
    have e : B.toPlaneTri.adj (B.T.vert d) (B.T.head d) := ⟨d,rfl,rfl⟩
    by_cases a : S (B.T.vert d)
    · have := lower _ _ a (B.toPlaneTri.adj_vert_oppLeft d)
      have := lower _ _ a (B.toPlaneTri.adj_vert_oppRight d)
      rw [high _ a]
      by_cases b : S (B.T.head d)
      · rw [high _ b]
        obtain ⟨w,hw,l,r⟩ := P.support _ _ a b e
        have val := high _ hw
        rcases B.toSimplePlaneTri.common_nbr_of_adj_eq_opp (d := d) rfl rfl l r with f|f <;>
          rw [f] at val <;> omega
      rw [near _ _ a e b]; omega
    by_cases b : S (B.T.head d)
    · have := lower _ _ b (B.toPlaneTri.adj_head_oppLeft d)
      have := lower _ _ b (B.toPlaneTri.adj_head_oppRight d)
      rw [high _ b,near _ _ b (B.toPlaneTri.adj_symm e) a]; omega
    have := up _ a h; have := up _ b k; have := big d a h b k
    have := lo (B.toPlaneTri.oppLeft d); have := lo (B.toPlaneTri.oppRight d); omega
  · intro u hu n
    by_cases a : S u
    · obtain ⟨e,he,hp,hq,_⟩ := B.wall_three_sectors u hu
      have := lower _ _ a (show B.toPlaneTri.adj u (B.wPrev u) from ⟨e,he,hp⟩)
      have := lower _ _ a (show B.toPlaneTri.adj u (B.wNext u) from
        ⟨B.T.rotV^[3] e, by change B.T.vert (B.T.rotV (B.T.rotV (B.T.rotV e))) = _
                            simp only [B.T.vert_rotV,he],hq⟩)
      rw [high u a]; omega
    have := up _ a n; have := lo (B.wNext u); have := lo (B.wPrev u); omega

end Passive

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreePassiveStar -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

namespace Passive
open Pair87

variable {B : PhysPlane D V} {x y z : V} {S : V → Prop}

set_option maxHeartbeats 1200000 in
lemma profile (P : Passive B x y z S) (T : Triple7 B x y z) {p : D} (hp : B.T.vert p = z)
    (w : Fin 7 → ℤ) (hw : Profile w) (t : ℤ) (ht : 0 ≤ t ∧ t ≤ 4)
    (matchR : ∀ i u, S u → B.toPlaneTri.adj u (nbr7 B.T p i) → w i = t)
    (cost : ∀ i, B.deg (nbr7 B.T p i) < 6 → w i ≤ t)
    (save : t = 0 ∨ ∃ i, B.deg (nbr7 B.T p i) < 6 ∧ w i = 0) : False := by
  let W : V → ℤ := fun v => if S v then 6 + t else if v = z then 8 else
    if h : ∃ i, nbr7 B.T p i = v then w h.choose else t
  have high : ∀ u, S u → W u = 6+t := by intro u h; simp [W,h]
  have hz : W z = 8 := by simp [W,P.outside]
  have lo : ∀ v, 0 ≤ W v := by
    intro v; unfold W; split_ifs <;> first | omega | exact (hw.2.1 _).1
  have near : ∀ u v, S u → B.toPlaneTri.adj u v → ¬ S v → W v = t := by
    intro u v hu a hv
    have n : v ≠ z := fun e => P.far u hu (e ▸ a)
    unfold W; rw [ite_eq_right hv,ite_eq_right n]
    split_ifs with h
    · exact matchR _ _ hu (by rw [h.choose_spec]; exact a)
    · rfl
  have ringW : ∀ i, W (nbr7 B.T p i) = w i := by
    intro i
    have ns : ¬ S (nbr7 B.T p i) := fun h =>
      P.far _ h (B.toPlaneTri.adj_symm (nbr7_adj_center' B.toSimplePlaneTri hp i))
    have ha : ∃ j, nbr7 B.T p j = nbr7 B.T p i := ⟨i,rfl⟩
    unfold W
    rw [ite_eq_right ns,ite_eq_right (nbr7_ne_center B.toSimplePlaneTri hp i),
      dite_eq_left ha,nbr7_inj B.toSimplePlaneTri T.dz hp ha.choose_spec]
  have up : ∀ v, ¬ S v → v ≠ z → W v ≤ 4 ∧ (t < W v → B.toPlaneTri.adj z v) := by
    intro v hv n
    unfold W; rw [ite_eq_right hv,ite_eq_right n]
    split_ifs with h
    · exact ⟨(hw.2.1 _).2,fun _ => (adj_center_iff_nbr7' B.toSimplePlaneTri T.dz hp v).mpr h⟩
    · exact ⟨ht.2,by omega⟩
  have low : ∀ v, W v < t → ∃ i, nbr7 B.T p i = v := by
    intro v hv; by_contra h
    unfold W at hv; rw [dite_eq_right h] at hv; split_ifs at hv <;> omega
  refine P.test T W t ht high near lo (fun v a b => (up v a b).1) ⟨p,hp,?_⟩ ?_ ?_
  · rw [hz,funext ringW]; exact hw.1
  · intro d h1 h2 h3 h4 h
    obtain ⟨hu,hu'⟩ := up _ h1 h2
    obtain ⟨hv,hv'⟩ := up _ h3 h4
    by_cases ht2 : t ≤ 2
    · exact rim_bound B W lo (z := z) (by omega) (hu' (by omega)) (hv' (by omega))
    by_contra! hlt
    have hL := lo (B.toPlaneTri.oppLeft d)
    have hR := lo (B.toPlaneTri.oppRight d)
    obtain ⟨i,hi⟩ := low (B.toPlaneTri.oppLeft d) (by omega)
    obtain ⟨j,hj⟩ := low (B.toPlaneTri.oppRight d) (by omega)
    rw [← hi,← hj,ringW,ringW] at hlt
    rcases hw.2.2 i j hlt with heq | hadj
    · exact B.toSimplePlaneTri.oppLeft_ne_oppRight B.deg_ge_four d (by rw [← hi,← hj,heq])
    · apply B.toSimplePlaneTri.not_adj_oppLeft_oppRight B.deg_ge_four d
      rw [← hi,← hj,nbr7_adj_iff B.toSimplePlaneTri T.dz hp]
      exact hadj
  · refine T.offset_score W t ?_ ht.1 ?_ ?_
    · rw [high x P.xmem,high y P.ymem,hz]; omega
    · intro a da
      have n : ¬ S a := fun h => (not_le.mpr da) (P.high a h)
      have ne : a ≠ z := fun e => by rw [e,T.dz] at da; omega
      unfold W; rw [ite_eq_right n,ite_eq_right ne]
      split_ifs with h
      · exact cost _ (by rw [h.choose_spec]; exact da)
      · exact le_rfl
    · rcases save with h|⟨i,di,wi⟩
      · exact Or.inl h
      · exact Or.inr ⟨_,di,(ringW i).trans wi |>.le⟩

lemma singleton (P : Passive B x y z S) (T : Triple7 B x y z) {p : D} (hp : B.T.vert p = z)
    (neg : B.deg (nbr7 B.T p 0) < 6)
    (only : ∀ i, B.deg (nbr7 B.T p i) < 6 → i = 0)
    (j : Fin 7) (shared : ∀ i u, S u → B.toPlaneTri.adj u (nbr7 B.T p i) → i = j) : False := by
  apply P.profile T hp prof7W profile_w (prof7W j) (profile_w.2.1 j)
  · intro i u h a; rw [shared i u h a]
  · intro i h; rw [only i h]; exact (profile_w.2.1 j).1
  · exact .inr ⟨0,neg,rfl⟩

lemma zeros (P : Passive B x y z S) (T : Triple7 B x y z) {p : D} (hp : B.T.vert p = z)
    (small : ∀ i, B.deg (nbr7 B.T p i) < 6 ∨ (∃ u, S u ∧ B.toPlaneTri.adj u (nbr7 B.T p i)) →
      i = 0 ∨ i = 1) : False := by
  apply P.profile T hp prof7W' profile_w' 0 (by decide) _ _ (.inl rfl)
  · intro i u h a; rcases small i (.inr ⟨u,h,a⟩) with rfl|rfl <;> rfl
  · intro i h; rcases small i (.inl h) with rfl|rfl <;> decide

end Passive

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeLone -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

variable {B : PhysPlane D V} {x y z u v : V}

structure Lone (B : PhysPlane D V) (x y z u v : V) : Prop extends Triple7 B x y z where
  xy : B.toPlaneTri.adj x y
  xz : ¬ B.toPlaneTri.adj x z
  yz : ¬ B.toPlaneTri.adj y z
  xu : B.toPlaneTri.adj x u
  yu : B.toPlaneTri.adj y u
  xv : B.toPlaneTri.adj x v
  yv : B.toPlaneTri.adj y v
  uv : u ≠ v

namespace Lone

lemma reverse (L : Lone B x y z u v) : Lone B y x z u v :=
  ⟨L.toTriple7.swap.rot,B.toPlaneTri.adj_symm L.xy,L.yz,L.xz,L.yu,L.xu,L.yv,L.xv,L.uv⟩

lemma switch (L : Lone B x y z u v) : Lone B x y z v u :=
  ⟨L.toTriple7,L.xy,L.xz,L.yz,L.xv,L.yv,L.xu,L.yu,L.uv.symm⟩

lemma upper (L : Lone B x y z u v) : B.deg u ≤ 6 := by
  by_contra! bad
  have := B.mem_posVerts_iff.mpr bad
  simp only [L.pos,Finset.mem_insert,Finset.mem_singleton] at this
  rcases this with rfl|rfl|rfl
  · exact p3_ne (G := B) L.xu rfl
  · exact p3_ne (G := B) L.yu rfl
  · exact L.xz L.xu

lemma opp (L : Lone B x y z u v) {p : D} (h : B.T.vert p = x) (k : B.T.head p = y) :
    (B.toPlaneTri.oppLeft p = u ∧ B.toPlaneTri.oppRight p = v) ∨
    (B.toPlaneTri.oppLeft p = v ∧ B.toPlaneTri.oppRight p = u) := by
  have a := B.toSimplePlaneTri.common_nbr_of_adj_eq_opp h k L.xu L.yu
  have b := B.toSimplePlaneTri.common_nbr_of_adj_eq_opp h k L.xv L.yv
  have := L.uv
  grind only

lemma nov (L : Lone B x y z u v) : ¬ B.toPlaneTri.adj u v := by
  obtain ⟨p,h,k⟩ := L.xy
  have n := B.toSimplePlaneTri.not_adj_oppLeft_oppRight B.deg_ge_four p
  rcases L.opp h k with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] at n
  · exact n
  · exact n ∘ B.toPlaneTri.adj_symm

lemma reg (L : Lone B x y z u v) (G : HomotopyDiskPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) (du : B.deg u < 6) : B.deg v = 6 := by
  refine le_antisymm L.switch.upper (le_of_not_gt ?_)
  intro dv
  obtain ⟨p,h,k⟩ := L.xy
  refine no_P3_critical G B hG L.hp (x := x) (y := y)
    ⟨p,h,k,by rw [L.dx]; decide,by rw [L.dy]; decide,?_⟩
  rcases L.opp h k with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> exact ⟨by omega,by omega⟩

lemma passive (L : Lone B x y z u v) (dv : B.deg v = 6) (vz : ¬ B.toPlaneTri.adj v z) :
    Passive B x y z (fun w => w = x ∨ w = y ∨ w = v) := by
  have dx := L.dx; have dy := L.dy; have dz := L.dz; have nd := L.nd; simp at nd
  refine ⟨.inl rfl,.inr (.inl rfl),?_,?_,?_,?_⟩
  · rintro (e|e|e) <;> grind only
  · rintro w (rfl|rfl|rfl)
    · exact L.xz
    · exact L.yz
    · exact vz
  · rintro w (rfl|rfl|rfl) <;> omega
  · rintro a b (rfl|rfl|rfl) (rfl|rfl|rfl) ab
    all_goals first
      | exact (p3_ne (G := B) ab rfl).elim
      | exact ⟨v,.inr (.inr rfl),L.xv,L.yv⟩
      | exact ⟨v,.inr (.inr rfl),L.yv,L.xv⟩
      | exact ⟨x,.inl rfl,B.toPlaneTri.adj_symm L.xy,B.toPlaneTri.adj_symm L.xv⟩
      | exact ⟨x,.inl rfl,B.toPlaneTri.adj_symm L.xv,B.toPlaneTri.adj_symm L.xy⟩
      | exact ⟨y,.inr (.inl rfl),L.xy,B.toPlaneTri.adj_symm L.yv⟩
      | exact ⟨y,.inr (.inl rfl),B.toPlaneTri.adj_symm L.yv,L.xy⟩

lemma cover (L : Lone B x y z u v) (dv : B.deg v = 6) (vz : ¬ B.toPlaneTri.adj v z)
    {a : V} (da : B.deg a < 6) :
    B.toPlaneTri.adj x a ∨ B.toPlaneTri.adj y a ∨ B.toPlaneTri.adj v a ∨ B.toPlaneTri.adj z a := by
  have P := L.passive dv vz
  let S := fun w => w = x ∨ w = y ∨ w = v
  obtain ⟨b,hb,h⟩ := p3_patch B L.hp (fun w => S w ∨ w = z) (by
    intro w hw; simp only [L.pos,Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl|rfl <;> simp [S]) (by
    rintro w (h|rfl)
    · exact P.high w h
    · rw [L.dz]; decide) (by
    rintro r s (hr|rfl) (hs|rfl) e
    · obtain ⟨c,hc,rc,sc⟩ := P.support r s hr hs e
      exact ⟨c,.inl hc,rc,sc⟩
    · exact (P.far r hr e).elim
    · exact (P.far s hs (B.toPlaneTri.adj_symm e)).elim
    · exact (p3_ne (G := B) e rfl).elim) da
  change (b = x ∨ b = y ∨ b = v) ∨ b = z at hb
  rcases hb with (rfl|rfl|rfl)|rfl
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

end Lone

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeRaised -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

variable {B : PhysPlane D V} {x y z u v k m : V} {H : HomotopyDiskPlane D V}

structure Raised (B : PhysPlane D V) (H : HomotopyDiskPlane D V)
    (x y z u v k m : V) : Prop extends Lone B x y z u v where
  du : B.deg u < 6
  dv : B.deg v = 6
  km : k ≠ m
  hv : H.deg v = 7
  hz : H.deg z = 7
  hk : H.deg k = 5
  hm : H.deg m = 5
  onlyH : ∀ a, H.deg a ≠ 6 → a = v ∨ a = z ∨ a = k ∨ a = m
  neg : ∀ a, B.deg a < 6 ↔ a = u ∨ a = k ∨ a = m
  four : ∀ a, B.deg a = 4 ↔ a = u ∧ (a = k ∨ a = m)
  vzrow : ∀ a, H.toPlaneTri.adj v a ↔ a = u ∨ B.toPlaneTri.adj v a
  zrow : ∀ a, H.toPlaneTri.adj z a ↔ B.toPlaneTri.adj z a
  back : ∀ a b, H.toPlaneTri.adj a b →
    B.toPlaneTri.adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u)
  keep : ∀ a b, (a ≠ x ∨ b ≠ y) → (a ≠ y ∨ b ≠ x) → B.toPlaneTri.adj a b → H.toPlaneTri.adj a b

set_option maxHeartbeats 2000000 in
lemma Lone.raise (L : Lone B x y z u v) (G : HomotopyDiskPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) (du : B.deg u < 6) :
    ∃ H k m, Raised B H x y z u v k m := by
  have dv := L.reg G hG du
  have dx := L.dx; have dy := L.dy; have dz := L.dz
  have nd := L.nd; simp at nd
  have dis : u ≠ x ∧ u ≠ y ∧ u ≠ z ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧ v ≠ u := by
    grind only
  obtain ⟨d,h,g⟩ := L.xy
  obtain ⟨H,lb,deg,_,fwd,bwd,tw,vert⟩ := flip_ge_five G B hG (d := d)
    ⟨by rw [h,dx]; decide,by rw [g,dy]; decide⟩
  have e := flip_excess B H.toPlaneTri (d := d) deg
  rw [h,g,dx,dy,L.hp] at e
  have two : H.toPlaneTri.totalP = 2 := by
    rcases L.opp h g with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] at e <;> split_ifs at e <;> omega
  rw [h,g] at fwd
  have eq : ∀ a, (H.deg a : ℤ) = (B.deg a : ℤ) -
      (if a = x ∨ a = y then 1 else 0) + (if a = u ∨ a = v then 1 else 0) := by
    intro a
    rw [deg,h,g]
    rcases L.opp h g with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r]
    split_ifs <;> grind only
  have hv : H.deg v = 7 := by
    have a := eq v; simp [dis,dv] at a; omega
  have hz : H.deg z = 7 := by
    have a := eq z; simp [Ne.symm nd.1.2,Ne.symm nd.2,Ne.symm dis.2.2.1,
      Ne.symm dis.2.2.2.2.2.1,dz] at a; omega
  have vz : v ≠ z := dis.2.2.2.2.2.1
  have lb5 := no_deg4_after_flip H two lb vz hv hz
  have total : H.toPlaneTri.totalN = 2 := H.toPlaneTri.totalP_eq_totalN.symm.trans two
  obtain ⟨k,hk⟩ : ∃ k, H.deg k = 5 := by
    by_contra! none
    have hz0 : H.toPlaneTri.totalN = 0 := by
      apply Finset.sum_eq_zero
      intro a _
      have := lb5 a; have := none a
      unfold PlaneTri.negExc; omega
    omega
  obtain ⟨m,_,_,mk,hm,onlyH⟩ := second_deg5_of_flip H two lb5 vz hv hz hk
  have low : ∀ a, H.deg a = 5 ↔ a = k ∨ a = m := by
    intro a; constructor
    · intro ha
      rcases onlyH a (by omega) with rfl|rfl|rfl|rfl <;> first | omega | simp
    · rintro (rfl|rfl) <;> assumption
  have uv : H.toPlaneTri.adj v u := by
    have ne : H.T.twin d ≠ d := by
      rw [tw]; intro he
      have : B.T.vert (B.T.twin d) = y := g
      rw [he,h] at this; exact nd.1.1 this
    have left : H.T.head d = B.toPlaneTri.oppLeft d := by
      change H.T.vert (H.T.twin d) = _
      rw [vert,ite_eq_right ne,tw,ite_eq_left rfl]
    have right : H.T.vert d = B.toPlaneTri.oppRight d := by rw [vert,ite_eq_left rfl]
    rcases L.opp h g with ⟨l,r⟩|⟨l,r⟩
    · exact ⟨d,right.trans r,left.trans l⟩
    · exact H.toPlaneTri.adj_symm ⟨d,right.trans r,left.trans l⟩
  refine ⟨H,k,m,L,du,dv,mk.symm,hv,hz,hk,hm,onlyH,?_,?_,?_,?_,?_,fwd⟩
  · intro a; rw [← low]
    have ha := eq a; have := lb5 a
    split_ifs at ha <;> grind only
  · intro a; rw [← low]
    have ha := eq a; have := lb5 a
    split_ifs at ha <;> grind only
  · intro a; constructor
    · intro ha; by_cases e : a = u
      · exact .inl e
      right; by_contra n
      apply bwd v a _ _ n ha
      all_goals rcases L.opp h g with ⟨l,r⟩|⟨l,r⟩ <;> grind only
    · rintro (rfl|a')
      · exact uv
      · exact fwd _ _ (.inl dis.2.2.2.1) (.inl dis.2.2.2.2.1) a'
  · intro a
    refine ⟨?_,fwd _ _ (.inl (Ne.symm nd.1.2)) (.inl (Ne.symm nd.2))⟩
    intro ha
    by_contra n
    apply bwd z a _ _ n ha
    all_goals rcases L.opp h g with ⟨l,r⟩|⟨l,r⟩ <;> grind only
  · intro a b ab
    by_contra! bad
    apply bwd a b _ _ bad.1 ab
    all_goals rcases L.opp h g with ⟨l,r⟩|⟨l,r⟩ <;> grind only


end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeLoneCheck -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

namespace Slit

variable {B : PhysPlane D V} {x : V} {p : D}

def ExactMark (B : PhysPlane D V) (p : D) (x : V) (s : Mark) : Prop :=
  B.deg (s.point B p) = s.n ∧ (s.j ≠ 0 → s.point B p ≠ x ∧ ¬ B.toPlaneTri.adj x (s.point B p))

def closes (bg : Seven → ℕ) (N : List Mark) : Bool :=
  decide (sweep (fanSteps (ringDegree bg N) (tips N)) 0 = ((0,0),-2))

def orderedTips (bg : Seven → ℕ) (N : List Mark) : Bool :=
  (List.finRange 7).all (fun i => proper (ringDegree bg N i) (tips N i))

lemma exact_fan (G : HomotopyDiskPlane D V) (hG : G.toPlaneTri = B.toPlaneTri)
    (dx : B.deg x = 7) (hp : B.T.vert p = x) (bg : Seven → ℕ) (N : List Mark)
    (fit : ∀ s ∈ N, ExactMark B p x s)
    (nod : (N.map fun s => s.point B p).Nodup)
    (exc : ∀ v, B.deg v ≠ 6 → v ≠ x → ¬ B.toPlaneTri.adj x v → ∃ s ∈ N, s.point B p = v)
    (reg : ∀ i, B.deg (nbr7 B.T p i) ≠ bg i → ∃ s ∈ N, s.point B p = nbr7 B.T p i)
    (hl : orderedTips bg N) : closes bg N := by
  apply decide_eq_true
  refine fan G B hG dx hp _ _ ?_ (fun i => List.all_eq_true.mp hl i (List.mem_finRange _)) ?_ ?_
    (marks_nodup B p N nod) ?_
  · intro i; apply degree_eq
    · intro s hs hi hj
      have := (fit _ hs).1
      simpa [Mark.point,hj,hi] using this.symm
    intro ne
    obtain ⟨s,hs,e⟩ := reg i ne
    have hj : s.j = 0 := by
      by_contra hj
      exact ((fit _ hs).2 hj).2 (by rw [e]; exact nbr7_adj_center' B.toSimplePlaneTri hp i)
    refine ⟨s,hs,nbr7_inj B.toSimplePlaneTri dx hp ?_,hj⟩
    simpa [Mark.point,hj] using e
  · intro i a ha
    obtain ⟨h1,h2⟩ := mem_tips.mp ha
    simpa [Mark.point,h2,twig] using (fit _ h1).1
  · intro i a ha
    obtain ⟨h1,h2⟩ := mem_tips.mp ha
    simpa [Mark.point,h2,twig] using (fit _ h1).2 h2
  · intro v hv
    by_cases h : v = x
    · exact .inl h
    by_cases a : B.toPlaneTri.adj x v
    · exact .inr (.inl a)
    obtain ⟨s,hs,rfl⟩ := exc _ hv h a
    have hj : s.j ≠ 0 := by
      intro e; apply a; simp only [Mark.point,e,ite_true]; exact nbr7_adj_center' B.toSimplePlaneTri hp _
    exact .inr (.inr ⟨s.i,(s.j,s.n),mem_tips.mpr ⟨hs,hj⟩,by simp [Mark.point,hj]⟩)

def singleBg (i : Seven) := if i = 0 then 7 else 6

def pairSlot (j : Fin 8) : Mark :=
  if h : j.val < 4 then ⟨⟨j.val+2,by omega⟩,0,5⟩ else ⟨0,j.val-2,5⟩

def pairCheck (u : Seven) (a b : Mark) (i : Seven) (j : ℕ) : Bool :=
  let N := [⟨u,0,5⟩,a,b,⟨i,j,7⟩]
  orderedTips singleBg N && !closes singleBg N

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
lemma check_pair : ∀ (u : Seven), (u = 1 ∨ u = 6) →
    ∀ (a b : Fin 8), a.val < b.val → ∀ (i : Seven), i ≠ 0 → i ≠ (pairSlot a).i → i ≠ (pairSlot b).i →
      ∀ j : Fin 3, pairCheck u (pairSlot a) (pairSlot b) i (j.val+2) := by
  decide +kernel

end Slit

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeLoneFree -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

open Slit

namespace Lone

variable {B : PhysPlane D V} {x y z u v k m : V} {p : D}

lemma put (L : Lone B x y z u v) (hp : B.T.vert p = x) (hq : B.T.head p = y)
    (dk : B.deg k = 5) (a : B.toPlaneTri.adj x k ∨ B.toPlaneTri.adj y k)
    (ny : ¬ (B.toPlaneTri.adj x k ∧ B.toPlaneTri.adj y k)) :
    ∃ j, (pairSlot j).point B p = k ∧ ExactMark B p x (pairSlot j) ∧
      ((pairSlot j).i ≠ 0 → nbr7 B.T p (pairSlot j).i = k) := by
  have dx := L.dx; have dy := L.dy
  have n : k ≠ x := fun e => by rw [e] at dk; omega
  have h0 : nbr7 B.T p 0 = y := hq
  by_cases h : B.toPlaneTri.adj x k
  · obtain ⟨i,hi⟩ := (adj_center_iff_nbr7' B.toSimplePlaneTri dx hp k).mp h
    have ne : i ≠ 0 := fun e => by rw [e,h0] at hi; rw [hi] at dy; omega
    have no : ¬ (i = 1 ∨ i = 6) := by
      intro e; apply ny; refine ⟨h,?_⟩
      rw [← hi,← h0,nbr7_adj_iff B.toSimplePlaneTri dx hp]; exact e
    have test : ∀ i : Seven, i ≠ 0 → ¬ (i = 1 ∨ i = 6) →
        ∃ j : Fin 8, pairSlot j = ⟨i,0,5⟩ := by decide
    obtain ⟨j,hj⟩ := test i ne no
    refine ⟨j,?_⟩; rw [hj]
    exact ⟨hi,⟨by change B.deg (nbr7 B.T p i) = 5; rw [hi,dk],fun e => (e rfl).elim⟩,fun _ => hi⟩
  obtain ⟨i,lo,up,e⟩ := outer_slot B hp n h (by rw [hq]; exact a.resolve_left h)
  rw [hq,dy] at up
  have test : ∀ l : Fin 6, 2 ≤ l.val → ∃ j : Fin 8, pairSlot j = ⟨0,l.val,5⟩ := by decide
  obtain ⟨j,hj⟩ := test ⟨i,by omega⟩ lo
  refine ⟨j,?_⟩; rw [hj]
  have he : Mark.point ⟨0,i,5⟩ B p = k := by
    simp only [Mark.point,show i ≠ 0 by omega,ite_false]; exact e
  exact ⟨he,⟨by rw [he,dk],fun _ => by rw [he]; exact ⟨n,h⟩⟩,fun e => (e rfl).elim⟩

set_option maxHeartbeats 1500000 in
lemma no_free (L : Lone B x y z u v) (G : HomotopyDiskPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri)
    (du : B.deg u = 5) (dv : B.deg v = 6)
    (dk : B.deg k = 5) (dm : B.deg m = 5)
    (nd : [u,k,m].Nodup) (neg : ∀ a, B.deg a < 6 → a = u ∨ a = k ∨ a = m)
    (ak : B.toPlaneTri.adj x k ∨ B.toPlaneTri.adj y k)
    (am : B.toPlaneTri.adj x m ∨ B.toPlaneTri.adj y m)
    (zk : ¬ B.toPlaneTri.adj z k) (zm : ¬ B.toPlaneTri.adj z m)
    {c : V} (xc : B.toPlaneTri.adj x c) (zc : B.toPlaneTri.adj z c) : False := by
  obtain ⟨p,hp,hq⟩ := L.xy
  have dx := L.dx; have dy := L.dy; have dz := L.dz
  have h0 : nbr7 B.T p 0 = y := hq
  have n := nd; simp at n
  have ob : ∀ a, B.deg a = 5 → u ≠ a → ¬ (B.toPlaneTri.adj x a ∧ B.toPlaneTri.adj y a) := by
    rintro a da ua ⟨ha,hb⟩
    have := B.toSimplePlaneTri.common_nbr_of_adj_eq_opp hp hq ha hb
    have := L.opp hp hq
    grind only
  obtain ⟨a,ha,fa,ga⟩ := L.put hp hq dk ak (ob k dk n.1.1)
  obtain ⟨b,hb,fb,gb⟩ := L.put hp hq dm am (ob m dm n.1.2)
  obtain ⟨r,hr⟩ := (adj_center_iff_nbr7' B.toSimplePlaneTri dx hp u).mp L.xu
  have side : r = 1 ∨ r = 6 := by
    have := L.yu
    rw [← h0,← hr,nbr7_adj_iff B.toSimplePlaneTri dx hp] at this; exact this
  obtain ⟨i,hi⟩ := (adj_center_iff_nbr7' B.toSimplePlaneTri dx hp c).mp xc
  have zne := L.nd; simp at zne
  have cy : c ≠ y := fun e => L.yz (B.toPlaneTri.adj_symm (e ▸ zc))
  have cz := p3_ne (G := B) zc
  have cx := p3_ne (G := B) xc
  have dc : B.deg c ≤ 6 := by
    by_contra! gt
    have := B.mem_posVerts_iff.mpr gt
    simp only [L.pos,Finset.mem_insert,Finset.mem_singleton] at this
    grind only
  have ni : i ≠ 0 := fun e => cy (hi.symm.trans (e ▸ h0))
  have ia : i ≠ (pairSlot a).i := fun e => zk (by rw [← ga (e ▸ ni),← e,hi]; exact zc)
  have ib : i ≠ (pairSlot b).i := fun e => zm (by rw [← gb (e ▸ ni),← e,hi]; exact zc)
  let d := B.T.rotVInv^[i.val] p
  have hd : B.T.head d = c := hi
  obtain ⟨j,lj,hj,ej⟩ := outer_slot B (d := d) (by rw [vert_rotVInv_iter,hp])
    (Ne.symm zne.1.2) L.xz (by rw [hd]; exact B.toPlaneTri.adj_symm zc)
  rw [hd] at hj
  let f : Mark := ⟨i,j,7⟩
  have hf : f.point B p = z := by simp only [f,Mark.point,show j ≠ 0 by omega,ite_false]; exact ej
  have ff : ExactMark B p x f := by
    unfold ExactMark; rw [hf,dz]; exact ⟨rfl,fun _ => ⟨Ne.symm zne.1.2,L.xz⟩⟩
  let s : Mark := ⟨r,0,5⟩
  have hs : s.point B p = u := hr
  have fs : ExactMark B p x s := ⟨by rw [hs,du],fun e => (e rfl).elim⟩
  have elim : ∀ a b : Fin 8, a.val < b.val → i ≠ (pairSlot a).i → i ≠ (pairSlot b).i →
      ExactMark B p x (pairSlot a) → ExactMark B p x (pairSlot b) →
      (((pairSlot a).point B p = k ∧ (pairSlot b).point B p = m) ∨
       ((pairSlot a).point B p = m ∧ (pairSlot b).point B p = k)) → False := by
    intro l t lt il it fl ft perm
    have chk := check_pair r side l t lt i ni il it ⟨j-2,by omega⟩
    change pairCheck r (pairSlot l) (pairSlot t) i (j-2+2) = true at chk
    rw [show j-2+2 = j by omega] at chk
    let N := [s,pairSlot l,pairSlot t,f]
    have ans : orderedTips singleBg N = true ∧ closes singleBg N = false := by
      simpa only [pairCheck,Bool.and_eq_true,Bool.not_eq_true'] using chk
    apply Bool.false_ne_true (ans.2.symm.trans _)
    apply exact_fan G hG dx hp singleBg N _ _ _ _ ans.1
    · intro q h; simp only [N,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl <;> assumption
    · simp [N,hs,hf]; grind only
    · intro w hw wx nw
      simp [N,hs,hf]
      have := L.toTriple7.only hw
      rw [B.mem_negVerts_iff] at this
      have := L.xy
      grind only
    · intro q ne
      have nq : q ≠ 0 := by intro e; subst q; simp [h0,dy,singleBg] at ne
      simp only [singleBg,nq,ite_false] at ne
      have qx := nbr7_ne_center B.toSimplePlaneTri hp q
      have qz : nbr7 B.T p q ≠ z := fun h => L.xz (h ▸ nbr7_adj_center' B.toSimplePlaneTri hp q)
      have qy : nbr7 B.T p q ≠ y := fun h => nq (nbr7_inj B.toSimplePlaneTri dx hp (h.trans h0.symm))
      have := L.toTriple7.only ne
      rw [B.mem_negVerts_iff] at this
      simp [N,hs,hf]
      grind only
  rcases lt_trichotomy a.val b.val with lt|eq|lt
  · exact elim a b lt ia ib fa fb (.inl ⟨ha,hb⟩)
  · rw [Fin.ext eq] at ha; exact n.2 (ha.symm.trans hb)
  · exact elim b a lt ib ia fb fa (.inr ⟨hb,ha⟩)

end Lone

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeLoneCover -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

variable {B : PhysPlane D V} {x y z u v k m : V} {S : V → Prop}

def ActiveRim (B : PhysPlane D V) (S : V → Prop) (z a : V) : Prop :=
  B.toPlaneTri.adj z a ∧ (B.deg a < 6 ∨ ∃ b, S b ∧ B.toPlaneTri.adj b a)

lemma Passive.clique (P : Passive B x y z S) (T : Triple7 B x y z)
    (h : ∀ a b, ActiveRim B S z a → ActiveRim B S z b → a ≠ b → B.toPlaneTri.adj a b) : False := by
  by_cases someA : ∃ a, ActiveRim B S z a
  · obtain ⟨a,ha⟩ := someA
    obtain ⟨p,hp,ea⟩ := ha.1
    have h0 : nbr7 B.T p 0 = a := ea
    have pair : ∀ i j, ActiveRim B S z (nbr7 B.T p i) → ActiveRim B S z (nbr7 B.T p j) →
        i ≠ j → j = i+1 ∨ j = i+6 := by
      intro i j hi hj ne
      rw [← nbr7_adj_iff B.toSimplePlaneTri T.dz hp]
      exact h _ _ hi hj (fun e => ne (nbr7_inj B.toSimplePlaneTri T.dz hp e))
    have side : ∀ i, ActiveRim B S z (nbr7 B.T p i) → i = 0 ∨ i = 1 ∨ i = 6 := by
      intro i hi; by_cases e : i = 0
      · exact .inl e
      · exact .inr (pair 0 i (h0 ▸ ha) hi (Ne.symm e))
    by_cases one : ActiveRim B S z (nbr7 B.T p 1)
    · apply P.zeros T hp
      intro i hi
      have act : ActiveRim B S z (nbr7 B.T p i) := ⟨nbr7_adj_center' B.toSimplePlaneTri hp i,hi⟩
      rcases side i act with rfl|rfl|rfl
      · exact .inl rfl
      · exact .inr rfl
      · exact absurd (pair 1 6 one act (by decide)) (by decide)
    have zero : ∀ i, ActiveRim B S z (nbr7 B.T p i) → Pair87.mirrorW i = 0 := by
      intro i hi; rcases side i hi with rfl|rfl|rfl
      · rfl
      · exact (one hi).elim
      · rfl
    apply P.profile T hp Pair87.mirrorW Pair87.profile_mirror 0 (by decide) _ _ (.inl rfl)
    · exact fun i b hb ba => zero i ⟨nbr7_adj_center' B.toSimplePlaneTri hp i,.inr ⟨b,hb,ba⟩⟩
    · exact fun i di => (zero i ⟨nbr7_adj_center' B.toSimplePlaneTri hp i,.inl di⟩).le
  obtain ⟨p,hp⟩ := B.exists_dart z
  exact P.zeros T hp (fun i hi => (someA ⟨_,nbr7_adj_center' B.toSimplePlaneTri hp i,hi⟩).elim)

namespace Lone

set_option maxHeartbeats 1000000 in
lemma cover_join (L : Lone B x y z u v) (dv : B.deg v = 6) (vz : B.toPlaneTri.adj v z)
    (n4 : ∀ a, B.deg a ≠ 4)
    (reg : ∀ a, B.toPlaneTri.adj v a → B.toPlaneTri.adj z a → 6 ≤ B.deg a)
    {a : V} (da : B.deg a < 6) (va : ¬ B.toPlaneTri.adj v a) (za : ¬ B.toPlaneTri.adj z a) :
    B.toPlaneTri.adj x a ∨ B.toPlaneTri.adj y a := by
  by_contra! bad
  obtain ⟨p,hp,hq⟩ := vz
  have av : ∀ w, B.toPlaneTri.adj v w → B.toPlaneTri.adj z w → B.toPlaneTri.adj w a := by
    intro w vw zw
    let R := fun t => t = x ∨ t = y ∨ t = z ∨ t = w
    let S := fun t => t = v ∨ R t
    have near : ∀ t, R t → B.toPlaneTri.adj v t := by
      rintro t (rfl|rfl|rfl|rfl)
      · exact B.toPlaneTri.adj_symm L.xv
      · exact B.toPlaneTri.adj_symm L.yv
      · exact ⟨p,hp,hq⟩
      · exact vw
    have buddy : ∀ t, R t → ∃ r, R r ∧ B.toPlaneTri.adj t r := by
      rintro t (rfl|rfl|rfl|rfl)
      · exact ⟨y,.inr (.inl rfl),L.xy⟩
      · exact ⟨x,.inl rfl,B.toPlaneTri.adj_symm L.xy⟩
      · exact ⟨w,.inr (.inr (.inr rfl)),zw⟩
      · exact ⟨z,.inr (.inr (.inl rfl)),B.toPlaneTri.adj_symm zw⟩
    obtain ⟨t,ht,ta⟩ := p3_patch B L.hp S (by
      intro t ht; simp only [L.pos,Finset.mem_insert,Finset.mem_singleton] at ht
      rcases ht with rfl|rfl|rfl <;> simp [S,R]) (by
      rintro t (rfl|rfl|rfl|rfl|rfl)
      · exact dv.ge
      · rw [L.dx]; decide
      · rw [L.dy]; decide
      · rw [L.dz]; decide
      · exact reg _ vw zw) (by
      rintro l r (rfl|hl) (rfl|hr) e
      · exact (p3_ne (G := B) e rfl).elim
      · obtain ⟨b,hb,rb⟩ := buddy r hr
        exact ⟨b,.inr hb,near _ hb,rb⟩
      · obtain ⟨b,hb,lb⟩ := buddy l hl
        exact ⟨b,.inr hb,lb,near _ hb⟩
      · exact ⟨v,.inl rfl,B.toPlaneTri.adj_symm (near _ hl),B.toPlaneTri.adj_symm (near _ hr)⟩) da
    simp only [S,R] at ht
    grind only
  have l := av _ (hp ▸ B.toPlaneTri.adj_vert_oppLeft p) (hq ▸ B.toPlaneTri.adj_head_oppLeft p)
  have r := av _ (hp ▸ B.toPlaneTri.adj_vert_oppRight p) (hq ▸ B.toPlaneTri.adj_head_oppRight p)
  apply B.toSimplePlaneTri.not_adj_oppLeft_oppRight B.deg_ge_four p
  exact p3_common_link (G := B) (a := v) (c := a) (fun e => by rw [e] at dv; omega) va
    (hp ▸ B.toPlaneTri.adj_vert_oppLeft p) (B.toPlaneTri.adj_symm l)
    (hp ▸ B.toPlaneTri.adj_vert_oppRight p) (B.toPlaneTri.adj_symm r)
    (B.toSimplePlaneTri.oppLeft_ne_oppRight B.deg_ge_four p) (fun t h => (n4 t h).elim)

end Lone

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeLoneMatch -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

namespace Raised

variable {B : PhysPlane D V} {x y z u v k m : V} {H : HomotopyDiskPlane D V}

lemma flipNames (R : Raised B H x y z u v k m) : Raised B H x y z u v m k :=
  ⟨R.toLone,R.du,R.dv,R.km.symm,R.hv,R.hz,R.hm,R.hk,
    fun a ha => (R.onlyH a ha).imp_right (Or.imp_right Or.symm),
    fun a => by rw [R.neg,or_comm (a := a = k) (b := a = m)],
    fun a => by rw [R.four,or_comm (a := a = k) (b := a = m)],R.vzrow,R.zrow,R.back,R.keep⟩

lemma no_free (R : Raised B H x y z u v k m) (G : HomotopyDiskPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri)
    (vk : ¬ H.toPlaneTri.adj v k) (vm : ¬ H.toPlaneTri.adj v m)
    (zk : ¬ H.toPlaneTri.adj z k) (zm : ¬ H.toPlaneTri.adj z m) : False := by
  rw [R.vzrow,not_or] at vk vm
  rw [R.zrow] at zk zm
  have n4 : ∀ a, B.deg a ≠ 4 := by
    intro a; rw [ne_eq,R.four]; grind only
  have deg : ∀ a, B.deg a < 6 → B.deg a = 5 := by
    intro a ha; have := B.deg_ge_four a; have := n4 a; omega
  have du := deg u R.du
  have dk := deg k ((R.neg k).mpr (.inr (.inl rfl)))
  have dm := deg m ((R.neg m).mpr (.inr (.inr rfl)))
  have reg : ∀ a, B.toPlaneTri.adj v a → B.toPlaneTri.adj z a → 6 ≤ B.deg a := by
    intro a va za
    by_contra! da
    rcases (R.neg a).mp da with rfl|rfl|rfl
    · exact R.toLone.nov (B.toPlaneTri.adj_symm va)
    · exact zk za
    · exact zm za
  have cover : ∀ a, B.deg a < 6 → ¬ B.toPlaneTri.adj v a → ¬ B.toPlaneTri.adj z a →
      B.toPlaneTri.adj x a ∨ B.toPlaneTri.adj y a := by
    intro a da va za
    by_cases vz : B.toPlaneTri.adj v z
    · exact R.toLone.cover_join R.dv vz n4 reg da va za
    rcases R.toLone.cover R.dv vz da with h|h|h|h
    · exact .inl h
    · exact .inr h
    · exact (va h).elim
    · exact (za h).elim
  have ak := cover k (by omega) vk.2 zk
  have am := cover m (by omega) vm.2 zm
  have nd : [u,k,m].Nodup := by have := R.km; simp; grind only
  have fx : ∀ a, B.toPlaneTri.adj z a → ¬ B.toPlaneTri.adj x a :=
    fun a za xa => R.toLone.no_free G hG du R.dv dk dm nd (fun w => (R.neg w).mp) ak am zk zm xa za
  have fy : ∀ a, B.toPlaneTri.adj z a → ¬ B.toPlaneTri.adj y a :=
    fun a za ya => R.toLone.reverse.no_free G hG du R.dv dk dm nd (fun w => (R.neg w).mp)
      ak.symm am.symm zk zm ya za
  have vz : ¬ B.toPlaneTri.adj v z := fun e => fx _ (B.toPlaneTri.adj_symm e) R.xv
  have P := R.toLone.passive R.dv vz
  have near : ∀ a, ActiveRim B (fun w => w = x ∨ w = y ∨ w = v) z a → B.toPlaneTri.adj v a := by
    rintro a ⟨za,da|⟨w,(rfl|rfl|rfl),wa⟩⟩
    · rcases (R.neg _).mp da with rfl|rfl|rfl
      · exact (fx _ za R.xu).elim
      · exact (zk za).elim
      · exact (zm za).elim
    · exact (fx _ za wa).elim
    · exact (fy _ za wa).elim
    · exact wa
  apply P.clique R.toLone.toTriple7
  intro a b ha hb ne
  have dv := R.dv; have dz := R.dz
  exact p3_common_link (G := B) (a := v) (c := z) (fun e => by rw [e] at dv; omega)
    vz (near _ ha) ha.1 (near _ hb) hb.1 ne (fun a h => (n4 a h).elim)

lemma matched (R : Raised B H x y z u v k m) (G : HomotopyDiskPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) :
    ∃ a b, Raised B H x y z u v a b ∧ H.toPlaneTri.adj v a ∧ H.toPlaneTri.adj z b := by
  have hv := R.hv; have hz := R.hz; have hk := R.hk; have hm := R.hm
  have vz : v ≠ z := fun e => by have := R.dv; rw [e,R.dz] at this; omega
  have vk : v ≠ k := fun e => by rw [e] at hv; omega
  have vm : v ≠ m := fun e => by rw [e] at hv; omega
  have zk : z ≠ k := fun e => by rw [e] at hz; omega
  have zm : z ≠ m := fun e => by rw [e] at hz; omega
  have p := lemma_pairs H v z k m vz vk vm zk zm R.km hv hz hk hm R.onlyH
  have q := lemma_pairs H v z m k vz vm vk zm zk R.km.symm hv hz hm hk R.flipNames.onlyH
  by_cases a : H.toPlaneTri.adj v k
  · exact ⟨_,_,R,a,p a⟩
  by_cases b : H.toPlaneTri.adj v m
  · exact ⟨_,_,R.flipNames,b,q b⟩
  exfalso; apply R.no_free G hG a b
  · exact fun h => b (lemma_pairs H z v k m vz.symm zk zm vk vm R.km hz hv hk hm
      (fun w hw => or_left_comm.mp (R.onlyH w hw)) h)
  · exact fun h => a (lemma_pairs H z v m k vz.symm zm zk vm vk R.km.symm hz hv hm hk
      (fun w hw => or_left_comm.mp (R.flipNames.onlyH w hw)) h)

end Raised

end Conjectures.ArxivProblems.TriangularMinusOneAux
