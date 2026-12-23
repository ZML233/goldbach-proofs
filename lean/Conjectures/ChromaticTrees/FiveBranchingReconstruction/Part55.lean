import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part54

/- GleamMute -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

variable {R : Type} [CommRing R]

namespace Hot
open Jet Coin Probe

def bridge (t e d s : R) := t*(t+e)+d*(t+s*e)
def chart (t l a b c d e k s : R) :=
  (t+a)*(l+b)*bridge t e d s + c*(t+k*a)*bridge t e (k*d) s

lemma packed (a b c d e k s : R) :
    chart 0 0 a b c d e k s = a*d*e*s*(b+k^2*c) := by
  simp only [chart,bridge]
  ring

set_option maxHeartbeats 900000 in
lemma scale {K : Type} [Field K] {u v : K} (hu : u≠0) (hv : v≠0)
    (a b c d e k s : K) :
    chart u⁻¹ v⁻¹ a b c d e k s =
      u⁻¹^3*v⁻¹*mix .fork ⟨u*a,v*b,v*c,u*d,u*e⟩ ⟨k,0,k,s⟩ := by
  simp only [chart,bridge,mix,wing]
  field_simp
  ring

def Mute (x y : Outer) := ∃ z, Sway 1 x y z 0
variable {A B C D E T L K S : Outer}
variable {g i : ℕ}

lemma Mute.add {x y z t : Outer} (m : Mute x y) (n : Mute z t) : Mute (x+z) (y+t) := by
  obtain ⟨a,h⟩ := m
  obtain ⟨b,k⟩ := n
  have p := h.plus k
  rw [add_zero (0:Base)] at p
  exact ⟨_,p⟩

lemma Mute.mul {x y z t : Outer} (m : Mute x y) (n : Mute z t) : Mute (x*z) (y*t) := by
  obtain ⟨a,h⟩ := m
  obtain ⟨b,k⟩ := n
  have p := h.times k
  rw [mul_zero,zero_mul,add_zero] at p
  exact ⟨_,p⟩

lemma Mute.fixed {a : Base} (v : Tip A 0 a) : Mute A A := ⟨_,Sway.fixed v⟩

lemma Mute.turn (u : Mute T 0) (e : Mute E E) (d : Mute D D) (s : Mute S S) :
    Mute (bridge T E D S) (bridge 0 E D S) :=
  (u.mul (u.add e)).add (d.mul (u.add (s.mul e)))

lemma Mute.chart (t : Mute T 0) (l : Mute L 0) (a : Mute A A) (b : Mute B B)
    (c : Mute C C) (d : Mute D D) (e : Mute E E) (k : Mute K K) (s : Mute S S) :
    Tip (Hot.chart T L A B C D E K S-A*D*E*S*(B+K^2*C)) 1 0 := by
  have v := (((t.add a).mul (l.add b)).mul (t.turn e d s)).add
    ((c.mul (t.add (k.mul a))).mul (t.turn e (k.mul d) s))
  rw [← packed]
  obtain ⟨z,h⟩ := v
  exact h.diff

lemma Mute.inverse (p : 0<g) (v : 1< i) : Mute ((temp g)^i)⁻¹ 0 := by
  have t := (tempPow g i).inv (pow_ne_zero _ (scaled_ne p))
  exact ⟨0,t.down (by omega),Tip.empty _,by rw [sub_zero]; exact t.down (by omega)⟩


end Hot

namespace Hot
open Jet Coin Probe

variable {g i : ℕ} {s t : Site} {I J : Block}
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan} {v r q u : ℕ}

def light (g : ℕ) (s : Site) (I : Block) :=
  dot (-(U^g)*film g I) * (shade g).dye s.L
def base (g : ℕ) (s : Site) (I : Block) := -(U^g)*film g I * film g s.L

lemma lit (p : 0< g) (s : Site) (I : Block) :
    Sway 1 (light g s I) (dot (base g s I)) (base g s I) (base g s I * tempo g s.L) := by
  have v := (Sway.fixed (i:=1) (Tip.along (-(U^g)*film g I))).times (turn p s.good)
  simp only [base,light,map_mul] at v ⊢
  simp only [zero_mul,add_zero,mul_assoc] at v ⊢
  exact v

lemma base_ne (p : 0< g) (s : Site) (m : TwigTree.good I) : base g s I ≠ 0 :=
  mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero g pin_ne)) (film_ne p m))
    (film_ne p s.good)

lemma base_diff (p : 0< g) (m : TwigTree.good I) (u : s.w=t.w) (h : s≠t) :
    base g s I-base g t I≠0 := by
  intro z
  unfold base at z
  have e := mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero g pin_ne))
    (film_ne p m)) (sub_eq_zero.mp z)
  exact h (Site.eq u (film_unique p s.good t.good e))

lemma activity_eq (g : ℕ) (s : Site) (I : Block) :
    activity (shade g) s I = (temp g)^s.w*light g s I := by
  rw [activity,path,light,map_mul,map_neg]
  change -(step g)*(temp g)^s.w*(shade g).dye s.L*dot (film g I) = _
  unfold step
  ac_rfl

lemma different (p : 0< g) (m : TwigTree.good I) (j : s.m≠t.m) (k : Base)
    (z : Tip (light g s I-dot k*light g t J) 1 0) : False := by
  have a := lit p s I
  have b := (Sway.fixed (i:=1) (Tip.along k)).times (lit p t J)
  simp only [zero_mul,add_zero,← map_mul,← mul_assoc] at b
  have w := sub_eq_zero.mp ((a.front.minus b.front).unique (z.down (by decide)))
  have v := a.diff.minus b.diff
  rw [← w,sub_sub_sub_cancel_right] at v
  exact tempo_ne p s.good t.good j
    (mul_left_cancel₀ (base_ne p s m) (sub_eq_zero.mp (v.unique z)))

lemma goodPair (p : 0< g) (s : Site) (I : Block) : Mute (light g s I) (light g s I) :=
  Mute.fixed (lit p s I).front

def fringe (x : Plan) (r q u : ℕ) :=
  light q x.A (r ::ₘ 0) * light q x.D (r ::ₘ u ::ₘ 0) *
    light q x.E (u ::ₘ 0) * tie (shade q) u

def north (x : Plan) (q : ℕ) := light q x.B (q ::ₘ 0)
def south (x : Plan) (r q : ℕ) := light q x.C (r ::ₘ q ::ₘ r ::ₘ 0)
def summit (x : Plan) (r q u : ℕ) :=
  fringe x r q u * (north x q+(tie (shade q) r)^2*south x r q)

def scaled (x : Plan) (i v q : ℕ) :=
  ((temp q)^i)⁻¹^3 * ((temp q)^v)⁻¹ * score (shade q) x .fork

lemma Rows.trim (h : Rows x i v r q u) :
    scaled x i v q = chart ((temp q)^i)⁻¹ ((temp q)^v)⁻¹
      (light q x.A (r ::ₘ 0)) (north x q) (south x r q)
      (light q x.D (r ::ₘ u ::ₘ 0)) (light q x.E (u ::ₘ 0))
      (tie (shade q) r) (tie (shade q) u) := by
  rw [scale (pow_ne_zero i (temp_ne h.qpos)) (pow_ne_zero v (temp_ne h.qpos))]
  simp only [scaled,score,seats,links,h.p,h.q₀,h.r₀,h.s₀,activity_eq,h.a,h.b,h.c,h.d,h.e,
    closed,north,south]

lemma Rows.mute (h : Rows x i v r q u) (m : 1< i) :
    Tip (scaled x i v q-summit x r q u) 1 0 := by
  rw [h.trim]
  exact Mute.chart (Mute.inverse h.qpos m) (Mute.inverse h.qpos (m.trans h.m))
    (goodPair h.qpos _ _) (goodPair h.qpos _ _) (goodPair h.qpos _ _)
    (goodPair h.qpos _ _) (goodPair h.qpos _ _) (Mute.fixed (link _ _)) (Mute.fixed (link _ _))

lemma Rows.steady (h : Rows x i v r q u) (o : q≠u) :
    ∃ w, w≠0 ∧ Tip (fringe x r q u) 0 w := by
  have a := (lit h.qpos x.A (r ::ₘ 0)).front
  have d := (lit h.qpos x.D (r ::ₘ u ::ₘ 0)).front
  have e := (lit h.qpos x.E (u ::ₘ 0)).front
  refine ⟨_,?_,((a.mul d).mul e).mul (link q u)⟩
  exact mul_ne_zero (mul_ne_zero
    (mul_ne_zero (base_ne h.qpos _ (singleton h.rpos))
      (base_ne h.qpos _ (pair_good h.rpos h.spos)))
    (base_ne h.qpos _ (singleton h.spos))) (lock_ne h.spos o)

end Hot

end LeafSplit.Atlas.Gleam
end

/- GleamFinal -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

variable {R : Type} [CommRing R]

namespace Hot
open Jet Coin Probe

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan}
variable {i v r q s : ℕ}

lemma dye_add (p : Paint Outer) (I J : Block) : p.dye (I+J)=p.dye I*p.dye J := by
  simp only [Paint.dye,Multiset.map_add,Multiset.prod_add]

lemma Duo.fringe_eq (h : Duo G H x y i v r q s) : fringe x r q s=fringe y r q s := by
  have e := congrArg (shade q).dye h.few
  simp only [sparse,dye_add] at e
  have g (a b c d e f k : Outer) : a*b*(c*d)*(e*f)*k = (a*c*e*k)*(b*d*f) := by ac_rfl
  rw [fringe,fringe,light,light,light,light,light,light,g,g,e]

lemma Duo.product (h : Duo G H x y i v r q s) : north x q*south x r q=north y q*south y r q := by
  have e := congrArg (shade q).dye h.many
  simp only [dense,dye_add] at e
  simp only [north,south,light]
  rw [mul_mul_mul_comm,mul_mul_mul_comm (dot _) ((shade q).dye y.B.L),e]

lemma factor_change (a b c d f k : R) (e : a*c=b*d) :
    (f*(a+k*c)-f*(b+k*d))*a = (f*(a-b))*(a-k*d) := by
  linear_combination f*k*e

lemma Duo.factor (h : Duo G H x y i v r q s) :
    (summit x r q s-summit y r q s)*north x q =
      fringe x r q s*(north x q-north y q)*(north x q-(tie (shade q) r)^2*south y r q) := by
  rw [summit,summit,← h.fringe_eq]
  exact factor_change _ _ _ _ _ _ h.product

lemma Duo.extract (h : Duo G H x y i v r q s) :
    Tip (summit x r q s-summit y r q s) 1 0 := by
  have m := high h
  have f := (h.w.mute m).minus (h.u.mute m)
  have t : scaled x i v q=scaled y i v q := by rw [scaled,scaled,read h.h.t h.u.qpos]
  rw [t,sub_sub_sub_cancel_left,sub_zero] at f
  exact f

lemma Duo.difference (h : Duo G H x y i v r q s) (u : q≠s) :
    Tip (north x q-dot ((lock q r)^2)*south y r q) 1 0 := by
  obtain ⟨a,b,c⟩ := h.u.steady u
  have p := h.u.qpos
  have z : Tip (north x q) 0 (base q x.B (q ::ₘ 0)) := (lit p _ _).front
  have w : Tip (north y q) 0 (base q y.B (q ::ₘ 0)) := (lit p _ _).front
  have l := c.mul (z.minus w)
  have g := mul_ne_zero b (base_diff p (singleton p) h.h.w.b h.b)
  have m := h.extract.mul z
  rw [h.factor,zero_mul] at m
  have d := m.div l g
  rw [sub_zero,zero_div,mul_comm (fringe x r q s*(north x q-north y q)),
    mul_div_cancel_right₀ _ (l.ne g),knot,← map_pow] at d
  exact d

lemma Duo.impossible (h : Duo G H x y i v r q s) (u : q≠s) : False := by
  have l : x.B.m≠y.C.m := by
    have a := h.h.t.row.mid.1
    have b := h.h.t.col.mid.2.1
    rw [h.u.b] at a
    rw [h.w.c] at b
    omega
  exact different (I:=q ::ₘ 0) (J:=r ::ₘ q ::ₘ r ::ₘ 0)
    h.u.qpos (singleton h.u.qpos) l _ (h.difference u)

end Hot

namespace Fork
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {x y z : Plan} {i : ℕ}

lemma CaseAE.impossible (h : CaseAE G H x y z i) : False :=
  (Hot.arrange h).impossible (Hot.avoid_end h)

lemma Layer.lastPair (h : Layer G H x y z i) (a : x.A≠z.A) (b : x.B=z.B) :
    Nonempty (G ≃g H) := by
  have e : x.E≠z.E := fun e => h.swap.two b e
  rcases h.pairAE a b e with p|p|p
  · exact p
  · exact p.impossible.elim
  exact p.impossible.elim

lemma Layer.complete (h : Layer G H x y z i) : Nonempty (G ≃g H) := by
  by_cases a : x.A=z.A
  · exact h.swap.lastPair (fun b => h.one a b) a
  by_cases b : x.B=z.B
  · exact h.lastPair a b
  by_cases e : x.E=z.E
  · rcases h.pairAB a b e with p|p|p
    · exact p
    · exact (Hot.impossibleAB p).elim
    exact (Hot.impossibleAB p).elim
  rcases h.three a b e with p|p|p
  · exact p
  · exact p.impossible.elim
  exact p.impossible.elim

lemma resolved (h : Panel G H .fork x y) : Nonempty (G ≃g H) := by
  rcases Layer.first h with v|⟨z,i,q⟩
  · exact v
  exact q.complete

theorem fixed : Fixed .fork := by
  intro n G H x y t w
  rcases roads t w with j|⟨a,j⟩
  · exact resolved ⟨t,w,j⟩
  exact resolved (x:=x) (y:=y.swap)
    ⟨t.turn.swap.turn,⟨a.trans w.b,a.symm.trans w.a,w.c,w.d,w.e⟩,j⟩

end Fork

end LeafSplit.Atlas.Gleam
end
