import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part43
import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part03

/- GleamFour -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

variable {R : Type} [CommRing R]

namespace Fork.Stub
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan}

def gapDelta (X R T E F S j : ℤ) (k : ℕ) :=
  (X+T)^k-(X+R)^k+(F+R)^k-(E+R)^k+
    (E+S)^k-(F+S)^k+(F+S+j)^k-(E+S+j)^k

lemma impossible {X R T E F S j : ℤ} (e : 0<E) (d : 0<j) (r : R≠T)
    (b : E+R=F+T) (a : X+T=j+S)
    (m : ∀ k, gapDelta X R T E F S j k=0) : False := by
  have u : F=E+R-T := by omega
  have v : X=j+S-T := by omega
  have g := m 2
  have l := m 3
  rw [gapDelta,u,v] at g l
  have i : 2*(R-T)*(E+R-S)=0 := by linear_combination g
  have n : 2*(R-T)≠0 := mul_ne_zero (by decide) (sub_ne_zero.mpr r)
  have h := (mul_eq_zero.mp i).resolve_left n
  rw [show S=E+R by omega] at l
  have z : 2*(R-T)*(3*j*E)=0 := by linear_combination l
  exact (mul_ne_zero n (by positivity)) z

variable (hx : Stub x) (hy : Stub y) (t : Contest G H .fork .fork x y)
  (c : 1<x.C.w) (k : 1<y.C.w) (g : x.s=y.s) (a : x.D.size=y.D.size)
  (z : x.E.size+x.r=y.E.size+y.r) (d : x.r≠y.r)
  (p : x.p=y.r) (l : y.p=x.r) (q : x.q=y.q)

include hx hy t c k g a z d p l q

lemma clash (f : x.q≠y.r) (h : x.q=x.r) : False := by
  have u := identify hx hy t c k g d p q f l
  have e := epos hx t.row
  have j := dpos hx t.row
  apply impossible (X:=x.A.size) (R:=x.r) (T:=y.r) (E:=x.E.size) (F:=y.E.size)
    (S:=x.s) (j:=x.D.size) (by omega) (by omega) (by omega) (by omega) (by omega)
  intro i
  have v := start hx hy t (fun j => ((j:ℤ)+x.r)^i)
  have w := stop hx hy t (fun j => (j:ℤ)^i)
  simp only [Nat.cast_add,p,l,← q,h,← g,← a] at w
  unfold gapDelta
  linear_combination w - v

lemma clear (f : x.q≠y.r) (h : x.q≠x.r) : False := by
  have u := identify hx hy t c k g d p q f l
  have v := identify hy hx t.turn k c g.symm d.symm l q.symm (by omega) p
  have m := start hx hy t (fun j => (j:ℤ))
  have w := stop hx hy t (fun j => (j:ℤ)^2)
  have j := dpos hx t.row
  have B : x.B.size=y.B.size := by omega
  have A : x.A.size+x.p=y.A.size+y.p := by omega
  rw [A,B,q,← g,← a] at w
  simp only [Nat.cast_add] at w
  have i : 2*(x.D.size:ℤ)*((y.E.size:ℤ)-x.E.size)=0 := by linear_combination w
  exact (mul_ne_zero (by positivity) (by omega)) i

lemma ordered : False := by
  by_cases f : x.q=y.r
  · exact clash hy hx t.turn k c g.symm a.symm z.symm d.symm l p q.symm
      (by omega) (by omega)
  by_cases h : x.q=x.r
  · exact clash hx hy t c k g a z d p l q f h
  exact clear hx hy t c k g a z d p l q f h

omit p l q in
lemma disagree : False := by
  have r : x.p ::ₘ x.q ::ₘ x.r ::ₘ 0=y.p ::ₘ y.q ::ₘ y.r ::ₘ 0 := by
    have i := t.gaps
    simp only [Plan.gaps,Counts.quad,← g] at i
    apply (Multiset.cons_inj_right x.s).mp
    simpa only [Multiset.cons_swap] using i
  rcases Counts.triple r with ⟨_,_,i⟩|⟨u,v,i⟩|⟨_,_,i⟩|⟨u,v,i⟩|⟨u,v,i⟩|⟨u,v,i⟩
  · contradiction
  · exact ordered hx.swap hy.swap t.paired_swap c k g a z d v i.symm u
  · contradiction
  · exact ordered hx.swap hy t.swap c k g a z d v i.symm u
  · exact ordered hx hy.swap t.turn.swap.turn c k g a z d u i.symm v
  exact ordered hx hy t c k g a z d u i.symm v

omit p l q d in
theorem middle : x.r=y.r := by
  by_contra i
  exact disagree hx hy t c k g a z i


end Fork.Stub
namespace Fork
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan}

theorem aligned (t : Contest G H .fork .fork x y) (w : Weights x y)
    (b : x.B.w=x.A.w) :
    (x.r=y.r ∧ x.s=y.s) ∨ (Stub x ∧ Stub y ∧ x.C.w=1 ∧ y.C.w=1 ∧
      x.D.size=y.D.size ∧ x.E.size+x.r+x.s=y.E.size+y.r+y.s) := by
  rcases stem t w b with p|⟨a,b,d,e,_,z,u,s⟩
  · exact Or.inl p
  have hx : Stub x := ⟨a,b,e,d⟩
  have hy := hx.move w
  have c := w.c
  have i := x.C.pos
  by_cases k : x.C.w=1
  · exact Or.inr ⟨hx,hy,k,by omega,z,u⟩
  have g := s.resolve_left k
  exact Or.inl ⟨Stub.middle hx hy t (by omega) (by omega) g z (by omega),g⟩

end Fork

end LeafSplit.Atlas.Gleam
end

/- Packets -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Limb

def seed : Limb → Uni
  | tip k => u^k
  | fork _ _ _ => 0

lemma mask_direct (a : Limb) : mask a.direct = 1-u*seed a := by
  cases a with
  | tip k => simp [direct,mask,seed,pow_succ',u]
  | fork => simp [direct,mask,seed]

lemma label_fork (a b : Limb) :
    label (a.direct + b.direct) = -(seed a) - seed b + u*seed a*seed b := by
  have e : mask (a.direct + b.direct) = mask a.direct * mask b.direct := by
    simp [mask]
  apply mul_left_cancel₀ (show u ≠ 0 from X_ne_zero)
  rw [link,e,mask_direct,mask_direct]
  ring

lemma low_second (a : Limb) :
    (signal Yv 0 0 Xv a).2 = C (seed a) * (signal Yv 0 0 Xv a).1 := by
  cases a <;> simp [signal,seed,Xv]

theorem low_first (a : Limb) : (signal Yv 0 0 Xv a).1 = spectrum a.packets := by
  induction a with
  | tip => simp [signal,packets,spectrum]
  | fork k a b ih ig =>
    have e : spectrum (fork k a b).packets =
        (Yv-C (label (a.direct + b.direct))) * (spectrum a.packets * spectrum b.packets) := by
      simp [packets,spectrum,Yv]
    rw [e,label_fork]
    simp only [signal,first,low_second,ih,ig,map_add,map_sub,map_neg,map_mul,Xv]
    ring

theorem low_reading (a b : Limb) :
    reading Yv 0 0 Xv a b = spectrum (a.packets + b.packets) := by
  simp [reading,low_first,spectrum]

/-- Recover all multisets of pendant path lengths, with one multiset per branching
vertex. No upper bound on the total number of branching vertices is used. -/
theorem Comparison.packets {a b c d : Limb} (h : Comparison a b c d) :
    a.packets + b.packets = c.packets + d.packets := by
  have hq : Xv ≠ 0 := C_ne_zero.mpr X_ne_zero
  have hu : 1-Xv ≠ 0 := by
    intro e
    have z := congrArg (eval 0) e
    have r := congrArg (eval 0) z
    simp [Xv,u] at r
  have hx : 1+Xv*Yv ≠ 0 := by
    intro e
    have r := congrArg (eval 0) e
    simp [Yv] at r
  apply spectrum_injective
  rw [← low_reading,← low_reading]
  exact h.specialize Yv 0 0 Xv hq hu hx

end Limb
end LeafSplit
end

/- GleamBinary -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

variable {R : Type} [CommRing R]

namespace Cubic
open TwigTree Finset SimpleGraph

/-- Each field counts the degree-two vertices on the corresponding arm. -/
structure Bundle where
  i : ℕ
  j : ℕ

def Bundle.raw (u : Bundle) : Block := u.i ::ₘ u.j ::ₘ 0
def Bundle.legs (u : Bundle) : Block := (u.i+1) ::ₘ (u.j+1) ::ₘ 0
def Bundle.branch (u : Bundle) (k : ℕ) : Limb := .fork k (.tip u.i) (.tip u.j)

structure Code where
  a : Bundle
  b : Bundle
  z : Bundle
  h : ℕ
  p : ℕ
  q : ℕ
  r : ℕ
  s : ℕ

def Code.left (x : Code) : Limb :=
  .fork 0 (.fork x.r (.tip x.h) (x.z.branch x.s)) (x.a.branch x.p)
def Code.right (x : Code) := x.b.branch x.q

structure Decoded (x : Plan) (u : Code) : Prop where
  a : x.A.L=u.a.legs
  b : x.B.L=u.b.legs
  z : x.E.L=u.z.legs
  h : x.D.L=(u.h+1) ::ₘ 0
  p : x.p=u.p+1
  q : x.q=u.q+1
  r : x.r=u.r+1
  s : x.s=u.s+1

variable {n : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan}
variable {v w : Fin n} {A B D : Finset (Fin n)} {L : Block} {k i : ℕ}

lemma stick (f : Stick G A v k) : Limb.Draw G A v (.tip (k-1)) := by
  induction f with
  | one => exact .leaf _
  | step d h ih =>
    have a := d.pos
    have z := Limb.Draw.up ih h
    simp only [Limb.delay,Nat.sub_add_cancel a] at z
    simpa using z

lemma empty (f : Spider G v A L) (z : L.card=0) : A={v} := by
  cases f with
  | one => rfl
  | add => simp at z

lemma single (f : Spider G v A L) (z : L.card=1) :
    ∃ h B w, L=(h+1) ::ₘ 0 ∧ A={v}∪B ∧ Limb.Draw G B w (.tip h) ∧ Join G {v} B v w := by
  cases f with
  | one => simp at z
  | @add T B u M i m d e =>
    rw [Multiset.card_cons] at z
    have h := empty m (by omega)
    subst T
    refine ⟨i-1,B,u,?_,rfl,stick d,e⟩
    rw [Nat.sub_add_cancel d.pos,Multiset.card_eq_zero.mp (by omega : M.card=0)]

lemma two (f : Spider G v A L) (z : L.card=2) :
    ∃ a : Bundle, L=a.legs ∧ Limb.Draw G A v (a.branch 0) := by
  cases f with
  | one => simp at z
  | @add T B u M j m d e =>
    rw [Multiset.card_cons] at z
    obtain ⟨i,B,u,l,rfl,g,q⟩ := single m (by omega)
    refine ⟨⟨i,j-1⟩,?_,.branch g (stick d) q e⟩
    have h := d.pos
    simp only [Bundle.legs,l,Nat.sub_add_cancel h]
    rw [Multiset.cons_swap]

lemma extend {l m : Limb} (a : Span G A v B w D k)
    (f : Limb.Draw G B w (.fork i l m)) :
    ∃ T u, D=A∪T ∧ Limb.Draw G T u (.fork (i+k) l m) ∧ Join G A T v u := by
  induction a generalizing i with
  | direct g => exact ⟨_,_,rfl,f,g⟩
  | step h _ ih =>
    have j := ih (i:=i+1) (.up f h)
    simpa only [Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using j

lemma limb (f : Lens.Draw G A v (.fan L)) (z : L.card=2) :
    ∃ a : Bundle, L=a.legs ∧ Limb.Draw G A v (a.branch 0) := by
  cases f with
  | fan h => exact two h z

lemma decode (g : x.Fits .fork) (z : Fork.Stub x) (c : x.C.w=1)
    (f : Lens.Draw G univ v (x.pack .fork).tree) :
    ∃ u : Code, Decoded x u ∧ Limb.CutAt G u.left u.right v := by
  have a : x.A.L.card=2 := by change x.A.m=2; rw [g.fst,z.a]
  have b : x.B.L.card=2 := by change x.B.m=2; rw [g.mid.1,z.b]
  have e : x.E.L.card=2 := by change x.E.m=2; rw [g.last,z.e]
  have d : x.D.L.card=1 := by change x.D.m=1; rw [g.mid.2.2,z.d]
  have y : x.C.L.card=0 := by change x.C.m=0; have := g.mid.2.1; omega
  simp only [Plan.pack,Five.tree] at f
  cases f with
  | link l B _ q =>
    obtain ⟨u,m,G⟩ := limb B b
    obtain ⟨Q,w,hQ,T,J⟩ := extend q G
    cases l with
    | link l A _ p =>
      obtain ⟨t,n,H⟩ := limb A a
      obtain ⟨P,w',hP,U,K⟩ := extend p H
      cases l with
      | link C l _ r =>
        cases C with
        | fan f =>
          cases l with
          | link D E _ s =>
            cases D with
            | fan b =>
              obtain ⟨o,j,V⟩ := limb E e
              obtain ⟨S,w'',hS,X,Y⟩ := extend s V
              obtain ⟨i,I,jj,d0,d1,d2,d3⟩ := single b d
              subst_vars
              have W := Limb.Draw.branch d2 X d3 Y
              obtain ⟨R'',vv,hR,ds,gR⟩ := extend r W
              have Z := empty f y
              subst_vars
              simp only [Nat.zero_add] at T U ds
              refine ⟨⟨t,u,o,i,x.p-1,x.q-1,x.r-1,x.s-1⟩,?_,?_,?_,?_⟩
              · exact ⟨n,m,j,d0,(Nat.sub_add_cancel x.hp).symm,(Nat.sub_add_cancel x.hq).symm,
                  (Nat.sub_add_cancel x.hr).symm,(Nat.sub_add_cancel x.hs).symm⟩
              · trivial
              · trivial
              exact ⟨_,_,_,hQ,Limb.Draw.branch ds U gR K,T,J⟩

theorem encode (t : Contest G H .fork .fork x y)
    (a : Fork.Stub x) (b : Fork.Stub y) (c : x.C.w=1) (d : y.C.w=1) :
    ∃ u z : Code, Decoded x u ∧ Decoded y z ∧
      Limb.Comparison u.left u.right z.left z.right := by
  obtain ⟨v,f⟩ := t.seen.left.1
  obtain ⟨w,g⟩ := t.seen.right.1
  obtain ⟨u,h,k⟩ := decode t.row a c f
  obtain ⟨z,i,l⟩ := decode t.col b d g
  exact ⟨u,z,h,i,rfl,_,G,H,v,w,t.seen.tree,t.seen.tree',t.seen.same,k,l⟩

end Cubic

end LeafSplit.Atlas.Gleam
end

/- GleamPulse -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

variable {R : Type} [CommRing R]

namespace Cubic

def Bundle.mask (u : Bundle) (q : R) := (1-q*q^u.i)*(1-q*q^u.j)
def Bundle.color (u : Bundle) (q : R) := q^u.i*q^u.j

def Code.band (x : Code) (q d : R) :=
  let A := d-x.a.mask q
  let B := d-x.b.mask q
  let E := d-x.z.mask q
  let H := 1-q*q^x.h
  (d-H)*E*(A*q^x.q*x.b.color q + B*q^x.p*x.a.color q) +
    (d-1)*H*q^x.s*x.z.color q*A*B

def Code.delta (x : Code) (q t : R) :=
  (Limb.reading (C t) (C 1) X (C q) x.left x.right).coeff 1 -
  (Limb.reading (C t) (C 0) X (C q) x.left x.right).coeff 1

def Bundle.axis (u : Bundle) (q t : R) :=
  t+q^u.j+q^u.i-q*q^u.i*q^u.j

set_option maxHeartbeats 2100000 in
lemma delta_eq (x : Code) (q t : R) :
    x.delta q t =
      (t+q^x.h)*x.z.axis q t*
        (x.a.axis q t*q^x.q*x.b.color q + x.b.axis q t*q^x.p*x.a.color q) +
      t*(1-q*q^x.h)*q^x.s*x.z.color q*x.a.axis q t*x.b.axis q t := by
  simp only [Code.delta,Code.left,Code.right,Bundle.branch,Limb.reading,
    Limb.tail,Limb.signal,Limb.first,Limb.second,← map_pow,mul_coeff_one,mul_coeff_zero,
    coeff_add,coeff_sub,coeff_X,coeff_C,coeff_one,ite_true,
    show (1:ℕ)≠0 by decide,ite_false,zero_mul,mul_zero,add_zero,zero_add,
    sub_zero,one_mul,mul_one,Bundle.axis,Bundle.color]
  ring

lemma axis_eq (u : Bundle) (q t : R) : 1+q*t-u.mask q=q*u.axis q t := by
  unfold Bundle.mask Bundle.axis
  ring

lemma band_delta (x : Code) (q t : R) : x.band q (1+q*t) = q^3*x.delta q t := by
  rw [Code.band,axis_eq,axis_eq,axis_eq,delta_eq]
  ring

variable {x y : Code}

lemma compare [IsDomain R] (h : Limb.Comparison x.left x.right y.left y.right)
    (q t : R) (g : q≠0) (u : 1-q≠0) (e : 1+q*t≠0) :
    x.band q (1+q*t) = y.band q (1+q*t) := by
  have p (a : R) := h.specialize (C t) (C a) X (C q) (C_ne_zero.mpr g)
    (by simpa only [map_one,map_sub] using C_ne_zero.mpr u)
    (by simpa only [map_one,map_add,map_mul] using C_ne_zero.mpr e)
  rw [band_delta,band_delta,Code.delta,Code.delta,p,p]

theorem compare_at {K : Type} [Field K]
    (h : Limb.Comparison x.left x.right y.left y.right)
    (q d : K) (g : q≠0) (u : 1-q≠0) (e : d≠0) :
    x.band q d = y.band q d := by
  have i : 1+q*((d-1)/q)=d := by field_simp; ring
  have j := compare h q ((d-1)/q) g u (i.symm ▸ e)
  rwa [i] at j

lemma Bundle.raw_eq (u : Bundle) : u.raw.map Nat.succ = u.legs := by
  simp [Bundle.raw,Bundle.legs]

lemma packets (x : Code) :
    x.left.packets + x.right.packets =
      (0 : Block) ::ₘ (x.h ::ₘ 0) ::ₘ x.a.raw ::ₘ x.b.raw ::ₘ x.z.raw ::ₘ 0 := by
  simp only [Code.left,Code.right,Bundle.branch,Limb.packets,Limb.direct,
    Bundle.raw,Multiset.cons_add,Multiset.zero_add,← Multiset.cons_zero,
    Multiset.cons_swap]

lemma short_packets (h : Limb.Comparison x.left x.right y.left y.right) (a : x.h=y.h) :
    x.a.raw ::ₘ x.b.raw ::ₘ x.z.raw ::ₘ 0 = y.a.raw ::ₘ y.b.raw ::ₘ y.z.raw ::ₘ 0 := by
  have p := h.packets
  rw [packets,packets,a] at p
  exact Counts.takeOut (Counts.takeOut p)

lemma mask_eq {a b : Bundle} (q : R) (p : a.raw=b.raw) : a.mask q=b.mask q := by
  rcases Counts.twin p with ⟨i,j⟩|⟨i,j⟩
  · rw [Bundle.mask,Bundle.mask,i,j]
  rw [Bundle.mask,Bundle.mask,i,j,mul_comm]

end Cubic

end LeafSplit.Atlas.Gleam
end

/- GleamRoot -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

variable {R : Type} [CommRing R]

namespace Cubic
open Probe Jet

variable {u v : Bundle} {a b j : ℕ}

lemma Bundle.good (u : Bundle) : TwigTree.good u.legs :=
  pair_good (by omega) (by omega)

lemma mask_level (u : Bundle) : u.mask U = Spin.level U u.legs := by
  simp only [Bundle.mask,Bundle.legs,Spin.level,Multiset.map_cons,Multiset.map_zero,
    Multiset.prod_cons,Multiset.prod_zero,pow_succ',mul_one]

lemma mask_ne (u : Bundle) : u.mask U≠0 := by
  rw [mask_level]
  exact (Tip.level u.good).atOne

lemma mask_raw (e : u.mask U=v.mask U) : u.raw=v.raw := by
  rw [mask_level,mask_level] at e
  have h := level_injective u.good v.good e
  rw [← u.raw_eq,← v.raw_eq] at h
  exact Multiset.map_injective Nat.succ_injective h

lemma color_eq (e : u.raw=v.raw) : u.color U=v.color U := by
  rcases Counts.twin e with ⟨i,j⟩|⟨i,j⟩
  · rw [Bundle.color,Bundle.color,i,j]
  rw [Bundle.color,Bundle.color,i,j,mul_comm]

lemma color_ne (u : Bundle) : u.color U≠0 :=
  mul_ne_zero (pow_ne_zero _ pin_ne) (pow_ne_zero _ pin_ne)

def tab (a b : ℕ) := U^a + U^b - U^a*U^b

lemma tab_lead (a : ℕ) (h : a≤b) (g : 0< b) :
    ∃ c : ℚ, 0< c ∧ Tip (tab a b) a c := by
  have u := Tip.degree (K:=ℚ) a
  have v := Tip.degree (K:=ℚ) b
  have m := (u.times v).down (show (a:ℤ)<(a:ℤ)+b by omega)
  rcases h.eq_or_lt with i|i
  · subst b
    exact ⟨1+1-0,by norm_num,(u.plus u).minus m⟩
  exact ⟨1+0-0,by norm_num,(u.plus (v.down (by omega))).minus m⟩

lemma tip_compare {a b : ℚ} {p q : Base} {i j : ℤ}
    (m : Tip p i a) (n : Tip q j b) (ha : a≠0) (hb : b≠0) (e : p=q) :
    i=j ∧ a=b := by
  subst q
  have f := m.index n ha hb
  subst j
  exact ⟨rfl,m.unique n⟩

lemma different (h : a≤b) (g : 0< a) (z : 0< j) (p s : ℕ) :
    U^p * (tab a b-U^j) ≠ U^s * (1-U^j) * tab a b := by
  obtain ⟨c,k,m⟩ := tab_lead a h (by omega)
  intro e
  have M := Tip.degree (K:=ℚ) p
  have N := Tip.degree (K:=ℚ) s
  have T := Tip.degree (K:=ℚ) j
  have r := (N.mul (Tip.small z)).times m
  rw [one_mul,one_mul] at r
  rcases lt_trichotomy a j with l|l|l
  · have t := M.times (m.minus (T.down (by omega)))
    rw [one_mul,sub_zero] at t
    have d := (tip_compare t r k.ne' k.ne' e).1
    have ps : p=s := by omega
    subst p
    have u : U^j*(tab a b-1)=0 := by
      apply mul_left_cancel₀ (pow_ne_zero s (show U≠0 from pin_ne))
      linear_combination e
    have v := (mul_eq_zero.mp u).resolve_left (pow_ne_zero _ pin_ne)
    have f := m.down (show (0:ℤ)<a by omega)
    rw [sub_eq_zero.mp v] at f
    exact zero_ne_one (f.unique Tip.one)
  · subst j
    have o : tab a b-U^a=U^b*(1-U^a) := by unfold tab; ring
    rw [o,← mul_assoc,mul_right_comm (U^s)] at e
    have e := mul_right_cancel₀ (pin_free a g) e
    have t := M.times (Tip.degree b)
    have f := N.times m
    rw [one_mul] at t f
    have d := (tip_compare t f one_ne_zero k.ne' e).1
    rw [← pow_add,show p+b=s+a by omega,pow_add] at e
    have u := mul_left_cancel₀ (pow_ne_zero s (show U≠0 from pin_ne)) e
    exact (mul_ne_zero (pow_ne_zero _ pin_ne) (pin_free a g))
      (o.symm.trans (sub_eq_zero.mpr u.symm))
  have t := M.times ((m.down (show (j:ℤ)<a by omega)).minus T)
  rw [one_mul,zero_sub] at t
  have d := (tip_compare t r (by norm_num) k.ne' e).2
  linarith

lemma tab_eq (u : Bundle) : u.mask U=1-tab (u.i+1) (u.j+1) := by
  simp only [Bundle.mask,tab,pow_succ']
  ring

lemma mask_elbow (u : Bundle) (h : ℕ) : u.mask U≠1-U*U^h := by
  rw [mask_level]
  intro e
  have v := level_injective u.good (singleton (show 0< h+1 by omega))
    (by simpa only [Spin.level,Multiset.map_cons,Multiset.map_zero,Multiset.prod_cons,
      Multiset.prod_zero,pow_succ',mul_one] using e)
  have z := congrArg Multiset.card v
  simp [Bundle.legs] at z

lemma no_move (u : Bundle) (h p s : ℕ) :
    U^p * (u.mask U-(1-U*U^h)) ≠ U^s * (1-U*U^h) * (u.mask U-1) := by
  intro e
  rw [tab_eq,← pow_succ'] at e
  have y : U^p * (tab (u.i+1) (u.j+1)-U^(h+1)) =
      U^s * (1-U^(h+1)) * tab (u.i+1) (u.j+1) := by linear_combination -e
  rcases le_total u.i u.j with i|i
  · exact different (by omega) (by omega) (by omega) p s y
  rw [show tab (u.i+1) (u.j+1)=tab (u.j+1) (u.i+1) by unfold tab; ring] at y
  exact different (by omega) (by omega) (by omega) p s y

end Cubic

end LeafSplit.Atlas.Gleam
end
