import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part20

/- SoftRay -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

namespace Sun

variable {L M T P Q : Rays} {w : ℕ}

open Coin

open Gleam.Probe

variable {i j : ℕ} {a b : Ray}


namespace Ice

variable {z z' v : Base} {r : ℤ} {c : ℚ}


lemma rise {q : Tube K} (h : Tip q r 0) : ∃ c, Tip q (r+1) c := by
  obtain ⟨f,hf,h⟩ := h
  obtain ⟨u,p⟩ := PowerSeries.X_dvd_iff.mpr hf
  refine ⟨_,u,rfl,?_⟩
  rw [h,p,map_mul,zpow_add₀ pin_ne,zpow_one,pin,mul_assoc]

lemma tone_sway (g : 0 < i) (k : 0 < w) (h : Sway r z z' 1 c) :
    Sway r (shade ((U^w)^i) (dust i z)) (shade ((U^w)^i) (dust i z')) 1 0 := by
  have e : Sway r (dust i z) (dust i z') 0 0 := h.unit_inv.strict (Tip.raised g)
  have t : Tip ((U^w)^i) 0 0 := by rw [← pow_mul]; exact Tip.raised (Nat.mul_pos k g)
  exact e.flip.quotient (show Sway r (1-(U^w)^i*dust i z) (1-(U^w)^i*dust i z') 1 0 from
    (show Sway r ((U^w)^i*dust i z) ((U^w)^i*dust i z') 0 0 from
      by simpa only [zero_mul] using e.tie t).flip)

lemma ray_sway (g : 0 < i) (k : 0 < w) (h : Sway r z z' 1 c) (m : 0 < j) :
    Sway r ((glass i w z).ray j) ((glass i w z').ray j) 1 0 := by
  have v := tone_sway g k h
  have t : Tip ((U^w)^j) 0 0 := by rw [← pow_mul]; exact Tip.raised (Nat.mul_pos k m)
  have u : Tip ((U^w)^i) 0 0 := by rw [← pow_mul]; exact Tip.raised (Nat.mul_pos k g)
  have a := v.strict t
  rw [mul_comm ((U^w)^j),mul_comm ((U^w)^j)] at a
  have b := (v.strict u).times (Sway.fixed t)
  simp only [zero_mul,add_zero] at b
  have l := b.flip.unit_inv
  rw [neg_zero] at l
  exact l.fixed_mul a.flip

lemma dye_sway (g : 0 < i) (k : 0 < w) (h : Sway r z z' 1 c)
    {D : Block} (p : TwigTree.good D) :
    Sway r ((glass i w z).dye D) ((glass i w z').dye D) 1 0 := by
  induction D using Multiset.induction_on with
  | empty => simp only [Paint.dye,Multiset.map_zero,Multiset.prod_zero]; exact Sway.one
  | cons j D ih =>
    simp only [Paint.dye,Multiset.map_cons,Multiset.prod_cons]
    exact (ray_sway g k h (p j (by simp))).fixed_mul (ih (good_rest p))

lemma shift (g : 0 < i) (k : 0 < w) (h : Sway r z z' 1 c) (m : a.w = w) :
    Sway r (piece (glass i w z) a) (piece (glass i w z') a) 0 (-((w:ℚ)*c)) := by
  rw [face a m,face a m]
  have e := Sway.fixed (i:=r) (border_zero g k h.front a.pos)
  have b := Sway.one.minus ((h.unit_pow w).times ((dye_sway g k h a.s.good).fixed_mul e))
  simp only [mul_assoc,one_mul,mul_one,zero_add,sub_self,zero_sub] at b ⊢
  exact b

end Ice

end Sun

end Atlas
end LeafSplit
end

/- Tweak -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

namespace Sun

variable {L M T P Q : Rays} {w : ℕ}

open Coin

open Gleam.Probe

variable {i j : ℕ} {a b : Ray}


namespace Ice

variable {z z' v : Base} {r : ℤ} {c : ℚ}


def tweak (z : Base) (m : ℕ) (c : ℚ) : Base := z+U^m*Jet.dot c

lemma tweak_step (f : Tip z 0 1) {m : ℕ} (h : 0 < m) (c : ℚ) :
    Sway (m:ℤ) (tweak z m c) z 1 c := by
  have e : Tip (U^m*Jet.dot c) (m:ℤ) c :=
    by simpa only [one_mul] using (Tip.degree m).mul (Tip.along c)
  refine ⟨f.plus_right e (by omega),f,?_⟩
  rw [tweak,add_sub_cancel_left]
  exact e

lemma constant_piece (g : 0 < i) (k : 0 < w) (f : Tip z 0 1) (p : a.w = w) :
    Tip (piece (glass i w z) a) 0 0 := (shift g k (Sway.fixed (i:=0) f) p).front

lemma vanish (g : 0 < i) (k : 0 < w) (p : a.w = w) (m : ℕ) :
    ∃ z, Tip z 0 1 ∧ Tip (piece (glass i w z) a) (m:ℤ) 0 := by
  induction m with
  | zero => exact ⟨1,Tip.one,by rw [Nat.cast_zero]; exact constant_piece g k Tip.one p⟩
  | succ m ih =>
    obtain ⟨z,f,t⟩ := ih
    obtain ⟨c,q⟩ := rise t
    rw [← Nat.cast_succ] at q
    have e := tweak_step f (Nat.succ_pos m) (c/w)
    refine ⟨_,e.front,?_⟩
    have j := (shift g k e p).diff.plus q
    rw [sub_add_cancel,mul_div_cancel₀ _ (by exact_mod_cast k.ne' : (w:ℚ) ≠ 0),neg_add_cancel] at j
    exact j

end Ice

end Sun

end Atlas
end LeafSplit
end

/- Powder -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

namespace Sun

variable {L M T P Q : Rays} {w : ℕ}

open Coin

open Gleam.Probe

variable {i j : ℕ} {a b : Ray}


namespace Ice

variable {z z' v : Base} {r : ℤ} {c : ℚ}


lemma same_order (g : 0 < i) (k : 0 < w) (f : Tip z 0 1)
    (e : piece (glass i w z) a = 0) : a.w = w := by
  rw [piece,activity,road,Multiset.map_cons,Multiset.map_zero,Multiset.prod_cons,
    Multiset.prod_zero,mul_one,neg_mul,neg_mul,neg_mul,← sub_eq_add_neg,sub_eq_zero] at e
  change 1 = (U^w)^i * ((dust i z)⁻¹)^a.w * (glass i w z).dye a.s.L *
    (glass i w z).boundary a.g at e
  have r : Tip ((U^w)^i) ((w*i:ℕ):ℤ) 1 := by rw [← pow_mul]; exact Tip.degree _
  have d : Tip ((dust i z)^a.w) ((i*a.w:ℕ):ℤ) 1 := by
    rw [dust,mul_pow,← pow_mul]
    simpa only [one_pow,mul_one] using (Tip.degree (i*a.w)).mul (f.unit_inv.pow a.w)
  have p := ((r.times (d.inv one_ne_zero)).mul (dye_zero g k f a.s)).mul (border_zero g k f a.pos)
  rw [← inv_pow,inv_one,mul_one,mul_one,mul_one,← e] at p
  have l := p.index Tip.one one_ne_zero one_ne_zero
  apply Nat.eq_of_mul_eq_mul_left g
  rw [Nat.mul_comm i w]
  omega

lemma avoid (g : 0 < i) (k : 0 < w) (p : a.w = w) (b : Ray) (m : ℕ) :
    ∃ z, Tip z 0 1 ∧ Tip (piece (glass i w z) a) (m:ℤ) 0 ∧ piece (glass i w z) b ≠ 0 := by
  obtain ⟨z,f,t⟩ := vanish g k p m
  by_cases e : piece (glass i w z) b = 0
  · have q := same_order g k f e
    have j := tweak_step f (Nat.succ_pos m) 1
    refine ⟨_,j.front,?_,?_⟩
    · have l := ((shift g k j p).diff.down (by omega : (m:ℤ)<((m+1:ℕ):ℤ))).plus t
      rwa [sub_add_cancel,zero_add] at l
    have r := (shift g k j q).diff
    rw [e,sub_zero,mul_one] at r
    exact r.ne (neg_ne_zero.mpr (by exact_mod_cast k.ne'))
  exact ⟨z,f,t,e⟩

lemma exclude (g : 0 < i) (k : 0 < w) (p : a.w = w) (h : T.card ≤ 1) (m : ℕ) :
    ∃ z, Tip z 0 1 ∧ Tip (piece (glass i w z) a) (m:ℤ) 0 ∧ petals (glass i w z) T ≠ 0 := by
  rcases Nat.eq_zero_or_pos T.card with e|e
  · obtain ⟨z,f,t⟩ := vanish g k p m
    exact ⟨z,f,t,by simp [Multiset.card_eq_zero.mp e,petals]⟩
  obtain ⟨b,r⟩ := Multiset.card_eq_one.mp (by omega : T.card = 1)
  obtain ⟨z,f,t,u⟩ := avoid g k p b m
  exact ⟨z,f,t,by simpa [r,petals] using u⟩

end Ice

end Sun

end Atlas
end LeafSplit
end

/- Rime -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

namespace Sun

variable {L M T P Q : Rays} {w : ℕ}

open Coin

open Gleam.Probe

variable {i j : ℕ} {a b : Ray}


namespace Ice

variable {z z' v : Base} {r : ℤ} {c : ℚ}


lemma evade (g : 0 < i) (k : 0 < w) (p : a.w = w)
    (l : ∀ b ∈ M, b.w = w ∧ a.g = b.g ∧ a.L ≠ b.L) :
    ∃ d : ℕ, ∃ c : ℚ, c ≠ 0 ∧ ∀ m : ℕ, d < m → ∀ z : Base, Tip z 0 1 →
      Tip (piece (glass i w z) a) (m:ℤ) 0 → Tip (petals (glass i w z) M) (d:ℤ) c := by
  induction M using Multiset.induction_on with
  | empty =>
    refine ⟨0,1,one_ne_zero,?_⟩
    intro m f z t e
    simp only [petals,Multiset.map_zero,Multiset.prod_zero,Nat.cast_zero]
    exact Tip.one
  | cons b M ih =>
    obtain ⟨u,r,y⟩ := l b (by simp)
    obtain ⟨d,c,s,h⟩ := shiver g k p u r y
    obtain ⟨j,q,o,x⟩ := ih (fun b e => l _ (Multiset.mem_cons_of_mem e))
    refine ⟨d+j,c*q,mul_ne_zero s o,?_⟩
    intro m f z t e
    have v := (h z t).plus_right e (by omega)
    rw [sub_add_cancel] at v
    rw [petals_cons,Nat.cast_add]
    exact v.times (x m (by omega) z t e)

lemma normal (g : 0 < i) (k : 0 < w) (f : Tip z 0 1) (h : uniform w L) :
    ∃ c, Tip (petals (glass i w z) L) 0 c := by
  induction L using Multiset.induction_on with
  | empty =>
    simp only [petals,Multiset.map_zero,Multiset.prod_zero]
    exact ⟨1,Tip.one⟩
  | cons a L ih =>
    obtain ⟨_,p⟩ := ih (fun b e => h _ (Multiset.mem_cons_of_mem e))
    rw [petals_cons]
    exact ⟨_,(constant_piece g k f (h a (by simp))).mul p⟩

lemma bury (g : 0 < i) (k : 0 < w) (f : Tip z 0 1) (h : uniform w L)
    (m : a ∈ L) (p : Tip (piece (glass i w z) a) r 0) :
    Tip (petals (glass i w z) L) r 0 := by
  obtain ⟨D,rfl⟩ := Multiset.exists_cons_of_mem m
  obtain ⟨c,l⟩ := normal g k f (L:=D) (fun b e => h _ (Multiset.mem_cons_of_mem e))
  rw [petals_cons]
  simpa only [zero_mul] using p.mul l

lemma separate (g : 0 < i) (k : 0 < w) (v : Feud w L M) (l : linked i L)
    (m : linked i M) (e : a ∈ L) (h : T.card ≤ 1) :
    ∃ z : Base, Tip z 0 1 ∧ petals (glass i w z) L * petals (glass i w z) T ≠
      petals (glass i w z) M * petals (glass i w z) T := by
  have u (b : Ray) (q : b ∈ M) : b.w = w ∧ a.g = b.g ∧ a.L ≠ b.L := by
    have r := (l a e).trans (m b q).symm
    exact ⟨v.r _ q,r,v.distinct e q r⟩
  obtain ⟨d,c,s,t⟩ := evade g k (v.l _ e) u
  obtain ⟨z,f,p,o⟩ := exclude g k (v.l _ e) h (d+1)
  refine ⟨z,f,?_⟩
  intro E
  have y := (bury g k f v.l e p).down (by omega : (d:ℤ)<((d+1:ℕ):ℤ))
  rw [mul_right_cancel₀ o E] at y
  exact s ((t _ (by omega) z f p).unique y)

end Ice

end Sun

end Atlas
end LeafSplit
end

/- Hail -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

namespace Sun

variable {L M T P Q : Rays} {w : ℕ}

open Coin

open Gleam.Probe

variable {i j : ℕ} {a b : Ray}


namespace Ice


def storm (i : ℕ) := freeze V (pin Base) i
def volume (L : Rays) := (L.map Ray.w).sum
def trace (i : ℕ) (L : Rays) :=
  (-(U^i))^L.card * road (rail U i) (wreath L) * road (rail U i) (L.map Ray.g)

lemma hard : Frost V (pin Base) U :=
  ⟨Tip.along _,(pin_tip Base).down (by decide),pin_free,
    by rw [← map_zero Jet.dot]; exact dot_injective.ne pin_ne,pin_ne⟩

lemma storm_tip (i : ℕ) (s : Site) {I : Block} (e : TwigTree.good I) :
    Tip (activity (storm i) s I) (-(s.w:ℤ))
      (-(U^i)*road (rail U i) s.L*road (rail U i) I) := by
  have v := (Tip.empty 0).minus (hard.a.pow i)
  have q := (Tip.degree (K:=Base) s.w).inv one_ne_zero
  rw [zero_sub,zero_sub] at v
  rw [inv_one,← inv_pow] at q
  have a := (((v.twist q).mul (hard.dye_at i s.good)).mul (hard.all_boundary i e))
  rw [mul_one] at a
  exact a

lemma piece_tip (i : ℕ) (a : Ray) :
    Tip (piece (storm i) a) (-(a.w:ℤ))
      (-(U^i)*road (rail U i) a.L*rail U i a.g) := by
  have r := storm_tip i a.s (Gleam.Probe.singleton a.pos)
  have g := a.s.pos
  simpa only [piece,Ray.w,Ray.L,road,Multiset.map_cons,Multiset.map_zero,
    Multiset.prod_cons,Multiset.prod_zero,mul_one] using
    Tip.one.plus_left r (by omega)

lemma road_sum (f : ℕ → K) (I J : Block) :
    road f (I+J) = road f I * road f J := by
  simp only [road,Multiset.map_add,Multiset.prod_add]

lemma petals_tip (i : ℕ) (L : Rays) :
    Tip (petals (storm i) L) (-(volume L:ℤ)) (trace i L) := by
  induction L using Multiset.induction_on with
  | empty =>
    simpa [petals,volume,trace,wreath,road] using (Tip.one (K:=Base))
  | cons a L ih =>
    have r := (piece_tip i a).times ih
    rw [petals_cons]
    have v : volume (a ::ₘ L) = a.w+volume L := by simp [volume]
    rw [v,Nat.cast_add,neg_add]
    convert r using 1
    simp only [trace,wreath,Multiset.card_cons,Multiset.map_cons,Multiset.sum_cons,
      pow_succ,road_sum]
    unfold road
    rw [Multiset.map_cons,Multiset.prod_cons]
    ring

lemma trace_read {i : ℕ} (p : 0 < i) (c : L.card = M.card) (g : L.map Ray.g = M.map Ray.g)
    (s : TwigTree.good (wreath L)) (t : TwigTree.good (wreath M))
    (h : trace i L = trace i M) : wreath L = wreath M := by
  rw [trace,trace,c,g] at h
  have z := mul_left_cancel₀ (pow_ne_zero M.card (neg_ne_zero.mpr (pow_ne_zero i pin_ne)))
    (mul_right_cancel₀ (Ice.road_ne pin_free i (gaps_good M)) h)
  rw [rails,rails] at z
  exact ratio_injective t s Tip.one (.raised p) one_ne_zero z

end Ice

end Sun

end Atlas
end LeafSplit
end

/- Blizzard -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

namespace Sun

variable {L M T P Q : Rays} {w : ℕ}

open Coin

open Gleam.Probe

variable {i j : ℕ} {a b : Ray}


namespace Ice


lemma weighted (x : Plan) : volume (rays x) = x.A.w+x.B.w+x.D.w+x.E.w := by
  simp [volume,rays_unfold,Ray.w,add_assoc]

lemma centered (t : Contest G H .star .star x y) (c : x.C.w = y.C.w) :
    volume (rays x) = volume (rays y) := by rw [volume,volume,keys t c]

lemma wreath_valid (L : Rays) : TwigTree.good (wreath L) := by
  induction L using Multiset.induction_on with
  | empty => simp [wreath,TwigTree.good]
  | cons a L ih =>
    simp only [wreath,Multiset.map_cons,Multiset.sum_cons] at ih ⊢
    exact (good_plus _ _).mpr ⟨a.s.good,ih⟩

lemma storm_center (t : Contest G H .star .star x y) (c : x.C.w = y.C.w)
    (u : 0 < i) (h : x.C.w < volume (rays x))
    (e : petals (storm i) (rays x) + activity (storm i) x.C x.gaps =
      petals (storm i) (rays y) + activity (storm i) y.C y.gaps) : x.C = y.C := by
  have v := centered t c
  have p := (petals_tip i (rays x)).plus_right (storm_tip i x.C (every_road x)) (by omega)
  have q := (petals_tip i (rays y)).plus_right (storm_tip i y.C (every_road y)) (by omega)
  rw [e,v] at p
  have l := trace_read (L:=rays x) (M:=rays y) u (by rw [card_rays,card_rays]) (by rw [gaps_eq,gaps_eq,t.gaps])
    (wreath_valid _) (wreath_valid _) (p.unique q)
  have z := all_arms t
  rw [l] at z
  exact Site.eq c (add_left_cancel z)

lemma storm_read (t : Contest G H .star .star x y) (c : x.C.w = y.C.w)
    (v : rays x=L+(a ::ₘ 0)) (e : rays y=M+(b ::ₘ 0))
    (l : linked i L) (m : linked i M)
    (r : a.w=b.w) (s : a.g=b.g) (f : x.C.L+a.L=y.C.L+b.L)
    {p : Paint K} (z : tie p i=0) (h : score p x .star = score p y .star) :
    petals p (rays x) + activity p x.C x.gaps =
    petals p (rays y) + activity p y.C y.gaps := by
  rw [score_eq x v z l,score_eq y e z m] at h
  have g := merge (s:=x.C) (t:=a.s) (r:=y.C) (z:=b.s) p x.gaps (b.g ::ₘ 0)
    (congrArg₂ Nat.add c r) f
  simp only [flare,Multiset.map_cons,Multiset.map_zero,Multiset.prod_cons,
    Multiset.prod_zero,mul_one,s,← t.gaps] at h ⊢
  linear_combination h - tie p b.g*g

theorem extra (t : Contest G H .star .star x y) (c : x.C.w = y.C.w)
    (v : rays x=L+(a ::ₘ 0)) (e : rays y=M+(b ::ₘ 0))
    (l : linked i L) (m : linked i M)
    (r : a.w=b.w) (s : a.g=b.g) (f : x.C.L+a.L=y.C.L+b.L)
    (g : 0 < i) (h : x.C.w < volume (rays x)) : x.C = y.C := by
  apply storm_center t c g h
  exact storm_read t c v e l m r s f (off V (pin Base) i) (register t (hard.law g) hard.free)

end Ice

end Sun

end Atlas
end LeafSplit
end

/- Shadow -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

namespace Sun

variable {L M T P Q : Rays} {w : ℕ}

open Coin

open Gleam.Probe

variable {i j : ℕ} {a b : Ray}

variable {I J : Block} {s t : Site}


structure Shadow (s t : Site) (L M : Rays) (I : Block) : Prop where
  diff : s.L ≠ t.L
  good : TwigTree.good I
  left : L.map Ray.g ≤ I
  right : M.map Ray.g ≤ I
  read : ∀ i ∈ I, fullRead s I L i = fullRead t I M i

namespace Shadow
variable (z : Shadow s t L M I)
include z

lemma turn : Shadow t s M L I := ⟨Ne.symm z.diff,z.good,z.right,z.left,
  fun i h => (z.read i h).symm⟩

lemma single (h : i ∈ I) : I.count i = 1 := by
  have p := Multiset.count_pos.mpr h
  by_contra f
  exact z.diff (hidden _ _ (z.good i h) z.good (by omega) (z.read i h))

lemma unique (e : I = i ::ₘ J) : i ∉ J := by
  have a := z.single (show i ∈ I by rw [e]; simp)
  rw [e,Multiset.count_cons_self] at a
  exact Multiset.count_eq_zero.mp (by omega)

lemma result (e : I = i ::ₘ J) :
    pulse i (slot i L)-pulse i (slot i M) =
      (mark i t.L - mark i s.L) * road (rho i) J := by
  have h : i ∈ I := by rw [e]; simp
  have v := z.read i h
  have g := z.good
  rw [e] at v g
  exact center_residue _ _ (z.good i h) (good_rest g) (z.unique e) v

lemma counts (h : i ∈ I) :
    (slot i L).card = (slot i M).card ∧ (slot i L).card ≠ 0 := by
  obtain ⟨J,e⟩ := Multiset.exists_cons_of_mem h
  have g := z.good i h
  have k : TwigTree.good J := good_rest (i:=i) (by rw [← e]; exact z.good)
  have q := ((mark_tip g t.good).minus (mark_tip g s.good)).mul (road_top g k (z.unique e))
  rw [← z.result e,sub_self,zero_mul] at q
  have f := ((pulse_tip (slot i L) g).minus (pulse_tip (slot i M) g)).unique q
  have r : (slot i L).card = (slot i M).card := by exact_mod_cast sub_eq_zero.mp f
  refine ⟨r,?_⟩
  intro v
  have p := z.result e
  rw [Multiset.card_eq_zero.mp v,Multiset.card_eq_zero.mp (r.symm.trans v),sub_self] at p
  have a := (mul_eq_zero.mp p.symm).resolve_right (road_ne g k)
  exact z.diff (mark_eq g s.good t.good (sub_eq_zero.mp a).symm)

lemma cover : L.map Ray.g = I := by
  apply le_antisymm z.left
  apply Multiset.le_iff_count.mpr
  intro i
  by_cases h : i ∈ I
  · rw [z.single h,← slot_count]
    have u := (z.counts h).2
    omega
  rw [Multiset.count_eq_zero.mpr h]
  exact Nat.zero_le _

end Shadow

end Sun

end Atlas
end LeafSplit
end

/- RayTotal -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

namespace Sun

variable {L M T P Q : Rays} {w : ℕ}

open Coin

open Gleam.Probe

variable {i j : ℕ} {a b : Ray}

variable {I J : Block} {s t : Site}


lemma mark_start (g : 0 < i) (h : TwigTree.good I) (k : TwigTree.good J)
    (d : First I J j) : Tip (mark i I - mark i J) j (Dial.inc I J j) := by
  have w := d.change h k (Tip.raised (K:=ℚ) g) Tip.one
  rw [zero_sub,mul_neg_one] at w
  simpa only [zero_sub,neg_sub,neg_neg,Gleam.Probe.mark,Dial.inc] using (Tip.empty _).minus w

lemma to_base (g : 0 < i) (h : TwigTree.good I) (k : TwigTree.good J)
    {c : ℚ} (t : Tip (mark i I - mark i J) j c) :
    Tip (Dial.base I - Dial.base J) j c := by
  by_cases q : I = J
  · subst J
    rw [sub_self] at t ⊢
    exact t
  obtain ⟨m,p⟩ := first_of_ne q
  have s := mark_start g h k p
  have z := Dial.base_delta h k p.prev
  rcases lt_trichotomy m j with o|o|o
  · exact (p.coef (K:=ℚ) (s.unique (t.down (by omega)))).elim
  · subst m
    rwa [t.unique s]
  rw [t.unique (s.down (by omega))]
  exact z.down (by omega)

lemma decompose (h : L.map Ray.g = I) (k : ∀ i ∈ I, I.count i = 1) :
    total L = (I.map (fun i => total (slot i L))).sum := by
  rw [← h,Multiset.map_map]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro a e
  have m : a.g ∈ I := by rw [← h]; exact Multiset.mem_map.mpr ⟨_,e,rfl⟩
  have r : (slot a.g L).card = 1 := by rw [slot_count,h,k _ m]
  obtain ⟨b,z⟩ := Multiset.card_eq_one.mp r
  have f : a ∈ slot a.g L := Multiset.mem_filter.mpr ⟨e,rfl⟩
  rw [z,Multiset.mem_singleton] at f
  subst b
  simp [z,total]

lemma add_tips {f g : ℕ → Base} {d : ℚ}
    (p : ∀ i ∈ I, Tip (f i-g i) j (assign w i d)) :
    Tip ((I.map f).sum-(I.map g).sum) j ((I.count w:ℚ)*d) := by
  induction I using Multiset.induction_on with
  | empty => simpa using Tip.empty (K:=ℚ) (j:ℤ)
  | cons i I ih =>
    have c := ih (fun i e => p i (Multiset.mem_cons_of_mem e))
    have r := (p i (by simp)).plus c
    rw [Multiset.map_cons,Multiset.map_cons,Multiset.sum_cons,Multiset.sum_cons,add_sub_add_comm]
    by_cases v : i = w
    · subst i
      rw [Multiset.count_cons_self,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ d]
      rw [assign_eq] at r
      exact r
    rw [Multiset.count_cons_of_ne (Ne.symm v)]
    rw [assign_ne v,zero_add] at r
    exact r

end Sun

end Atlas
end LeafSplit
end

/- Umbra -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

namespace Sun

variable {L M T P Q : Rays} {w : ℕ}

open Coin

open Gleam.Probe

variable {i j : ℕ} {a b : Ray}

variable {I J : Block} {s t : Site}


namespace Shadow
variable (z : Shadow s t L M I)
include z

lemma one_offer (e : i ∈ I) (min : w ∈ I) (p : ∀ q ∈ I, w ≤ q)
    (f : First t.L s.L j) :
    Tip (total (slot i L)-total (slot i M)) j (assign w i (Dial.inc t.L s.L j)) := by
  obtain ⟨J,r⟩ := Multiset.exists_cons_of_mem e
  have g := z.good i e
  have k : TwigTree.good J := good_rest (i:=i) (by rw [← r]; exact z.good)
  have o := z.unique r
  have v : earliest i J = if i = w then 1 else 0 := by
    by_cases a : i = w
    · rw [earliest,ite_eq_left,ite_eq_left a]
      intro b m
      have h := p b (by rw [r]; exact Multiset.mem_cons_of_mem m)
      have d : i ≠ b := fun b0 => o (b0.symm ▸ m)
      omega
    rw [earliest,ite_eq_right,ite_eq_right a]
    have d := p i e
    rw [r] at min
    have h := (Multiset.mem_cons.mp min).resolve_left (Ne.symm a)
    exact fun u => (u w h).not_ge d
  have u := (mark_start g t.good s.good f).mul (road_top g k o)
  rw [← z.result r,v] at u
  obtain ⟨a,q⟩ := slot_card L i J (z.cover.trans r) o
  obtain ⟨b,l⟩ := slot_card M i J (z.turn.cover.trans r) o
  simp only [total,pulse,q,l,Multiset.map_cons,Multiset.map_zero,
    Multiset.sum_cons,Multiset.sum_zero,add_zero] at u ⊢
  apply to_base g a.s.good b.s.good
  simpa [assign,mul_ite,Ray.L] using u

theorem different (live : I ≠ 0) (v : total L = total M) : False := by
  obtain ⟨j,f⟩ := first_of_ne (Ne.symm z.diff)
  have e : ∃ i, i ∈ I := Multiset.exists_mem_of_ne_zero live
  let m := Nat.find e
  have h : m ∈ I := Nat.find_spec e
  have k : ∀ i ∈ I, m ≤ i := fun _ a => Nat.find_min' e a
  have p := add_tips (I:=I) (w:=m) (j:=j) (d:=Dial.inc t.L s.L j)
    (f:=fun i => total (slot i L)) (g:=fun i => total (slot i M))
    (fun i a => z.one_offer a h k f)
  have r : ∀ i ∈ I, I.count i = 1 := fun _ u => z.single u
  rw [← decompose z.cover r,← decompose z.turn.cover r,v,sub_self,z.single h,
    Nat.cast_one,one_mul] at p
  exact f.coef (K:=ℚ) (p.unique (Tip.empty _))

end Shadow

end Sun

end Atlas
end LeafSplit
end

/- SunFront -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

namespace Sun

variable {L M T P Q : Rays} {w : ℕ}

open Coin

open Gleam.Probe

variable {i j : ℕ} {a b : Ray}

namespace Clean
variable (d : Clean G H x y L M T)
include d


lemma class_le (w : ℕ) : grade L w ≤ rays x := by
  rw [d.left]
  exact le_trans (Multiset.filter_le _ _) (Multiset.le_iff_exists_add.mpr ⟨_,rfl⟩)

lemma class_gaps (w : ℕ) : (grade L w).map Ray.g ≤ x.gaps := by
  rw [← gaps_eq]
  exact Multiset.map_le_map (d.class_le w)

lemma class_full (f : (grade L w).map Ray.g = x.gaps) : grade L w = rays x := by
  apply Multiset.eq_of_le_of_card_le (d.class_le w)
  rw [← Multiset.card_map (f:=Ray.g) (s:=grade L w),f,← gaps_eq,Multiset.card_map]

lemma center_min (h : Small L w) (f : x.C.w = w) : x.C = y.C := by
  apply Site.eq d.c
  by_contra u
  have z : Shadow x.C y.C (grade L w) (grade M w) x.gaps := by
    refine ⟨u,every_road x,d.class_gaps w,?_,?_⟩
    · rw [d.t.gaps]
      exact d.turn.class_gaps w
    intro i _
    have e := d.light h (Gleam.Probe.valid (U^i))
    rw [← d.c,f,assign_eq,assign_eq] at e
    exact e
  have p := d.class_full z.cover
  have q := d.turn.class_full (z.turn.cover.trans d.t.gaps)
  have a : uniform w (rays x) := by
    rw [← p]
    exact fun _ j => (Multiset.mem_filter.mp j).2
  have b : uniform w (rays y) := by
    rw [← q]
    exact fun _ j => (Multiset.mem_filter.mp j).2
  exact z.different (by simp [Plan.gaps,Counts.quad]) (by rw [p,q]; exact (uniform_total d.t a b).1)

lemma direct (h : Small L w) {u z : K} (b : OpenAt u z) :
    raysum u z (grade L w) = raysum u z (grade M w) := by
  have t := d.light h b
  by_cases e : x.C.w = w
  · rw [d.center_min h e] at t
    exact add_right_cancel t
  rw [← d.c,assign_ne e,assign_ne e,add_zero,add_zero] at t
  exact t

lemma marks (h : Small L w) (i : ℕ) (g : 0 < i) :
    pulse i (slot i (grade L w)) = pulse i (slot i (grade M w)) :=
  sum_congr g (d.direct h (Gleam.Probe.valid _))

lemma roads (h : Small L w) : (grade L w).map Ray.g = (grade M w).map Ray.g :=
  gap_congr (d.marks h)

lemma heads (h : Small L w) : wreath (grade L w) = wreath (grade M w) := by
  have t := d.rows w
  rw [rowed_grade,rowed_grade,d.roads h] at t
  by_cases e : x.C.w = w
  · rw [d.center_min h e] at t
    exact add_right_cancel (add_right_cancel t)
  rw [← d.c,assign_ne e,assign_ne e,add_zero,add_zero] at t
  exact add_right_cancel t

end Clean

end Sun

end Atlas
end LeafSplit
end

/- Bicolor -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

namespace Sun

variable {L M T P Q : Rays} {w : ℕ}

open Coin

open Gleam.Probe

variable {i j : ℕ} {a b : Ray}


lemma split_slots (g : i ≠ j) :
    slot i L + slot j L ≤ L := by
  induction L using Multiset.induction_on with
  | empty => simp [slot]
  | cons a L ih =>
    by_cases p : a.g = i
    · simp [slot,p,g,Multiset.cons_add] at ih ⊢
      exact ih
    by_cases q : a.g = j
    · simp [slot,q,Ne.symm g,Multiset.add_cons] at ih ⊢
      exact ih
    simp [slot,p,q] at ih ⊢
    exact le_trans ih (Multiset.le_cons_self _ _)

lemma slot_exact (g : i ≠ j) (h : 2 ≤ (slot i L).card) (k : 2 ≤ (slot j L).card)
    (u : L.card ≤ 4) : L.card = 4 ∧ (slot i L).card = 2 ∧ L = slot i L+slot j L := by
  have m := split_slots (L:=L) g
  have d := Multiset.card_le_card m
  rw [Multiset.card_add] at d
  exact ⟨by omega,by omega,(Multiset.eq_of_le_of_card_le m
    (by rw [Multiset.card_add]; omega)).symm⟩

lemma total_add (L M : Rays) : total (L+M) = total L + total M :=
  by simp only [total,Multiset.map_add,Multiset.sum_add]

lemma launches_add (L M : Rays) : launches (L+M) = launches L + launches M :=
  by simp only [launches,Multiset.map_add,Multiset.sum_add]

lemma launch_uniform (p : linked i L) : launches L = total L * ((U^i)⁻¹-1) := by
  induction L using Multiset.induction_on with
  | empty => simp [total,launches]
  | cons a L ih =>
    have r := ih (fun b e => p _ (Multiset.mem_cons_of_mem e))
    have w := p a (by simp)
    simp only [total,launches,Multiset.map_cons,Multiset.sum_cons] at r ⊢
    rw [add_mul,w,r]
    rfl

lemma two_colors (g : i ≠ j) (a : L = slot i L+slot j L)
    (b : M = slot i M+slot j M)
    (h : total L = total M) (k : launches L = launches M) :
    total (slot i L) = total (slot i M) := by
  rw [a,b,total_add,total_add] at h
  rw [a,b,launches_add,launches_add,
    launch_uniform (linked_slot i L),launch_uniform (linked_slot j L),
    launch_uniform (linked_slot i M),launch_uniform (linked_slot j M)] at k
  apply mul_right_cancel₀ (sub_ne_zero.mpr (inv_injective.ne (pow_ne g)))
  linear_combination k - ((U^j)⁻¹-1)*h

end Sun

end Atlas
end LeafSplit
end

/- TopTier -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

namespace Sun

variable {L M T P Q : Rays} {w : ℕ}

open Coin

open Gleam.Probe

variable {i j : ℕ} {a b : Ray}

namespace Clean
variable (d : Clean G H x y L M T)
include d


lemma tier (h : Small L w) : Feud w (grade L w) (grade M w) := by
  refine ⟨fun _ e => (Multiset.mem_filter.mp e).2,fun _ e => (Multiset.mem_filter.mp e).2,
    fun a e f => d.none a (Multiset.mem_of_mem_filter e) (Multiset.mem_of_mem_filter f),?_⟩
  simpa only [Multiset.card_map] using congrArg Multiset.card (d.roads h)

lemma measure (h : Small L w) (i : ℕ) :
    Feud w (slot i (grade L w)) (slot i (grade M w)) := by
  have v := d.tier h
  refine ⟨fun a e => v.l a (mem_slot e).1,fun a e => v.r a (mem_slot e).1,
    fun a e f => v.clash a (mem_slot e).1 (mem_slot f).1,?_⟩
  rw [slot_count,slot_count,d.roads h]

lemma double (h : Small L w) {a : Ray} (r : a ∈ grade L w) :
    2 ≤ (slot a.g (grade L w)).card := by
  have u : a ∈ slot a.g (grade L w) := Multiset.mem_filter.mpr ⟨r,rfl⟩
  have q : 0 < (slot a.g (grade L w)).card := Multiset.card_pos_iff_exists_mem.mpr ⟨a,u⟩
  have e := (d.measure h a.g).no_single a.pos (linked_slot _ _) (linked_slot _ _)
    (d.marks h _ a.pos)
  by_contra r
  exact e (by omega)

lemma bound (w : ℕ) : (grade L w).card ≤ 4 :=
  (Multiset.card_le_card (d.class_le w)).trans_eq (card_rays x)

lemma all_at (f : (grade L w).card = 4) : grade L w = rays x :=
  Multiset.eq_of_le_of_card_le (d.class_le w) (by rw [card_rays,f])

lemma collision (h : Small L w) {a b : Ray} (p : a ∈ grade L w) (q : b ∈ grade L w) :
    a.g = b.g := by
  by_contra k
  have r := d.double h p
  have s := d.double h q
  obtain ⟨f,j,m⟩ := slot_exact k r s (d.bound w)
  have i := d.measure h a.g
  have u := d.measure h b.g
  have e := d.low h
  obtain ⟨g,_,n⟩ := slot_exact k (r.trans i.size.le) (s.trans u.size.le) (d.turn.bound w)
  have hx := d.all_at f
  have hy := d.turn.all_at g
  have z := d.tier h
  have l := z.l
  have v := z.r
  rw [hx] at l
  rw [hy] at v
  have t := uniform_total d.t l v
  rw [← hx,← hy] at t
  exact i.no_double a.pos (linked_slot _ _) (linked_slot _ _) (d.marks h _ a.pos) j
    (.inr (two_colors k m n t.1 t.2))

theorem narrow (h : Small L w) :
    ∃ i, 0 < i ∧ linked i (grade L w) ∧ linked i (grade M w) ∧ 3 ≤ (grade L w).card := by
  obtain ⟨a,e⟩ := Multiset.exists_mem_of_ne_zero (grade_live h)
  have l : linked a.g (grade L w) := fun _ g => d.collision h g e
  have r := linked_of_map (d.roads h) l
  refine ⟨a.g,a.pos,l,r,?_⟩
  have j : slot a.g (grade L w) = grade L w := Multiset.filter_eq_self.mpr l
  have k : slot a.g (grade M w) = grade M w := Multiset.filter_eq_self.mpr r
  have v := d.marks h _ a.pos
  have g := d.double h e
  rw [j,k] at v
  rw [j] at g
  have y := (d.tier h).no_double a.pos l r v
  by_contra f
  exact y (by omega) (.inl (d.heads h))

end Clean

end Sun

end Atlas
end LeafSplit
end

/- SunExtra -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

namespace Sun

variable {L M T P Q : Rays} {w : ℕ}

open Coin

open Gleam.Probe

variable {i j : ℕ} {a b : Ray}

namespace Clean
variable (d : Clean G H x y L M T)
include d


omit d in
lemma equal_map (h : uniform w L) : L.map Ray.w = Multiset.replicate L.card w := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons a L ih =>
    rw [Multiset.map_cons,h a (by simp),ih (fun b g => h _ (Multiset.mem_cons_of_mem g)),
      Multiset.card_cons,Multiset.replicate_succ]

omit d in
lemma list_value (h : uniform w L) : Ice.volume L = L.card*w := by
  rw [Ice.volume,equal_map h,Multiset.sum_replicate,smul_eq_mul]

omit d in
lemma pure_row (e : L=P+(a ::ₘ 0)) (s : uniform w P) {j : ℕ} (u : w ≠ j) (g : a.w ≠ j) :
    rowed L j = 0 := by
  have r : grade L j = 0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro b p
    obtain ⟨m,h⟩ : b ∈ L ∧ b.w=j := Multiset.mem_filter.mp p
    simp only [e,Multiset.mem_add,Multiset.mem_cons,Multiset.notMem_zero,or_false] at m
    rcases m with m|rfl
    · exact u ((s _ m).symm.trans h)
    exact g h
  simp [rowed_grade,r,wreath]

lemma heavy (h : Small L w) (t : T = 0)
    (p : L=grade L w+(a ::ₘ 0)) (q : M=grade M w+(b ::ₘ 0)) : False := by
  obtain ⟨i,z,l,m,u⟩ := d.narrow h
  have f := d.tier h
  have ax : rays x = grade L w + (a ::ₘ 0) := by rw [d.left,t,add_zero]; exact p
  have ay : rays y = grade M w + (b ::ₘ 0) := by rw [d.right,t,add_zero]; exact q
  have g : a.g = b.g := by
    have r := d.gaps
    rw [p,q,Multiset.map_add,Multiset.map_add,d.roads h,add_right_inj] at r
    simpa using r
  have r : a.w = b.w := by
    have v := d.values
    rw [p,q,Multiset.map_add,Multiset.map_add,equal_map f.l,equal_map f.r,f.size, add_right_inj] at v
    simpa using v
  have pair : x.C.L+a.L = y.C.L+b.L := by
    have v := d.union
    rw [p,q,wreath_add,wreath_add,d.heads h,add_assoc,add_assoc,add_right_inj] at v
    simpa [wreath,add_comm] using v
  have c : x.C = y.C := by
    by_cases e : x.C.w = w
    · exact d.center_min h e
    by_cases j : a.w = x.C.w
    · have y : 0 < w := by
        obtain ⟨x,s,r⟩ := Multiset.mem_map.mp h.2
        exact lt_of_lt_of_eq x.s.pos r
      have o : Ice.volume (rays x) = (grade L w).card*w + a.w := by
        rw [ax,Ice.volume,Multiset.map_add,Multiset.sum_add,← Ice.volume,list_value f.l]
        simp
      apply Ice.extra d.t d.c ax ay l m r g pair z
      rw [o,j]
      exact Nat.lt_add_of_pos_left (Nat.mul_pos (by omega) y)
    have v := d.rows x.C.w
    rw [pure_row p f.l (Ne.symm e) j,pure_row q f.r (Ne.symm e) (by rwa [← r]),
      ← d.c,assign_eq,assign_eq] at v
    exact Site.eq d.c (add_left_cancel v)
  rw [c] at pair
  have o := Ray.eq r (add_left_cancel pair) g
  exact d.none a (by rw [p]; simp) (by rw [q,o]; simp)

lemma exact_grade (h : Small L w) : L = grade L w ∧ M = grade M w ∧ T.card ≤ 1 := by
  obtain ⟨_,_,_,_,u⟩ := d.narrow h
  have f := (d.tier h).size
  have r := d.sizes
  obtain ⟨P,p⟩ := Multiset.le_iff_exists_add.mp (show grade L w ≤ L from Multiset.filter_le _ _)
  obtain ⟨Q,q⟩ := Multiset.le_iff_exists_add.mp (show grade M w ≤ M from Multiset.filter_le _ _)
  have m := congrArg Multiset.card p
  have n := congrArg Multiset.card q
  rw [Multiset.card_add] at m n
  by_cases e : P.card = 0
  · rw [Multiset.card_eq_zero.mp e,add_zero] at p
    rw [Multiset.card_eq_zero.mp (by omega : Q.card = 0),add_zero] at q
    exact ⟨p,q,by omega⟩
  obtain ⟨a,j⟩ := Multiset.card_eq_one.mp (by omega : P.card = 1)
  obtain ⟨b,k⟩ := Multiset.card_eq_one.mp (by omega : Q.card = 1)
  rw [j,← Multiset.cons_zero] at p
  rw [k,← Multiset.cons_zero] at q
  exact (d.heavy h (Multiset.card_eq_zero.mp (by omega)) p q).elim

end Clean

end Sun

end Atlas
end LeafSplit
end

/- SunDone -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical PowerSeries

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)}
variable {R : Type} [CommRing R]


namespace Atlas
open Lens Bough

variable {x y : Plan} {k l : Lens.Topology}

variable {K : Type} [Field K]

open Beacon Jet Layers

namespace Sun

variable {L M T P Q : Rays} {w : ℕ}

open Coin

open Gleam.Probe

variable {i j : ℕ} {a b : Ray}


lemma conclude (d : Clean G H x y L M T) (h : Small L w) : False := by
  obtain ⟨i,g,l,m,_⟩ := d.narrow h
  obtain ⟨p,q,j⟩ := d.exact_grade h
  have u := d.heads h
  have v := d.tier h
  rw [← p] at l
  rw [← q] at m
  rw [← p,← q] at u v
  have z := d.union
  rw [u] at z
  have c := Site.eq d.c (add_left_cancel z)
  obtain ⟨a,e⟩ := Multiset.exists_mem_of_ne_zero (grade_live h)
  rw [← p] at e
  have k : 0 < w := lt_of_lt_of_eq a.s.pos (v.l _ e)
  obtain ⟨r,f,E⟩ := Ice.separate g k v l m e j
  have t := Ice.crystals g k f
  exact E (Ice.only_petals d.t c d.left d.right (Ice.off (U^w) (Ice.dust i r) i)
    l m (register d.t (t.law g) t.free))

theorem star : StarCase := by
  intro n G H x y t e
  obtain ⟨L,M,T,d⟩ := cancel t e
  by_cases h : L = 0
  · exact d.trivial_case h
  obtain ⟨w,s⟩ := lowest h
  exact (conclude d s).elim

end Sun

end Atlas
end LeafSplit
end
