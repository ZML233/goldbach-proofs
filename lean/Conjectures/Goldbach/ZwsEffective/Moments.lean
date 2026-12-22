import Conjectures.Goldbach.ZwsAllSpectral.PartC09
import Conjectures.Goldbach.ZwsAllSpectral.PartC05

/- Central Chen bound. Finite coverage and interval estimates.
Adapted from Zhe Wei, Higgsinos/goldbach. See ZwsEffective.lean. Apache-2.0. -/

/- WideCenterBits -/
section
namespace ChenLoghat.Dyn.Center
open Finset
variable {p i w t b : ℕ} {l : List ℕ} {A : Finset ℕ}
def code : List ℕ → Finset ℕ → ℕ
  | [], _ => 0
  | q::s, a => if q ∈ a then code s a + 2^s.length else code s a
lemma code_lt (s : List ℕ) (a : Finset ℕ) : code s a < 2^s.length := by
  induction s with
  | nil => simp [code]
  | cons q s ih =>
      rw [code,List.length_cons,pow_succ]
      split <;> omega
lemma code_ignore (hp : p ∉ l) (a : Finset ℕ) : code l (insert p a) = code l a := by
  induction l with
  | nil => rfl
  | cons q s ih =>
      have hq : q ≠ p := by intro h; subst q; exact hp List.mem_cons_self
      simp only [code,mem_insert,hq,false_or,ih (fun h => hp (List.mem_cons_of_mem _ h))]
def combine (w b t : ℕ) := (b % 2^w) ||| (t <<< w)
lemma bit_first (hi : i < w) (b t : ℕ) : (combine w b t).testBit i = b.testBit i := by
  simp [combine,hi,not_le.mpr hi]
lemma bit_second (i w b t : ℕ) :
    (combine w b t).testBit (i+w) = t.testBit i := by
  simp [combine,show ¬i+w<w by omega]
lemma bit_of_and (h : t &&& b = t) (ht : t.testBit i = true) : b.testBit i = true := by
  have := congrArg (fun x : ℕ => x.testBit i) h
  simpa [ht] using this
lemma bit_total (l : List ℕ) (a : Finset ℕ) :
    ((2^(2^l.length)-1 : ℕ)).testBit (code l a) = true := by
  rw [Nat.testBit_two_pow_sub_one,decide_eq_true (code_lt l a)]
lemma absent {b t : ℕ} (ha : A ⊆ l.toFinset) (hp : p ∉ l) :
    (combine (2^l.length) b t).testBit (code (p::l) A) = b.testBit (code l A) := by
  have hn : p ∉ A := fun h => hp (List.mem_toFinset.mp (ha h))
  rw [code,ite_eq_right hn,bit_first (code_lt l A)]
lemma present {b t : ℕ} (A : Finset ℕ) (hp : p ∉ l) :
    (combine (2^l.length) b t).testBit (code (p::l) (insert p A)) = t.testBit (code l A) := by
  rw [code,ite_eq_left (mem_insert_self p A),code_ignore hp,bit_second]
end ChenLoghat.Dyn.Center
end

/- WideCenterForm -/
section
noncomputable section
namespace ChenLoghat.Dyn.Center
open Real Finset
open SpectralChen.Resolvent (g g_pos)
set_option maxHeartbeats 950000 in
abbrev Coeff := Finset ℕ → ℝ
set_option maxHeartbeats 950000 in
def form (A : Finset ℕ) (f : Coeff) (x : ℕ → ℝ) :=
  ∑ s ∈ A.powerset, f s * ∏ p ∈ s,x p
set_option maxHeartbeats 950000 in
def keep (p : ℕ) : ℝ := 1 - g p
set_option maxHeartbeats 950000 in
def logSum (A : Finset ℕ) : ℝ := ∑ p ∈ A, log p
set_option maxHeartbeats 950000 in
def moment (A : Finset ℕ) (f : Coeff) :=
  ∑ s ∈ A.powerset, (f s * ∏ p ∈ s,keep p) * logSum s
set_option maxHeartbeats 950000 in
def join (p : ℕ) (f h : Coeff) : Coeff := fun s =>
  if p ∈ s then h (s.erase p) else f s - g p * h s
variable {p : ℕ} {A s : Finset ℕ} {f h : Coeff}
set_option maxHeartbeats 950000 in
lemma join_low (hp : p ∉ s) (f h : Coeff) :
    join p f h s = f s - g p * h s := ite_eq_right hp
set_option maxHeartbeats 950000 in
lemma join_high (hp : p ∉ s) (f h : Coeff) :
    join p f h (insert p s) = h s := by simp [join,erase_insert hp]
set_option maxHeartbeats 950000 in
lemma form_join (hp : p ∉ A) (f h : Coeff) (x : ℕ → ℝ) :
    form (insert p A) (join p f h) x =
      form A f x + (x p - g p)*form A h x := by
  rw [form,sum_powerset_insert hp,form,form,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun s hs => ?_
  have hn : p ∉ s := fun ht => hp (mem_powerset.mp hs ht)
  rw [join_low hn,join_high hn,prod_insert hn]
  ring
set_option maxHeartbeats 950000 in
lemma form_keep (hp : p ∉ A) (f h : Coeff) :
    form (insert p A) (join p f h) keep =
      form A f keep + (1-2*g p)*form A h keep := by
  rw [form_join hp,keep]
  ring
set_option maxHeartbeats 950000 in
lemma moment_join (hp : p ∉ A) (f h : Coeff) :
    moment (insert p A) (join p f h) =
      moment A f + (1-2*g p)*moment A h + keep p*log p*form A h keep := by
  rw [moment,sum_powerset_insert hp,moment,moment,form,mul_sum,mul_sum,
    ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun s hs => ?_
  have hn : p ∉ s := fun ht => hp (mem_powerset.mp hs ht)
  rw [join_low hn,join_high hn,prod_insert hn,logSum,logSum,sum_insert hn]
  unfold keep
  ring
set_option maxHeartbeats 950000 in
lemma keep_nonneg (hp : 3 ≤ p) : 0 ≤ keep p := sub_nonneg.mpr (g_pos hp).2.le
set_option maxHeartbeats 950000 in
lemma step_nonneg (hp : 3 ≤ p) : 0 ≤ 1-2*g p := by
  have h : (3:ℝ) ≤ p := by exact_mod_cast hp
  rw [g,← mul_div_assoc,sub_nonneg,div_le_iff₀ (by linarith)]
  linarith
set_option maxHeartbeats 950000 in
lemma form_zero (A : Finset ℕ) (x : ℕ → ℝ) : form A (fun _ => 0) x = 0 := by
  simp [form]
set_option maxHeartbeats 950000 in
lemma moment_zero (A : Finset ℕ) : moment A (fun _ => 0) = 0 := by simp [moment]
set_option maxHeartbeats 950000 in
lemma form_nonneg (hp : ∀ p ∈ A, 3 ≤ p) (hf : ∀ s ⊆ A, 0 ≤ f s) :
    0 ≤ form A f keep := by
  apply sum_nonneg
  intro s hs
  have hs := mem_powerset.mp hs
  exact mul_nonneg (hf s hs) (prod_nonneg fun p h => keep_nonneg (hp p (hs h)))
set_option maxHeartbeats 950000 in
lemma moment_nonneg (hp : ∀ p ∈ A, 3 ≤ p) (hf : ∀ s ⊆ A, 0 ≤ f s) :
    0 ≤ moment A f := by
  apply sum_nonneg
  intro s hs
  have hs := mem_powerset.mp hs
  exact mul_nonneg
    (mul_nonneg (hf s hs) (prod_nonneg fun p h => keep_nonneg (hp p (hs h))))
    (sum_nonneg fun p _ => log_natCast_nonneg _)
end ChenLoghat.Dyn.Center
end
end

/- WideCenterBound -/
section
noncomputable section
namespace ChenLoghat.Dyn.Center
open Real Finset
open SpectralChen.Resolvent (g g_pos)
set_option maxHeartbeats 900000 in
def initialCoeff (s : Finset ℕ) : ℝ := if 3 ∈ s then 1 else 1/2
set_option maxHeartbeats 900000 in
def Within (l : List ℕ) (b : ℕ) (β : ℝ) (f : Coeff) : Prop :=
  ∀ s ⊆ l.toFinset, if b.testBit (code l s) then
    β * initialCoeff s ≤ f s ∧ f s ≤ initialCoeff s else f s = 0
variable {p b t : ℕ} {l : List ℕ} {A s : Finset ℕ} {f h : Coeff} {β : ℝ}
set_option maxHeartbeats 900000 in
lemma initial_pos (s : Finset ℕ) : 0 ≤ initialCoeff s := by
  unfold initialCoeff
  split <;> norm_num
set_option maxHeartbeats 900000 in
lemma Within.zero (l : List ℕ) (β : ℝ) : Within l 0 β (fun _ => 0) := by
  intro s _
  simp
set_option maxHeartbeats 900000 in
lemma Within.seed : Within [3] 3 1 initialCoeff := by
  intro s _
  have hb : (3:ℕ).testBit (code [3] s) = true := bit_total [3] s
  simp [hb]
set_option maxHeartbeats 900000 in
lemma Within.nonneg (hx : Within l b β f) (hβ : 0 ≤ β)
    (s : Finset ℕ) (hs : s ⊆ l.toFinset) : 0 ≤ f s := by
  have hh := hx s hs
  split at hh
  · exact (mul_nonneg hβ (initial_pos s)).trans hh.1
  exact hh.ge
set_option maxHeartbeats 900000 in
lemma Within.bound (hx : Within l b β f)
    (s : Finset ℕ) (hs : s ⊆ l.toFinset) : f s ≤ initialCoeff s := by
  have hh := hx s hs
  split at hh
  · exact hh.2
  rw [hh]
  exact initial_pos s
set_option maxHeartbeats 900000 in
lemma Within.step (hx : Within l b β f) (hy : Within l t β h)
    (ht : t &&& b = t) (hβ : 0 ≤ β) (h₃ : 3 < p) (hp : p ∉ l) :
    Within (p::l) (combine (2^l.length) b t) (β-g p) (join p f h) := by
  have hg := (g_pos h₃.le).1.le
  intro s hs
  rw [List.toFinset_cons] at hs
  by_cases hk : p ∈ s
  · let a := s.erase p
    have hn : p ∉ a := notMem_erase p s
    have hs' : s = insert p a := (insert_erase hk).symm
    have ha : a ⊆ l.toFinset := by
      intro q hq
      exact (mem_insert.mp (hs (mem_erase.mp hq).2)).resolve_left (mem_erase.mp hq).1
    have he : initialCoeff (insert p a) = initialCoeff a := by
      simp [initialCoeff,ne_of_lt h₃]
    rw [hs',present a hp,join_high hn,he]
    have hh := hy a ha
    split at hh
    · rename_i ht'
      rw [ite_eq_left ht']
      exact ⟨(mul_le_mul_of_nonneg_right (sub_le_self β hg) (initial_pos a)).trans hh.1,hh.2⟩
    rename_i ht'
    rwa [ite_eq_right ht']
  · have ha : s ⊆ l.toFinset := by
      intro q hq
      exact (mem_insert.mp (hs hq)).resolve_left (fun he => hk (he ▸ hq))
    rw [absent ha hp,join_low hk]
    have hh := hx s ha
    split at hh
    · rename_i ht'
      rw [ite_eq_left ht',sub_mul]
      exact ⟨sub_le_sub hh.1 (mul_le_mul_of_nonneg_left (hy.bound s ha) hg),
        (sub_le_self _ (mul_nonneg hg (hy.nonneg hβ s ha))).trans hh.2⟩
    rename_i ht'
    have he := hy s ha
    rw [ite_eq_right (fun h => ht' (bit_of_and ht h))] at he
    rw [ite_eq_right ht',hh,he,mul_zero,sub_zero]
end ChenLoghat.Dyn.Center
end
end

/- WideCenterPoint -/
section
noncomputable section
namespace ChenLoghat.Dyn.Center
open Real Finset
open SpectralChen.Resolvent (g)
set_option maxHeartbeats 1300000 in
structure Cost where
  m : ℝ
  a : ℝ
  d : ℝ
set_option maxHeartbeats 1300000 in
def Cost.line (x : Cost) : Row :=
  ⟨x.m,fun s => if s then 0 else ⟨x.a,x.d,0⟩⟩
set_option maxHeartbeats 1300000 in
def Cost.merge (p : ℕ) (L : ℝ) (x y : Cost) : Cost :=
  ⟨x.m - g p*y.m, x.a + (1-2*g p)*y.a,
    x.d + (1-2*g p)*y.d + keep p*L*y.a⟩
set_option maxHeartbeats 1300000 in
def Cost.null : Cost := ⟨0,0,0⟩
set_option maxHeartbeats 1300000 in
def Cost.seed (L : ℝ) : Cost := ⟨1/2,1,L/2⟩
set_option maxHeartbeats 1300000 in
def line (A : Finset ℕ) (F : Coeff) (X : ℕ → ℝ) :=
  (∏ p ∈ A, (1-X p)) - form A F (fun p => g p-X p)
set_option maxHeartbeats 1300000 in
structure Report (l : List ℕ) (b : ℕ) (β : ℝ) (up : Bool) (x : Cost) (f : Coeff) : Prop where
  within : Within l b β f
  principal : f ∅ = x.m
  area : form l.toFinset f keep = x.a
  price : moment l.toFinset f ≤ x.d
  error : ∀ X : ℕ → ℝ, (∀ p ∈ l, 0 ≤ X p ∧ X p ≤ 1) →
    sign up * line l.toFinset f X ≤ 0
set_option maxHeartbeats 1300000 in
def Shown (l : List ℕ) (b : ℕ) (β : ℝ) (up : Bool) (x : Cost) : Prop :=
  ∃ f : Coeff, Report l b β up x f
variable {p b t : ℕ} {l : List ℕ} {A : Finset ℕ} {f h : Coeff} {β L : ℝ}
  {up : Bool} {x y : Cost}
set_option maxHeartbeats 1300000 in
lemma signed_join (hp : p ∉ A) (X : ℕ → ℝ) (hx : 0 ≤ X p)
    (ha : sign up * line A f X ≤ 0) (hb : sign (!up) * line A h X ≤ 0) :
    sign up * line (insert p A) (join p f h) X ≤ 0 := by
  have he : sign (!up) = -sign up := by cases up <;> simp [sign]
  have hw := mul_nonpos_of_nonneg_of_nonpos hx hb
  rw [he] at hw
  unfold line at *
  rw [prod_insert hp,form_join hp]
  linarith only [ha,hw]
set_option maxHeartbeats 1300000 in
lemma Shown.merge (hf : Shown l b β up x) (hh : Shown l t β (!up) y)
    (hbx : 0 ≤ β) (he : ∀ q ∈ l,3 ≤ q)
    (h₃ : 3 < p) (hp : p ∉ l) (hm : t &&& b = t) (hl : log p ≤ L) :
    Shown (p::l) (combine (2^l.length) b t) (β-g p) up (Cost.merge p L x y) := by
  obtain ⟨f,hf⟩ := hf
  obtain ⟨h,hh⟩ := hh
  have hn : p ∉ l.toFinset := fun hu => hp (List.mem_toFinset.mp hu)
  refine ⟨join p f h,hf.within.step hh.within hm hbx h₃ hp,?_,?_,?_,?_⟩
  · rw [join_low (notMem_empty p),hf.principal,hh.principal]
    rfl
  · rw [List.toFinset_cons,form_keep hn,hf.area,hh.area]
    rfl
  · have hy : 0 ≤ y.a := by
      rw [← hh.area]
      exact form_nonneg (fun q hq => he _ (List.mem_toFinset.mp hq)) (hh.within.nonneg hbx)
    rw [List.toFinset_cons,moment_join hn,hh.area]
    exact add_le_add (add_le_add hf.price
      (mul_le_mul_of_nonneg_left hh.price (step_nonneg h₃.le)))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl (keep_nonneg h₃.le)) hy)
  · intro X hX
    have hx : ∀ q ∈ l,0 ≤ X q ∧ X q ≤ 1 := fun q hq => hX q (List.mem_cons_of_mem _ hq)
    rw [List.toFinset_cons]
    exact signed_join hn X (hX p List.mem_cons_self).1 (hf.error X hx) (hh.error X hx)
set_option maxHeartbeats 1300000 in
lemma Shown.zero (l : List ℕ) (β : ℝ) :
    Shown l 0 β false Cost.null := by
  refine ⟨fun _ => 0,Within.zero _ _,rfl,form_zero _ _,(moment_zero _).le,?_⟩
  intro X hX
  simp only [sign,line,form_zero,sub_zero,Bool.false_eq_true,ite_false,neg_one_mul,
    neg_nonpos]
  exact prod_nonneg (fun p hp => sub_nonneg.mpr (hX p (List.mem_toFinset.mp hp)).2)
set_option maxHeartbeats 1300000 in
lemma form_three (x : ℕ → ℝ) :
    form {3} initialCoeff x = 1/2+x 3 := by
  rw [show ({3}:Finset ℕ) = insert 3 ∅ from rfl, form,sum_powerset_insert (notMem_empty 3)]
  simp [initialCoeff]
set_option maxHeartbeats 1300000 in
lemma Shown.seed (up : Bool) (hL : log 3 ≤ L) :
    Shown [3] 3 1 up (Cost.seed L) := by
  refine ⟨initialCoeff,Within.seed,?_,?_,?_,?_⟩
  · norm_num [initialCoeff,Cost.seed]
  · rw [show [3].toFinset = ({3}:Finset ℕ) from rfl, form_three]
    norm_num [keep,g,Cost.seed]
  · rw [show [3].toFinset = insert 3 ∅ from rfl, moment,
      sum_powerset_insert (notMem_empty 3)]
    norm_num [initialCoeff,logSum,keep,g,Cost.seed]
    linarith
  · intro X _
    rw [show [3].toFinset = ({3}:Finset ℕ) from rfl,line,prod_singleton,form_three]
    norm_num [g]
    apply le_of_eq
    ring
end ChenLoghat.Dyn.Center
end
end

/- WideCenterBasis -/
section
namespace ChenLoghat.Dyn
open Center
structure CenterBasis (v : Env)  : Prop extends Basis v false where
  third : (v.rate false).c = 0
  certify : ∀ (l : List ℕ) (b : ℕ) (β : ℝ) (up : Bool) (c : Cost),
    l.toFinset ⊆ v.E → 0 ≤ β → Shown l b β up c → Valid v l.toFinset up c.line
def CenterPlain (E : Finset ℕ) (up : Bool) (r : Row) : Prop :=
  ∀ w : Env, w.E = E → CenterBasis w → Valid w E up r
end ChenLoghat.Dyn
end

/- WideCenterData -/
section
namespace ChenLoghat.Dyn.Center
open Real Finset
open SpectralChen.Resolvent (g)
set_option maxHeartbeats 1600000 in
structure Packet where
  mark : ℕ
  m : ℤ
  a : ℕ
  d : ℕ
namespace Packet
set_option maxHeartbeats 1600000 in
def empty : Packet := ⟨0,0,0,0⟩
set_option maxHeartbeats 1600000 in
def init (v : Atom) : Packet := ⟨3,1,2,v.l⟩
set_option maxHeartbeats 1600000 in
def joined (v : Atom) (w : ℕ) (x y : Packet) : Packet :=
  ⟨combine w x.mark y.mark,
    ((v.p-1 : ℕ):ℤ)*x.m - y.m,
    (v.p-1)*x.a+(v.p-3)*y.a,
    (v.p-1)*x.d+(v.p-3)*y.d+(v.p-2)*v.l*y.a⟩
set_option maxHeartbeats 1600000 in
def linked (v : Atom) (x y : Packet) : Packet :=
  ⟨0,((v.p-1 : ℕ):ℤ)*x.m - y.m,
    (v.p-1)*(x.a+y.a),
    (v.p-1)*(x.d+y.d+v.l*y.a)⟩
set_option maxHeartbeats 1600000 in
noncomputable def read (D : ℕ) (x : Packet) : Cost :=
  ⟨(x.m:ℝ)/D,(x.a:ℝ)/D,read57 x.d/D⟩
variable {v : Atom} {D : ℕ}
set_option maxHeartbeats 1600000 in
set_option maxHeartbeats 1600000 in
@[simp] lemma read_empty (D : ℕ) : read D empty = Cost.null := by simp [read,empty,Cost.null]
lemma read_init (v : Atom) : read 2 (init v) = Cost.seed (read57 v.l) := by
  norm_num [read,init,Cost.seed]
set_option maxHeartbeats 1600000 in
lemma read_joined (hD : 0 < D) (hp : 3 ≤ v.p) (w : ℕ) (x y : Packet) :
    read ((v.p-1)*D) (joined v w x y) = Cost.merge v.p (read57 v.l) (read D x) (read D y) := by
  have uh := unit57_pos
  have hp' : 3 ≤ (v.p:ℝ) := by exact_mod_cast hp
  have h1 : (v.p:ℝ)-1 ≠ 0 := by linarith
  have h2 : (D:ℝ) ≠ 0 := by positivity
  simp only [read,joined,Cost.merge,Cost.mk.injEq,keep,g,Int.cast_sub,Int.cast_mul,
    Int.cast_natCast,Nat.cast_mul,Nat.cast_add,Nat.cast_sub (show 1 ≤ v.p by omega),
    Nat.cast_sub (show 2 ≤ v.p by omega),Nat.cast_sub hp,Nat.cast_one,read57]
  push_cast
  constructor
  · field_simp
  constructor <;> field_simp <;> ring
set_option maxHeartbeats 1600000 in
lemma read_linked (hD : 0 < D) (hp : 3 ≤ v.p) (x y : Packet) :
    read ((v.p-1)*D) (linked v x y) = (⟨(read D x).m-g v.p*(read D y).m,
      (read D x).a+(read D y).a,
      (read D x).d+(read D y).d+read57 v.l*(read D y).a⟩ : Cost) := by
  have uh := unit57_pos
  have hp' : 3 ≤ (v.p:ℝ) := by exact_mod_cast hp
  have h1 : (v.p:ℝ)-1 ≠ 0 := by linarith
  have h2 : (D:ℝ) ≠ 0 := by positivity
  simp only [read,linked,Cost.mk.injEq,g,Int.cast_sub,Int.cast_mul,Int.cast_natCast,
    Nat.cast_mul,Nat.cast_add,Nat.cast_sub (show 1 ≤ v.p by omega),Nat.cast_one,read57]
  constructor
  · field_simp
    ring
  constructor <;> field_simp
set_option maxHeartbeats 1600000 in
def offers (x : Packet) (D : ℕ) (up : Bool) (b : Ticket) : Bool :=
  decide ((if up then x.m*unit57 ≤ (b.m:ℤ)*D else (b.m:ℤ)*D ≤ x.m*unit57) ∧
    x.a*unit57 ≤ b.e.left.a*D ∧ x.d ≤ b.e.left.b*D)
set_option maxHeartbeats 1600000 in
lemma widen {up : Bool} {x : Packet} {b : Ticket} {j : Env} {P : Finset ℕ}
    (hD : 0 < D) (h : x.offers D up b = true) (hd : ∀ p ∈ j.E,3 ≤ p)
    (hx : Valid j P up (x.read D).line) : Valid j P up b.val := by
  have hD' : (0:ℝ) < D := by positivity
  rw [offers,decide_eq_true_eq] at h
  obtain ⟨hm,ha,hh⟩ := h
  apply hx.relax hd
  · change sign up * ((x.m:ℝ)/D) ≤ sign up*read57 b.m
    unfold read57
    cases up
    · simp only [sign,Bool.false_eq_true,ite_false,neg_one_mul,neg_le_neg_iff] at hm ⊢
      rw [div_le_div_iff₀ unit57_pos hD']
      exact_mod_cast hm
    · simp only [sign,ite_true,one_mul] at hm ⊢
      rw [div_le_div_iff₀ hD' unit57_pos]
      exact_mod_cast hm
  intro s
  cases s
  · change (⟨(x.a:ℝ)/D,read57 x.d/D,0⟩:Jet) ≤ b.e.left.val
    refine ⟨?_,?_,read_nn _⟩
    · change (x.a:ℝ)/D ≤ read57 _
      rw [read57,div_le_div_iff₀ hD' unit57_pos]
      exact_mod_cast ha
    · change read57 x.d/D ≤ read57 _
      rw [div_le_iff₀ hD',read57,read57,div_mul_eq_mul_div]
      exact (div_le_div_of_nonneg_right (by exact_mod_cast hh) unit57_pos.le)
  exact ⟨read_nn _,read_nn _,read_nn _⟩
end Packet
end ChenLoghat.Dyn.Center
end

/- WideCenterOuter -/
section
noncomputable section
namespace ChenLoghat.Dyn.Center
open Real Finset
open SpectralChen.Resolvent (g)
variable {p D : ℕ} {A : Finset ℕ} {j : Env} {x y : Packet} {u : Atom} {up : Bool}
set_option maxHeartbeats 1200000 in
lemma line_empty : Cost.null.line = (⟨0,0⟩:Row) := by
  unfold Cost.null Cost.line
  congr 1
  funext t
  cases t <;> rfl
set_option maxHeartbeats 1200000 in
lemma plain_amount (h : CenterBasis j) (A : Load) (x : Cost) :
    dot j.rate (A * x.line.e) =
      (j.rate false).a*((A false).a*x.a) +
        (j.rate false).b*((A false).b*x.a+(A false).a*x.d) := by
  simp only [dot,Jet.dot,Pi.mul_apply,Cost.line,Bool.false_eq_true,ite_true,ite_false,
    Jet.mul_a,Jet.mul_b,Jet.mul_c,Jet.zero_a,Jet.zero_b,Jet.zero_c,h.third]
  ring
set_option maxHeartbeats 1200000 in
lemma plain_transfer (h : CenterBasis j) (A : Load) (x y : Cost)
    (p : ℕ) (L : ℝ) (hL : log p ≤ L) (hy : 0 ≤ y.a) (ha : 0 ≤ A) :
    dot j.rate (A*(Row.link j p x.line y.line).e) ≤
    dot j.rate (A*(Cost.line ⟨x.m-g p*y.m,x.a+y.a,x.d+y.d+L*y.a⟩).e) := by
  have he : j.w = apWeight := h.model
  have hb := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL hy) (ha false).1)
      (j.rate_pos false).2.1
  simp only [dot,Jet.dot,Pi.mul_apply,Cost.line,Row.link,he,apWeight,Jet.pt,Pi.add_apply,
    Bool.false_eq_true,ite_true,ite_false,Jet.add_a,Jet.add_b,Jet.add_c,
    Jet.mul_a,Jet.mul_b,Jet.mul_c,Jet.zero_a,Jet.zero_b,Jet.zero_c,h.third]
  linarith only [hb]
set_option maxHeartbeats 1200000 in
lemma linked_valid (h : CenterBasis j)
    (hD : 0 < D) (ha : u.Sound) (hu : u.p ∈ j.E) (hn : u.p ∉ A) (he : A ⊆ j.E)
    (hx : Valid j A up (x.read D).line) (hy : Valid j A (!up) (y.read D).line) :
    Valid j (insert u.p A) up ((Packet.linked u x y).read ((u.p-1)*D)).line := by
  rw [Packet.read_linked hD ha.1]
  have hb := hx.link hy he hu hn
  intro T ht hd
  have hy' : 0 ≤ (y.read D).a := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact (hb T ht hd).trans (plain_transfer h _ _ _ _ _ ((le_div_iff₀ unit57_pos).mpr ha.2.2.1)
    hy' (j.nonneg ht))
end ChenLoghat.Dyn.Center
end
end

/- WideCenterStack -/
section
namespace ChenLoghat.Dyn.Center
open Real Finset
open SpectralChen.Resolvent (g g_pos)
set_option maxHeartbeats 1400000 in
abbrev Array2 := Bool → ℕ → Packet
set_option maxHeartbeats 1400000 in
def saved : ℕ → Array2 → Array2
  | 0, f => fun s _ => f s 0
  | j+1, f => fun s i =>
    if i % 2 = 0 then saved j (fun b n => f b (2*n)) s (i/2)
    else saved j (fun b n => f b (2*n+1)) s (i/2)
set_option maxHeartbeats 1400000 in
lemma saved_all (u : Packet → Prop) (k : ℕ) {f : Array2} (s : Bool)
    (h : ∀ i,u (f s i)) (i : ℕ) : u (saved k f s i) := by
  induction k generalizing f i with
  | zero => exact h 0
  | succ k ih =>
    rw [saved]
    dsimp only
    split
    · exact ih (f:=fun b n => f b (2*n)) (fun n => h (2*n)) (i/2)
    exact ih (f:=fun b n => f b (2*n+1)) (fun n => h (2*n+1)) (i/2)
set_option maxHeartbeats 1400000 in
def denom : List Atom → ℕ
  | [] => 1
  | a :: l => (a.p-1)*denom l
set_option maxHeartbeats 1400000 in
noncomputable def slack : List Atom → ℝ
  | [] => 1
  | a :: l => slack l - if a.p=3 then 0 else g a.p
set_option maxHeartbeats 1400000 in
structure Stack where
  full : Packet
  grid : Array2
set_option maxHeartbeats 1400000 in
def Stack.begin3 (u : Atom) (cut : ℕ) : Stack :=
  ⟨Packet.init u, fun up i => if up || decide (i<cut) then Packet.init u else .empty⟩
set_option maxHeartbeats 1400000 in
def Stack.ready (s : Stack) (l : List Atom) : Prop :=
  0 ≤ slack l →
  (∀ up,Shown (l.map Atom.p) s.full.mark (slack l) up (s.full.read (denom l))) ∧
  (∀ up i,Shown (l.map Atom.p) (s.grid up i).mark (slack l) up
    ((s.grid up i).read (denom l)))
set_option maxHeartbeats 1400000 in
def Packet.safe (a : Atom) (width : ℕ) (x y : Packet) (up : Bool) : Packet :=
  if y.mark &&& x.mark = y.mark then Packet.joined a width x y else
    if up then Packet.joined a width x .empty else .empty
set_option maxHeartbeats 1400000 in
def Stack.next (s : Stack) (a : Atom) (width : ℕ) (b : Policy) : Stack :=
  let full := Packet.joined a width s.full s.full
  let pick := fun (up : Bool) (i : ℕ) =>
    if b.choice up i = 1 then full else
    if b.choice up i = 2 then
      Packet.safe a width (s.grid up i) (s.grid (!up) (i+b.stride)) up
    else if up then Packet.joined a width (s.grid up i) .empty else .empty
  ⟨full,saved 8 pick⟩
variable {a : Atom} {l : List Atom} {f : Array2} {x y : Packet} {up : Bool}
set_option maxHeartbeats 1400000 in
lemma denom_pos (h : SoundAtoms l) : 0 < denom l := by
  induction l with
  | nil => exact Nat.zero_lt_one
  | cons a l ih =>
    have hp := (h.2 a List.mem_cons_self).1
    exact Nat.mul_pos (by omega) (ih h.tail)
set_option maxHeartbeats 1400000 in
lemma sound_three (h : SoundAtoms l) : ∀ p ∈ l.map Atom.p,3 ≤ p := by
  intro p hp
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
  exact (h.2 _ ha).1
set_option maxHeartbeats 1400000 in
lemma Stack.begin_ready (h : a.Sound) (hp : a.p=3) (cut : ℕ) :
    (Stack.begin3 a cut).ready [a] := by
  intro _
  have hl : log 3 ≤ read57 a.l := by
    have hh := (le_div_iff₀ unit57_pos).mpr h.2.2.1
    simpa only [hp,Nat.cast_ofNat,read57] using hh
  have h0 (up : Bool) :
      Shown ([a].map Atom.p) (Packet.init a).mark (slack [a]) up
        ((Packet.init a).read (denom [a])) := by
    rw [show denom [a] = 2 by simp [denom,hp],Packet.read_init,
      show slack [a] = 1 by simp [slack,hp],List.map_singleton,hp]
    exact Shown.seed _ hl
  refine ⟨h0,fun up i => ?_⟩
  dsimp only [Stack.begin3]
  split
  · exact h0 _
  rename_i hu
  have h' : up = false := by cases up <;> simp_all
  rw [h',Packet.read_empty]
  exact Shown.zero _ _
set_option maxHeartbeats 1400000 in
lemma slack_step (h : 3 < a.p) : slack (a::l) = slack l - g a.p := by
  rw [slack,ite_eq_right h.ne']
set_option maxHeartbeats 1400000 in
lemma joined_ok (h : SoundAtoms (a::l)) (hp : 3 < a.p) (hs : 0 ≤ slack l)
    (hx : Shown (l.map Atom.p) x.mark (slack l) up (x.read (denom l)))
    (hy : Shown (l.map Atom.p) y.mark (slack l) (!up) (y.read (denom l)))
    (hyx : y.mark &&& x.mark = y.mark) :
    Shown ((a::l).map Atom.p) (Packet.joined a (2^l.length) x y).mark (slack (a::l)) up
      ((Packet.joined a (2^l.length) x y).read (denom (a::l))) := by
  have hh := h.2 _ List.mem_cons_self
  rw [denom,Packet.read_joined (denom_pos h.tail) hh.1,slack_step hp]
  have ht := hx.merge hy hs (sound_three h.tail) hp (List.nodup_cons.mp h.1).1 hyx
    ((le_div_iff₀ unit57_pos).mpr hh.2.2.1)
  rw [List.length_map] at ht
  exact ht
set_option maxHeartbeats 1400000 in
lemma Stack.next_ready {s : Stack} (b : Policy) (h : SoundAtoms (a::l)) (hp : 3 < a.p)
    (hs : s.ready l) : (s.next a (2^l.length) b).ready (a::l) := by
  intro hr
  have hl : 0 ≤ slack l := by
    rw [slack_step hp] at hr
    exact (g_pos hp.le).1.le.trans (sub_nonneg.mp hr)
  obtain ⟨hf,hg⟩ := hs hl
  have hfull (up) := joined_ok h hp hl (hf up) (hf (!up)) (Nat.and_self _)
  refine ⟨hfull,fun up i => ?_⟩
  unfold Stack.next
  dsimp only
  refine saved_all (fun x => Shown ((a::l).map Atom.p) x.mark (slack (a::l)) up
    (x.read (denom (a::l)))) 8 up ?_ i
  have hweak (i : ℕ) := joined_ok h hp hl (hg true i)
    (y:=Packet.empty) (by rw [Packet.read_empty];exact Shown.zero _ _) (by simp [Packet.empty])
  intro k
  split
  · exact hfull up
  split
  · rw [Packet.safe]
    split
    · rename_i he
      exact joined_ok h hp hl (hg up k) (hg (!up) _) he
    cases up
    · rw [ite_eq_right (by decide),Packet.read_empty]
      exact Shown.zero _ _
    exact hweak k
  cases up
  · rw [ite_eq_right (by decide),Packet.read_empty]
    exact Shown.zero _ _
  exact hweak k
end ChenLoghat.Dyn.Center
end

/- WideCenterBook -/
section
namespace ChenLoghat.Dyn.Center
open Real Finset
open ChenLoghat.Wide.Allowance
set_option maxHeartbeats 1000000 in
def outer (b : Policy) (v : Atom) (f : Array2) : Array2 := saved 8 fun up i =>
  if b.choice up i = 2 then Packet.linked v (f up i) (f (!up) (i+b.stride))
  else if up then Packet.linked v (f up i) Packet.empty else Packet.empty
set_option maxHeartbeats 1000000 in
def Tracks (l : List Atom) (f : Array2) : Prop :=
  SoundAtoms l → ∀ j : Env, CenterBasis j → mask l ⊆ j.E →
    ∀ up i, Valid j (mask l) up ((f up i).read (denom l)).line
variable {l : List Atom} {a : Atom} {f : Array2}
set_option maxHeartbeats 1000000 in
theorem from_center {s : Stack} (hs : SoundAtoms l → s.ready l) (h₀ : 0 ≤ slack l) :
    Tracks l s.grid := by
  intro h j hc he up i
  exact hc.certify _ _ _ _ _ he h₀ ((hs h h₀).2 up i)
set_option maxHeartbeats 1000000 in
theorem Tracks.step (hf : Tracks l f) (b : Policy) (a : Atom) :
    Tracks (a::l) (outer b a f) := by
  intro h j hc he up i
  rw [mask_cons] at he ⊢
  have hu := he (mem_insert_self _ _)
  have hs : mask l ⊆ j.E := fun p hp => he (mem_insert_of_mem hp)
  have ht := hf h.tail j hc hs
  have hb := h.2 a List.mem_cons_self
  refine saved_all
    (fun x => Valid j (insert a.p (mask l)) up (x.read (denom (a::l))).line)
    8 up ?_ i
  intro k
  split
  · exact linked_valid hc (denom_pos h.tail) hb hu h.head hs (ht _ _) (ht _ _)
  cases up
  · rw [ite_eq_right (by decide),Packet.read_empty,line_empty]
    exact valid_zero j he
  have hl : Valid j (mask l) (!true) (Packet.empty.read (denom l)).line := by
    rw [Packet.read_empty,line_empty]
    exact valid_zero j hs
  exact linked_valid hc (denom_pos h.tail) hb hu h.head hs (ht _ _) hl
set_option maxHeartbeats 1000000 in
theorem Tracks.take {up : Bool} {i : ℕ} {x : Ticket}
    (hf : Tracks l f) (hs : SoundAtoms l)
    (h : (f up i).offers (denom l) up x = true) : CenterPlain (mask l) up x.val := by
  intro w he hb
  exact Packet.widen (denom_pos hs) h hb.he (hf hs w hb he.ge up i)
set_option maxHeartbeats 1000000 in
def check (D : ℕ) (f : Array2) (lo : ℕ) (w : Plan) (l : List Witness) (i : ℕ) :=
  let t : ℕ × Ticket := (l[i]?).getD (0,Ticket.nil)
  let b := w.menu i
  (f true t.1).offers D true t.2 &&
    decide (t.2.m*10^10 ≤ lo*b.base ∧
      4583*t.2.e.left.a*10^10 ≤ 10000*lo*b.slope ∧
      4583*t.2.e.left.b*10^10 ≤ 10000*lo*b.cost+3700*t.2.e.left.a*10^10)
set_option maxHeartbeats 1000000 in
lemma flipped {U : ℕ} (he : l.reverse = oddList U) : SoundAtoms l ∧ mask l = mask (oddList U) := by
  have hs := oddList_sound U
  rw [← he,SoundAtoms,List.map_reverse,List.nodup_reverse] at hs
  rw [← he]
  exact ⟨⟨hs.1,fun a ha => hs.2 a (List.mem_reverse.mpr ha)⟩,
    by simp [mask,List.map_reverse]⟩
set_option maxHeartbeats 1000000 in
theorem Tracks.book {U lo n : ℕ} {w : Plan} {B : List Witness}
    (hf : Tracks l f) (he : l.reverse = oddList U)
    (tail : ∀ j : ℕ, w.menu (j+n) = w.menu n)
    (hc : ∀ i : Fin (n+1), check (denom l) f lo w B i = true)
    (i : ℕ) :
    ∃ x : Ticket, CenterPlain (mask (oddList U)) true x.val ∧
      Upper lo x (w.menu i).base (w.menu i).slope (w.menu i).cost := by
  obtain ⟨hs,hm⟩ := flipped he
  rw [← hm]
  have step (j : ℕ) (hj : j ≤ n) :
      ∃ x : Ticket, CenterPlain (mask l) true x.val ∧
        Upper lo x (w.menu j).base (w.menu j).slope (w.menu j).cost := by
    have ht := hc ⟨j,Nat.lt_succ_of_le hj⟩
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ht
    exact ⟨_,hf.take hs ht.1,ht.2⟩
  rcases le_total i n with h|h
  · exact step i h
  rw [← Nat.sub_add_cancel h,tail]
  exact step n le_rfl
set_option maxHeartbeats 1000000 in
theorem Tracks.lower {U lo hi j a d : ℕ} {x : Ticket}
    (hf : Tracks l f) (he : l.reverse = oddList U)
    (hc : (f false j).offers (denom l) false x = true)
    (hp : x.m*10^6 ≥ a*hi ∧
      740*x.e.left.a + 4583*x.e.left.b + 5000*unit57 ≤ 10000*lo*d) :
    ∃ x : Ticket, CenterPlain (mask (oddList U)) false x.val ∧ Lower lo hi x a d := by
  obtain ⟨hs,hm⟩ := flipped he
  rw [← hm]
  exact ⟨x,hf.take hs hc,hp⟩
end ChenLoghat.Dyn.Center
end
