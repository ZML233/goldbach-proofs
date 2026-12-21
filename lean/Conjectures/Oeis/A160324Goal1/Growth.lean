import Conjectures.Oeis.A160324Goal1.Projection

-- SPDX-License-Identifier: Apache-2.0

section
/-! Count the ordered, labelled words which actually occur. -/

namespace Polygonal456.PlaneTest.Circuit
open Polygonal345 Plane Grid Route State Move Sky Wire

structure Sample where
  s : State
  l : List Move
  i : ℕ
  j : ℕ

structure Node where
  s : State
  w : ℕ
  i : ℕ
  j : ℕ

def Sample.head (x : Sample) := x.l.headD Z
def Sample.shift (x : Sample) (c : Circuit) : Sample :=
  ⟨advance x.s x.head, x.l.tail, c.next x.i x.head, c.next x.j x.head⟩
def Sample.initialSegment (h : ℕ) (x : Sample) : Node :=
  ⟨x.s,number (x.l.take h),x.i,x.j⟩
def GoodAt (c : Circuit) (n k : ℕ) (x : Sample) :=
  x.l.length = k ∧ c.Seen n x.s x.l x.i x.j
def Node.key (c : Circuit) (v : Node) := (v.s,c.idx v.w v.i v.j)
def locate (c : Circuit) (s : State) (u : ℕ) : Node :=
  ⟨s, u/c.cell, u % c.width, (u/c.width) % c.width⟩
def Node.valid (c : Circuit) (h : ℕ) (v : Node) := v.w < 3^h ∧ v.i < c.g.κ ∧ v.j < c.g.κ
noncomputable def sites : Finset State := by classical exact {A,C,B,D}
def steps : Finset Move := {Z,U,W}
noncomputable def blocks (c : Circuit) (h : ℕ) := sites ×ˢ Finset.range (c.cell*3^h)

variable {c : Circuit} {n i j h k t : ℕ} {v : Node} {x y : Sample} {l r : List Move}
  {a : Move}

lemma sites_mem (s : State) : s ∈ sites := by
  classical
  cases s <;> simp [sites]
lemma steps_mem (b : Move) : b ∈ steps := by cases b <;> simp [steps]
lemma steps_sum (f : Move → ℕ) : ∑ a ∈ steps, f a = f Z + f U + f W := by
  simp [steps,add_assoc]
lemma sites_sum (f : State → ℕ) : ∑ s ∈ sites, f s = f A + f C + f B + f D := by
  classical
  simp [sites,add_assoc]

lemma Node.valid.loc (hv : v.valid c h) :
    c.locate v.s (c.idx v.w v.i v.j) = v := by
  have hp : c.width > 0 := Nat.succ_pos _
  have hq : c.cell > 0 := Nat.mul_pos hp hp
  have hj := wi hv.2.2
  have hi := wi hv.2.1
  have hu : c.idx v.w v.i v.j / c.cell = v.w := by
    rw [idx_cell,Nat.mul_add_div hq,Nat.div_eq_of_lt (slot_lt hv.2.1 hv.2.2),add_zero]
  rw [locate,hu,idx,Nat.mul_add_mod,Nat.mod_eq_of_lt hi,Nat.mul_add_div hp,
    Nat.div_eq_of_lt hi,add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt hj]

lemma Node.valid.in_blocks (hv : v.valid c h) : v.key c ∈ c.blocks h := by
  exact Finset.mem_product.mpr ⟨sites_mem _,Finset.mem_range.mpr (idx_lt hv.2.1 hv.2.2 hv.1)⟩

lemma GoodAt.valid (hx : c.GoodAt n k x) (hh : h ≤ k) : (x.initialSegment h).valid c h := by
  have hu := number_lt (x.l.take h)
  rw [List.length_take,hx.1,min_eq_left hh] at hu
  exact ⟨hu,hx.2.bounds.1,hx.2.bounds.2.1⟩

lemma number_inj (hlen : l.length = r.length) (he : number l = number r) : l = r := by
  induction l generalizing r with
  | nil => exact (List.eq_nil_of_length_eq_zero hlen.symm).symm
  | cons a l ih =>
    cases r with
    | nil => simp at hlen
    | cons b r =>
      replace hlen := Nat.succ.inj hlen
      rw [number,number,hlen] at he
      have hh := congrArg (· % 3^r.length) he
      have hl : number l < 3^r.length := hlen ▸ number_lt l
      rw [Nat.mul_add_mod,Nat.mul_add_mod,Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt (number_lt _)] at hh
      rw [hh] at he
      have hb := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3^r.length)
        (Nat.add_right_cancel he)
      have ht : a=b := by cases a <;> cases b <;> first | rfl | contradiction
      rw [ht,ih hlen hh]

lemma GoodAt.inj (hx : c.GoodAt n k x) (hy : c.GoodAt n k y)
    (he : (x.initialSegment k).key c = (y.initialSegment k).key c) : x = y := by
  have hd := congrArg (fun u => c.locate u.1 u.2) he
  simp only [Node.key] at hd
  rw [(hx.valid le_rfl).loc,(hy.valid le_rfl).loc] at hd
  have hxl := hx.1
  have hyl := hy.1
  cases x; cases y
  simp only [Sample.initialSegment,List.take_of_length_le hxl.le,List.take_of_length_le hyl.le,
    Node.mk.injEq] at hd
  exact Sample.mk.injEq .. |>.mpr ⟨hd.1,number_inj (hxl.trans hyl.symm) hd.2.1,hd.2.2⟩

lemma finite_good (c : Circuit) (n k : ℕ) : {x | c.GoodAt n k x}.Finite := by
  refine Set.Finite.of_finite_image (f:=fun x : Sample => (x.initialSegment k).key c)
    ((c.blocks k).finite_toSet.subset ?_) (fun _ hx _ hy => GoodAt.inj hx hy)
  rintro _ ⟨x,hx,rfl⟩
  exact (GoodAt.valid hx le_rfl).in_blocks

noncomputable def samples (c : Circuit) (n k : ℕ) := (finite_good c n k).toFinset

lemma in_samples : x ∈ c.samples n k ↔ c.GoodAt n k x := Set.Finite.mem_toFinset _

lemma GoodAt.shift (hx : c.GoodAt n (k+1) x) (hc : c.Sound n) :
    c.GoodAt n k (x.shift c) := by
  obtain ⟨s,_|⟨a,l⟩,i,j⟩ := x
  · exact absurd hx.1 (Nat.succ_ne_zero _).symm
  exact ⟨Nat.succ.inj hx.1,hx.2.forward hc⟩

lemma GoodAt.seen (hx : c.GoodAt n k x) (h : ℕ) : c.Seen n x.s (x.l.take h) x.i x.j := by
  obtain ⟨_,v,hv,hs,hl⟩ := hx
  exact ⟨v,hv.take h,hs,hl⟩

lemma GoodAt.unshift (hx : c.GoodAt n (k+1) x) (hc : c.Sound n) :
    x = ⟨Site.prior (x.shift c).s x.head, x.head::(x.shift c).l,
        Net.map (c.r x.head) (Net.map c.k (x.shift c).i),
        Net.map (c.r x.head) (Net.map c.k (x.shift c).j)⟩ := by
  obtain ⟨s,_|⟨a,l⟩,i,j⟩ := x
  · exact absurd hx.1 (Nat.succ_ne_zero _).symm
  obtain ⟨hi,hj,_⟩ := hx.2.bounds
  simp only [Sample.head,Sample.shift,List.headD_cons,List.tail_cons,
    Site.prior_advance,hc.bwd _ hi,hc.bwd _ hj]

lemma sum_injection {α β : Type} {S : Finset α} {T : Finset β} {f : α → ℕ} {g : β → ℕ}
    (m : α → β) (hs : ∀ x ∈ S, m x ∈ T) (hi : Set.InjOn m ↑S)
    (hw : ∀ x ∈ S, f x ≤ g (m x)) : ∑ x ∈ S, f x ≤ ∑ y ∈ T, g y := by
  classical
  calc ∑ x ∈ S, f x
    _ ≤ ∑ x ∈ S, g (m x) := Finset.sum_le_sum hw
    _ = ∑ y ∈ S.image m, g y := (Finset.sum_image hi).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr hs)

end Polygonal456.PlaneTest.Circuit
end

section
/-! The three predecessor masks. Weighted counting of preimages of
the shift map uses only the first few letters of the shifted word. -/

namespace Polygonal456.PlaneTest.Circuit
open Polygonal345 Plane Grid Route State Move Sky Wire
open Chart (byKey byKey_eq)

def chunk (d x : ℕ) := byKey fun i => slice x (27*d) i
def entry (d x : ℕ) := byKey fun i => slice (chunk d x (i/27)) d (i % 27)

def fetch (d : ℕ) (E : Array) : State → ℕ → ℕ
  | A => entry d (E A)
  | C => entry d (E C)
  | B => entry d (E B)
  | D => entry d (E D)

def lookupBit (c : Circuit) (E : Array) (s : State) (w i j : ℕ) :=
  (fetch c.cell E s w).testBit (c.slot i j)

def fromSide (c : Circuit) (d : ℕ) (E : Array) (a : Move) : Array :=
  store fun s => c.reverse d (c.rotate a d (c.sub d (E (Site.prior s a)) a))

abbrev Triple := Move → Array
def fronts (c : Circuit) (h : ℕ) (E : Array) : Triple
  | Z => c.fromSide (3^h) E Z
  | U => c.fromSide (3^h) E U
  | W => c.fromSide (3^h) E W

def Node.parent (c : Circuit) (h : ℕ) (v : Node) (a : Move) : Node :=
  ⟨Site.prior v.s a,3^(h-1)*code a+v.w/3, c.g.pull v.i a, c.g.pull v.j a⟩

def incoming (c : Circuit) (P : Triple) (v : Node) (a : Move) :=
  c.lookupBit (P a) v.s v.w v.i v.j

def triple (f : Move → ℕ) := Nat.add (Nat.add (f Z) (f U)) (f W)
def addParents (c : Circuit) (h : ℕ) (P : Triple) (f : Node → ℕ) (v : Node) :=
  triple fun a => if c.incoming P v a then f (v.parent c h a) else 0
def parents (c : Circuit) (h : ℕ) (P : Triple) : ℕ → Node → ℕ
  | 0,_ => 1
  | q+1,v => max 1 (c.addParents h P (c.parents h P q) v)

variable {c : Circuit} {h k i j n w : ℕ} {E : Array} {s : State} {x : Sample} {a : Move}

lemma entry_at (d x i j : ℕ) (hj : j < d) :
    hit (entry d x i) j ↔ hit x (d*i+j) := by
  rw [entry,byKey_eq,chunk,byKey_eq,slice_iff,slice_iff]
  have hi : i % 27 < 27 := Nat.mod_lt _ (by decide)
  have hm : d * (i % 27) + j < 27*d := by rw [mul_comm 27];exact offset_lt hi hj
  rw [show 27*d*(i/27)+(d*(i % 27)+j) = d*i+j by
    rw [← add_assoc,mul_comm 27,mul_assoc,← mul_add,Nat.div_add_mod]]
  simp only [hm,hj,and_true]

lemma lookup_at (E : Array) (s : State) (w : ℕ) (hi : i < c.g.κ) (hj : j < c.g.κ) :
    c.lookupBit E s w i j = true ↔ hit (E s) (c.idx w i j) := by
  rw [idx_cell]
  cases s <;> exact entry_at _ _ _ _ (slot_lt hi hj)

lemma fronts_eq (c : Circuit) (h : ℕ) (E : Array) (a : Move) :
    c.fronts h E a = c.fromSide (3^h) E a := by cases a <;> rfl

def Invertible (c : Circuit) := ∀ i, i < c.g.κ → ∀ a, c.g.pull (c.next i a) a = i

lemma invertible (hc : c.Sound n) (hf : c.g.fast = true) : c.Invertible := by
  simp only [Panel.fast,Panel.checks,Panel.movesTest,Bool.and_eq_true,moves_iff,beq_iff_eq,
    List.all_eq_true,List.mem_range,decide_eq_true_eq] at hf
  intro i hi a
  have hh := ((hf.2 i hi).1.1.2 a).2
  rwa [hc.succ hi] at hh

lemma GoodAt.arrival (hx : c.GoodAt n (k+1) x) (hc : c.Sound n) (hh : h ≤ k)
    (he : c.All n (h+1) E) :
    c.incoming (c.fronts h E) ((x.shift c).initialSegment h) x.head = true := by
  obtain ⟨s,_|⟨a,l⟩,i,j⟩ := x
  · exact absurd hx.1 (Nat.succ_ne_zero _).symm
  have hl : l.length = k := Nat.succ.inj hx.1
  obtain ⟨hi,hj,_⟩ := hx.2.bounds
  change i < c.g.κ at hi
  change j < c.g.κ at hj
  have hu := hc.goes _ hi a
  have hv := hc.goes _ hj a
  have ht : (l.take h).length = h := by rw [List.length_take,hl,min_eq_left hh]
  have hw : number (l.take h) < 3^h := (number_lt _).trans_le (le_of_eq (congrArg (fun z => 3^z) ht))
  have hf := he (by simp only [List.take_succ_cons,List.length_cons,ht]) (hx.seen (h+1))
  change hit (E s) (c.idx (number (a::l.take h)) i j) at hf
  rw [number,ht] at hf
  change c.lookupBit (c.fronts h E a) (advance s a) (number (l.take h)) (c.next i a) (c.next j a) = true
  rw [lookup_at _ _ _ hu hv,fronts_eq,fromSide,store_eq,Site.prior_advance,hit,
    hc.reverse hw hu hv,hc.rotate hw (hc.pull _ hu) (hc.pull _ hv),hc.bwd _ hi,hc.bwd _ hj]
  exact sub_get hi hj hw hf

lemma GoodAt.parent (hx : c.GoodAt n (k+1) x) (hc : c.Invertible) (hh : h ≤ k) (hp : 0 < h) :
    ((x.shift c).initialSegment h).parent c h x.head = x.initialSegment h := by
  obtain ⟨s,_|⟨a,l⟩,i,j⟩ := x
  · exact absurd hx.1 (Nat.succ_ne_zero _).symm
  have hl : l.length = k := Nat.succ.inj hx.1
  obtain ⟨hi,hj,_⟩ := hx.2.bounds
  cases h with
  | zero => omega
  | succ h =>
    have ht : h < l.length := hl.symm ▸ hh
    have hu : (l.take h).length = h := by rw [List.length_take,min_eq_left ht.le]
    simp only [Sample.head,Sample.initialSegment,Sample.shift,List.headD_cons,List.tail_cons,
      Node.parent,Site.prior_advance,hc _ hi,hc _ hj,List.take_succ_cons,Nat.add_sub_cancel,
      List.take_succ_eq_append_getElem ht,number_last,Nat.mul_add_div (by decide : 3 > 0),
      Nat.div_eq_of_lt (code_lt _),add_zero,number,hu]

lemma parent_weight (hc : c.Sound n) (hd : c.Invertible) (hh : h ≤ k) (hp : 0 < h)
    (he : c.All n (h+1) E) (f : Node → ℕ) :
    ∑ x ∈ c.samples n (k+1), f (x.initialSegment h) ≤
      ∑ x ∈ c.samples n k, c.addParents h (c.fronts h E) f (x.initialSegment h) := by
  let g (u : Sample × Move) := if c.incoming (c.fronts h E) (u.1.initialSegment h) u.2
    then f ((u.1.initialSegment h).parent c h u.2) else 0
  have hb : ∑ u ∈ c.samples n k ×ˢ steps, g u =
      ∑ x ∈ c.samples n k, c.addParents h (c.fronts h E) f (x.initialSegment h) := by
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro x _
    rw [steps_sum];rfl
  rw [← hb]
  apply sum_injection (fun x : Sample => (x.shift c,x.head))
  · intro x hx
    exact Finset.mem_product.mpr ⟨in_samples.mpr ((in_samples.mp hx).shift hc),steps_mem _⟩
  · intro x hx y hy hxy
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hxy
    exact ((in_samples.mp hx).unshift hc).trans (by rw [h₁,h₂];exact ((in_samples.mp hy).unshift hc).symm)
  intro x hx
  have hx := in_samples.mp hx
  simp only [g,hx.arrival hc hh he,ite_true,hx.parent hd hh hp,le_refl]

end Polygonal456.PlaneTest.Circuit
end

section
/-! A bound on five successive backward steps is needed only on the
vertices having at least two predecessors. -/

namespace Polygonal456.PlaneTest.Circuit
open Polygonal345 Plane Grid Route State Move Sky Wire

def forks (P : Triple) (s : State) :=
  (P Z s &&& P U s) ||| ((P Z s ||| P U s) &&& P W s)
def full (P : Triple) (s : State) := P Z s &&& P U s &&& P W s

def Bound (c : Circuit) (h : ℕ) (P : Triple) := ∀ v : Node, v.valid c h →
  hit (forks P v.s) (c.idx v.w v.i v.j) → c.parents h P 5 v ≤ 14

variable {c : Circuit} {n h k q d i : ℕ} {v : Node} {P : Triple} {E : Array}

lemma pull_lt (hc : c.Sound n) (hd : c.Invertible) (hi : i < c.g.κ) (a : Move) :
    c.g.pull i a < c.g.κ := by
  obtain ⟨r,hr,rfl⟩ := hc.onto hi a
  rwa [hd _ hr]

lemma Node.valid.parent (hv : v.valid c h) (hc : c.Sound n) (hd : c.Invertible)
    (hp : 0 < h) (a : Move) : (v.parent c h a).valid c h := by
  refine ⟨?_,pull_lt hc hd hv.2.1 a,pull_lt hc hd hv.2.2 a⟩
  obtain _|h := h
  · omega
  have hw := hv.1
  rw [pow_succ] at hw ⊢
  exact offset_lt (code_lt a) ((Nat.div_lt_iff_lt_mul (by decide : 0 < 3)).mpr hw)

lemma parents_mono (c : Circuit) (h : ℕ) (P : Triple) (v : Node) {q d : ℕ} (hq : q ≤ d) :
    c.parents h P q v ≤ c.parents h P d v := by
  induction d generalizing q v with
  | zero => exact le_of_eq (by rw [Nat.eq_zero_of_le_zero hq])
  | succ d ih =>
    rw [parents]
    cases q with
    | zero => rw [parents];exact le_max_left _ _
    | succ q =>
      rw [parents]
      apply max_le_max le_rfl
      have he (a : Move) :
          (if c.incoming P v a then c.parents h P q (v.parent c h a) else 0) ≤
          (if c.incoming P v a then c.parents h P d (v.parent c h a) else 0) := by
        split
        · exact ih _ (Nat.le_of_succ_le_succ hq)
        exact le_rfl
      exact Nat.add_le_add (Nat.add_le_add (he Z) (he U)) (he W)

lemma fork_at (hv : v.valid c h) (P : Triple) :
    hit (forks P v.s) (c.idx v.w v.i v.j) ↔
      c.incoming P v Z = true ∧ c.incoming P v U = true ∨
      (c.incoming P v Z = true ∨ c.incoming P v U = true) ∧ c.incoming P v W = true := by
  simp only [forks,or_iff,and_iff,incoming,lookup_at _ _ _ hv.2.1 hv.2.2]
lemma full_at (hv : v.valid c h) (P : Triple) :
    hit (full P v.s) (c.idx v.w v.i v.j) ↔
      (c.incoming P v Z = true ∧ c.incoming P v U = true) ∧ c.incoming P v W = true := by
  simp only [full,and_iff,incoming,lookup_at _ _ _ hv.2.1 hv.2.2]

lemma no_fork (hv : v.valid c h) (hf : ¬ hit (forks P v.s) (c.idx v.w v.i v.j))
    (f : Node → ℕ) (ha : ∀ a, f (v.parent c h a) ≤ 14) : c.addParents h P f v ≤ 14 := by
  rw [fork_at hv] at hf
  have hz := ha Z
  have hu := ha U
  have hw := ha W
  unfold addParents triple
  cases h₁ : c.incoming P v Z <;> cases h₂ : c.incoming P v U <;> cases h₃ : c.incoming P v W <;>
    simp [h₁,h₂,h₃,hz,hu,hw] at hf ⊢

lemma Bound.all (hb : c.Bound h P) (hc : c.Sound n) (hd : c.Invertible) (hp : 0 < h)
    (hv : v.valid c h) (hq : q ≤ 5) : c.parents h P q v ≤ 14 := by
  induction q generalizing v with
  | zero => exact Nat.le_succ_of_le (Nat.le_succ_of_le (by decide : 1 ≤ 12))
  | succ q ih =>
    by_cases hf : hit (forks P v.s) (c.idx v.w v.i v.j)
    · exact (parents_mono c h P v hq).trans (hb v hv hf)
    rw [parents]
    exact max_le (by decide) (no_fork hv hf _ fun a => ih (hv.parent hc hd hp a) (by omega))

lemma parents_iter (hc : c.Sound n) (hd : c.Invertible) (hh : h ≤ k) (hp : 0 < h)
    (he : c.All n (h+1) E) (q : ℕ) :
    (c.samples n (k+q)).card ≤
      ∑ x ∈ c.samples n k, c.parents h (c.fronts h E) q (x.initialSegment h) := by
  induction q generalizing k with
  | zero => simp [parents]
  | succ q ih =>
    rw [show k+(q+1) = k+1+q by omega]
    refine (ih (k:=k+1) (by omega)).trans ((parent_weight hc hd hh hp he _).trans ?_)
    apply Finset.sum_le_sum
    intro x _
    rw [parents]
    exact le_max_right _ _

lemma grow (hc : c.Sound n) (hd : c.Invertible) (hh : h ≤ k) (hp : 0 < h)
    (he : c.All n (h+1) E) (hb : c.Bound h (c.fronts h E)) :
    (c.samples n (k+5)).card ≤ (c.samples n k).card*14 := by
  apply (parents_iter hc hd hh hp he 5).trans
  calc _
    _ ≤ ∑ _ ∈ c.samples n k, 14 :=
      Finset.sum_le_sum fun _ hx => hb.all hc hd hp ((in_samples.mp hx).valid hh) le_rfl
    _ = _ := by simp

end Polygonal456.PlaneTest.Circuit
end

section
/-! Count all possible continuations from a branch vertex, with
one test per outgoing edge. -/

namespace Polygonal456.PlaneTest.Circuit
open Polygonal345 Plane Grid Route State Move Sky Wire

def Node.first (h : ℕ) (v : Node) := letter (v.w / (3^(h-1)))
def Node.child (c : Circuit) (h : ℕ) (v : Node) (a : Move) : Node :=
  let b := v.first h
  ⟨advance v.s b,(3*v.w + code a) % (3^h),c.next v.i b,c.next v.j b⟩
def outgoing (c : Circuit) (E : Array) (v : Node) (a : Move) :=
  c.lookupBit E v.s (3*v.w + code a) v.i v.j
def fee (c : Circuit) (h : ℕ) (E : Array) : ℕ → Node → ℕ
  | 0,_ => 0
  | t+1,v => triple fun a => if c.outgoing E v a then 1+c.fee h E t (v.child c h a) else 0

def Sample.follows (h : ℕ) (x : Sample) := (x.l.drop h).headD Z
noncomputable def group (c : Circuit) (n h q : ℕ) (v : Node) := by
  classical
  exact (c.samples n (h+q)).filter fun x => x.initialSegment h = v

variable {c : Circuit} {n h k q i j : ℕ} {v : Node} {a : Move} {s : State} {l : List Move}
  {E : Array} {x y : Sample}

lemma group_mem : x ∈ c.group n h q v ↔ c.GoodAt n (h+q) x ∧ x.initialSegment h = v := by
  classical
  simp only [group,Finset.mem_filter,in_samples]

lemma group_zero (c : Circuit) (n h : ℕ) (v : Node) : (c.group n h 0 v).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx,he⟩ := group_mem.mp hx
  obtain ⟨hy,he'⟩ := group_mem.mp hy
  exact hx.inj hy (congrArg (Node.key c) (he.trans he'.symm))

lemma letter_code (a : Move) : letter (code a) = a := by cases a <;> rfl

lemma GoodAt.head (hx : c.GoodAt n k x) (hh : h ≤ k) (hp : 0 < h) :
    (x.initialSegment h).first h = x.head := by
  obtain ⟨s,l,i,j⟩ := x
  have hx' : l.length = k := hx.1
  cases h with
  | zero => omega
  | succ h =>
    cases l with
    | nil => simp at hx';omega
    | cons a l =>
      have hl : h ≤ l.length := by simp at hx';omega
      have ht : (l.take h).length = h := by simp [min_eq_left hl]
      simp only [Sample.initialSegment,Sample.head,Node.first,List.headD_cons,List.take_succ_cons,
        number,Nat.add_sub_cancel]
      rw [← ht, show l.take (l.take h).length = l.take h by rw [ht]]
      rw [Nat.mul_add_div (by positivity),Nat.div_eq_of_lt (number_lt _),add_zero,letter_code]

lemma GoodAt.follows (hx : c.GoodAt n k x) (hl : h < k) :
    x.l.take (h+1) = x.l.take h ++ [x.follows h] := by
  have ht : h < x.l.length := hx.1.symm ▸ hl
  rw [Sample.follows,List.drop_eq_getElem_cons ht,List.headD_cons,
    List.take_succ_eq_append_getElem ht]

lemma GoodAt.edge (hx : c.GoodAt n k x) (hl : h < k) (he : c.All n (h+1) E) :
    c.outgoing E (x.initialSegment h) (x.follows h) = true := by
  have ht := he (by rw [List.length_take,hx.1,min_eq_left hl]) (hx.seen (h+1))
  rw [hx.follows hl,number_last] at ht
  exact (lookup_at _ _ _ hx.2.bounds.1 hx.2.bounds.2.1).mpr ht

lemma GoodAt.child (hx : c.GoodAt n k x) (hl : h < k) (hp : 0 < h) :
    (x.initialSegment h).child c h (x.follows h) = (x.shift c).initialSegment h := by
  have hf := congrArg number (hx.follows hl)
  rw [number_last] at hf
  simp only [Node.child,hx.head hl.le hp]
  simp only [Sample.initialSegment,Sample.shift,← hf,Node.mk.injEq,
    true_and,and_true]
  obtain ⟨s,l,i,j⟩ := x
  have hlen : l.length = k := hx.1
  cases l with
  | nil => simp at hlen;omega
  | cons a l =>
    have ht : h ≤ l.length := by simp at hlen;omega
    have hu : (l.take h).length = h := by rw [List.length_take,min_eq_left ht]
    have hb := number_lt (l.take h)
    rw [hu] at hb
    simp only [List.take_succ_cons,number,hu,Nat.mul_add_mod,Nat.mod_eq_of_lt hb,List.tail_cons]

lemma group_step (hc : c.Sound n) (hp : 0 < h) (he : c.All n (h+1) E) (q : ℕ) (v : Node) :
    (c.group n h (q+1) v).card ≤ ∑ a ∈ steps,
      if c.outgoing E v a then (c.group n h q (v.child c h a)).card else 0 := by
  rw [Finset.card_eq_sum_ones,← Finset.sum_fiberwise_of_maps_to
    (g:=Sample.follows h) (t:=steps) (fun _ _ => steps_mem _)]
  apply Finset.sum_le_sum
  intro a _
  rw [← Finset.card_eq_sum_ones]
  have hf (x : Sample) (hx : x ∈ c.group n h (q+1) v) (ha : x.follows h = a) :
      c.outgoing E v a = true ∧ x.shift c ∈ c.group n h q (v.child c h a) := by
    obtain ⟨hvalid,rfl⟩ := group_mem.mp hx
    rw [← ha]
    exact ⟨hvalid.edge (by omega) he,group_mem.mpr ⟨hvalid.shift hc,(hvalid.child (by omega) hp).symm⟩⟩
  split
  · apply Finset.card_le_card_of_injOn (fun x : Sample => x.shift c)
    · intro x hx
      obtain ⟨hx,ha⟩ := Finset.mem_filter.mp hx
      exact (hf x hx ha).2
    intro x hx y hy hxy
    obtain ⟨hx,hvx⟩ := group_mem.mp (Finset.mem_filter.mp hx).1
    obtain ⟨hy,hvy⟩ := group_mem.mp (Finset.mem_filter.mp hy).1
    have ht : x.head = y.head := by rw [← hx.head (by omega : h ≤ _) hp,
      ← hy.head (by omega : h ≤ _) hp,hvx,hvy]
    change x.shift c = y.shift c at hxy
    exact (hx.unshift hc).trans (by rw [hxy,ht];exact (hy.unshift hc).symm)
  · rename_i hfalse
    rw [Nat.le_zero,Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨hx,ha⟩ := Finset.mem_filter.mp hx
    exact hfalse (hf x hx ha).1

lemma group_sum (hc : c.Sound n) (hp : 0 < h) (he : c.All n (h+1) E) (t : ℕ) (v : Node) :
    ∑ q ∈ Finset.range t, (c.group n h (q+1) v).card ≤ c.fee h E t v := by
  induction t generalizing v with
  | zero => simp [fee]
  | succ t ih =>
    refine (Finset.sum_le_sum (s:=Finset.range (t+1)) fun q _ => group_step hc hp he q v).trans ?_
    rw [Finset.sum_comm,fee]
    have hm (f : Move → ℕ) : triple f = ∑ a ∈ steps, f a := (steps_sum _).symm
    rw [hm]
    apply Finset.sum_le_sum
    intro a _
    split
    · rename_i ha
      rw [Finset.sum_range_succ']
      exact (Nat.add_le_add (ih _) (group_zero _ _ _ _)).trans_eq (add_comm _ _)
    · rename_i ha
      simp

end Polygonal456.PlaneTest.Circuit
end

section
/-! A telescoping estimate. Each incoming edge after the first is
charged for the possible continuations from its endpoint. -/

noncomputable section
namespace Polygonal456.PlaneTest.Circuit
open Polygonal345 Plane Grid Route State Move Sky Wire

def charge (c : Circuit) (M : Array) (v : Node) : ℕ :=
  if (M v.s).testBit (c.idx v.w v.i v.j) then 1 else 0

def bill (c : Circuit) (h : ℕ) (M : Array) (f : Node → ℕ) : ℕ :=
  ∑ u ∈ c.blocks h, if (M u.1).testBit u.2 then f (c.locate u.1 u.2) else 0

def addOn (c : Circuit) (n h : ℕ) (M : Array) (q : ℕ) :=
  ∑ x ∈ c.samples n (h+(q+1)), c.charge M (x.initialSegment h)

variable {c : Circuit} {n h k : ℕ} {v : Node} {P : Triple} {E : Array}

lemma bill_le (c : Circuit) (h : ℕ) (M : Array) {f g : Node → ℕ}
    (hle : ∀ v, f v ≤ g v) : c.bill h M f ≤ c.bill h M g := by
  apply Finset.sum_le_sum
  intro u _
  split
  · exact hle _
  exact le_rfl

lemma start_le (he : c.All n k E) : (c.samples n k).card ≤ c.bill k E (fun _ => 1) := by
  rw [Finset.card_eq_sum_ones,bill]
  apply sum_injection (fun x : Sample => (x.initialSegment k).key c)
  · intro x hx
    exact ((in_samples.mp hx).valid le_rfl).in_blocks
  · intro x hx y hy hxy
    exact (in_samples.mp hx).inj (in_samples.mp hy) hxy
  intro x hx
  have hx := in_samples.mp hx
  have ha := he hx.1 hx.2
  simp only [Sample.initialSegment,Node.key,List.take_of_length_le hx.1.le,show
    (E x.s).testBit (c.idx (number x.l) x.i x.j) = true from ha,ite_true,le_refl]

lemma addOn_le (c : Circuit) (n h : ℕ) (M : Array) (q : ℕ) :
    c.addOn n h M q ≤ c.bill h M (fun v => (c.group n h (q+1) v).card) := by
  classical
  have ht (x : Sample) (hx : x ∈ c.samples n (h+(q+1))) : (x.initialSegment h).key c ∈ c.blocks h :=
    ((in_samples.mp hx).valid (Nat.le_add_right ..)).in_blocks
  rw [addOn,← Finset.sum_fiberwise_of_maps_to (g:=fun x : Sample => (x.initialSegment h).key c) ht,bill]
  apply Finset.sum_le_sum
  intro u _
  let hu := fun x : Sample => (x.initialSegment h).key c = u
  split
  · rename_i ha
    have hs : (c.samples n (h+(q+1))).filter hu ⊆ c.group n h (q+1) (c.locate u.1 u.2) := by
      intro x hx
      obtain ⟨hx,he⟩ := Finset.mem_filter.mp hx
      have hv := (in_samples.mp hx).valid (Nat.le_add_right h (q+1))
      refine group_mem.mpr ⟨in_samples.mp hx,?_⟩
      change (x.initialSegment h).key c = u at he
      rw [← he];exact hv.loc.symm
    refine (show _ ≤ ((c.samples n (h+(q+1))).filter hu).card from ?_).trans (Finset.card_le_card hs)
    rw [Finset.card_eq_sum_ones]
    apply Finset.sum_le_sum
    intro x _
    unfold charge
    split <;> decide
  · rename_i ha
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro x hx
    have he := (Finset.mem_filter.mp hx).2
    rw [← he] at ha
    exact ite_eq_right ha

lemma addOn_sum (hc : c.Sound n) (hp : 0 < h) (he : c.All n (h+1) E)
    (M : Array) (t : ℕ) :
    ∑ q ∈ Finset.range t, c.addOn n h M q ≤ c.bill h M (c.fee h E t) := by
  refine (Finset.sum_le_sum (s:=Finset.range t) fun q _ => addOn_le c n h M q).trans ?_
  unfold bill
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro u _
  split
  · exact group_sum hc hp he t _
  simp

lemma num_parents (hv : v.valid c h) (P : Triple) :
    c.addParents h P (fun _ => 1) v ≤ 1+c.charge (forks P) v+c.charge (full P) v := by
  have hf := fork_at hv P
  have hg := full_at hv P
  unfold hit at hf hg
  unfold charge addParents triple
  simp only [hf,hg]
  cases c.incoming P v Z <;> cases c.incoming P v U <;> cases c.incoming P v W <;> decide

lemma grow_one (hc : c.Sound n) (hd : c.Invertible) (hp : 0 < h) (he : c.All n (h+1) E)
    (q : ℕ) :
    (c.samples n (h+(q+1)+1)).card ≤ (c.samples n (h+(q+1))).card +
      c.addOn n h (forks (c.fronts h E)) q + c.addOn n h (full (c.fronts h E)) q := by
  have hh := Nat.le_add_right h (q+1)
  have hw := parent_weight hc hd hh hp he (fun _ => 1)
  rw [Finset.card_eq_sum_ones,addOn,addOn,Finset.card_eq_sum_ones,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact hw.trans (Finset.sum_le_sum fun _ hx => num_parents ((in_samples.mp hx).valid hh) _)

lemma telescope (hc : c.Sound n) (hd : c.Invertible) (hp : 0 < h) (he : c.All n (h+1) E)
    (t : ℕ) :
    (c.samples n (h+1+t)).card ≤ (c.samples n (h+1)).card +
      (∑ q ∈ Finset.range t, c.addOn n h (forks (c.fronts h E)) q) +
      (∑ q ∈ Finset.range t, c.addOn n h (full (c.fronts h E)) q) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    have ht := grow_one hc hd hp he t
    rw [show h+(t+1) = h+1+t by omega] at ht
    exact ht.trans ((Nat.add_le_add_right (Nat.add_le_add_right ih _) _).trans_eq (by ac_rfl))

lemma first_bound (hc : c.Sound n) (hd : c.Invertible) (hp : 0 < h) (he : c.All n (h+1) E)
    (t : ℕ) :
    (c.samples n (h+1+t)).card ≤ c.bill (h+1) E (fun _ => 1) +
      c.bill h (forks (c.fronts h E)) (c.fee h E t) +
      c.bill h (full (c.fronts h E)) (c.fee h E t) :=
  (telescope hc hd hp he t).trans
    (Nat.add_le_add (Nat.add_le_add (start_le he) (addOn_sum hc hp he _ _)) (addOn_sum hc hp he _ _))

end Polygonal456.PlaneTest.Circuit
end
end

section
/-! Binary subdivision visits just the nonempty parts of a bit set. -/

namespace Polygonal456.PlaneTest.Circuit
open Polygonal345 Plane Grid Route State Move Sky Wire Finset

def visit (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,i,x => if x == 0 then 0 else f i
  | d+1,i,x => if x == 0 then 0 else
    let k := 1 <<< d
    Nat.add (visit f d i (Nat.land x (low k))) (visit f d (Nat.add i k) (Nat.shiftRight x k))

def fourSum (f : State → ℕ) := Nat.add (Nat.add (Nat.add (f A) (f C)) (f B)) (f D)

def spend (c : Circuit) (h : ℕ) (M : Array) (f : Node → ℕ) :=
  let r := (c.cell*3^h).log2+1
  fourSum fun s => visit (fun i => f (c.locate s i)) r 0 (M s)

def price (c : Circuit) (h : ℕ) (E : Array) (t : ℕ) (P : Triple) (v : Node) : ℕ :=
  if 14 < c.parents h P 5 v then 16201 else c.fee h E t v

def extras (c : Circuit) (h : ℕ) (E : Array) (t : ℕ) :=
  let P := c.fronts h E
  c.spend h (forks P) (c.price h E t P) + c.spend h (full P) (c.fee h E t)

variable {c : Circuit} {h n d i x k t : ℕ} {M E : Array} {v : Node}

lemma visit_le (f : ℕ → ℕ) (d i x : ℕ) :
    ∑ j ∈ range (2^d), (if x.testBit j then f (i+j) else 0) ≤ visit f d i x := by
  induction d generalizing i x with
  | zero =>
    by_cases hx : x = 0
    · simp [hx,visit]
    simp only [visit,hx,beq_iff_eq,ite_false,pow_zero,sum_range_one,add_zero]
    split <;> omega
  | succ d ih =>
    by_cases hx : x = 0
    · simp [hx,visit]
    rw [visit,ite_eq_right (by simpa using hx : ¬ (x == 0) = true),Nat.one_shiftLeft,
      pow_succ,mul_two,sum_range_add]
    apply Nat.add_le_add
    · refine le_trans (le_of_eq ?_) (ih i (x &&& low (2^d)))
      apply sum_congr rfl
      intro j hj
      rw [Nat.testBit_and,low_iff.mpr (mem_range.mp hj),Bool.and_true]
    · simpa only [Nat.testBit_shiftRight,add_assoc] using! ih (i+2^d) (x >>> (2^d))

lemma bill_spend (c : Circuit) (h : ℕ) (M : Array) (f : Node → ℕ) :
    c.bill h M f ≤ c.spend h M f := by
  simp only [spend]
  rw [bill,blocks,sum_product,show fourSum = (fun g => ∑ s ∈ sites, g s) from
    funext fun g => (sites_sum g).symm]
  apply sum_le_sum
  intro s _
  refine le_trans (sum_le_sum_of_subset (range_mono (Nat.lt_log2_self.le))) ?_
  simpa only [zero_add] using visit_le (fun i => f (c.locate s i)) ((c.cell*3^h).log2+1) 0 (M s)

lemma spend_at (hv : v.valid c h) (hh : hit (M v.s) (c.idx v.w v.i v.j)) (f : Node → ℕ) :
    f v ≤ c.spend h M f := by
  apply le_trans _ (bill_spend ..)
  have hm := single_le_sum (f:=fun u : State × ℕ =>
    if (M u.1).testBit u.2 then f (c.locate u.1 u.2) else 0) (fun _ _ => Nat.zero_le _) hv.in_blocks
  simpa only [Node.key,show (M v.s).testBit (c.idx v.w v.i v.j) = true from hh,ite_true,hv.loc]
    using! hm

lemma extras_bound (hx : c.extras h E t ≤ 16200) : c.Bound h (c.fronts h E) := by
  intro v hv hh
  have hu := spend_at hv hh (c.price h E t (c.fronts h E))
  simp only [extras] at hx
  by_contra! ht
  rw [price,ite_eq_left ht] at hu
  omega

lemma extras_le (hx : c.extras h E t ≤ 16200) :
    c.bill h (forks (c.fronts h E)) (c.fee h E t) +
      c.bill h (full (c.fronts h E)) (c.fee h E t) ≤ c.extras h E t := by
  refine Nat.add_le_add ?_ (bill_spend ..)
  apply le_trans _ (bill_spend ..)
  apply sum_le_sum
  intro u hu
  split
  · rename_i hh
    have ht := single_le_sum (f:=fun z : State × ℕ =>
        if (forks (c.fronts h E) z.1).testBit z.2 then
          c.price h E t (c.fronts h E) (c.locate z.1 z.2) else 0)
        (fun _ _ => Nat.zero_le _) hu
    rw [ite_eq_left hh] at ht
    have hb := ht.trans (bill_spend c h (forks (c.fronts h E)) (c.price h E t (c.fronts h E)))
    have hf := hb.trans ((Nat.le_add_right _ _).trans hx)
    unfold price at hf ⊢
    split
    · rename_i ht
      rw [ite_eq_left ht] at hf
      omega
    exact le_rfl
  exact le_rfl

end Polygonal456.PlaneTest.Circuit
end

section
/-! Sum the set bits by repeated pairwise addition in successively
wider fields. A final reduction modulo 2^32−1 adds the fields. -/

namespace Polygonal456.Pop
open Wire Radix Finset

def fold (n d x : ℕ) :=
  let m := low d * ones (2*d) (n/(2*d))
  (m &&& x) + (m &&& (x >>> d))
def pop (n x : ℕ) :=
  let k := 32*((n+31)/32)
  let y := fold k 1 x
  let z := fold k 2 y
  let t := fold k 4 z
  let f := fold k 8 t
  (fold k 16 f) % 4294967295

def count (x d i : ℕ) := ∑ j ∈ range d, selected x (d*i+j)
def Packed (n x d u : ℕ) := ∀ i, d*i < n → ∀ j, j < d →
  u.testBit (d*i+j) = (count x d i).toNat.testBit j

variable {n m x u d b i : ℕ}

lemma count_le (x d i : ℕ) : 0 ≤ count x d i ∧ count x d i ≤ d := by
  unfold count
  constructor
  · apply sum_nonneg
    intros;unfold selected;split <;> decide
  refine (sum_le_sum (g:=fun _ => (1:ℤ)) ?_).trans (by simp)
  intros;unfold selected;split <;> decide

lemma count_fits (x d i : ℕ) : 0 ≤ count x d i ∧ count x d i < 2^d :=
  ⟨(count_le x d i).1,(count_le x d i).2.trans_lt (by exact_mod_cast Nat.lt_two_pow_self)⟩

lemma init (n x : ℕ) : Packed n x 1 x := by
  intro i _ j hj
  rw [show j=0 by omega,count,sum_range_one]
  unfold selected
  cases x.testBit (1*i+0) <;> rfl

lemma twice (x d i : ℕ) :
    count x (2*d) i = count x d (2*i+0) + count x d (2*i+1) := by
  simp only [count,two_mul d,sum_range_add,add_zero,add_mul,mul_add,mul_one,add_assoc,
    two_mul i]

lemma one_side (hu : Packed ((2*d)*m) x d u) (hd : 0 < d) (hb : b < 2) :
    ((low d * ones (2*d) m &&& (u >>> (d*b)) : ℕ):ℤ) =
      val (2*d) m (fun i => count x d (2*i+b)) := by
  have hn : 0 < 2*d := by omega
  have hl : low d < 2^(2*d) :=
    (low_lt d).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  apply digit_ext hn
  · intro i _
    exact ⟨(count_le ..).1,(count_fits ..).2.trans_le (pow_le_pow_right₀ (by decide) (by omega))⟩
  · refine Nat.and_le_left.trans_lt ?_
    have hf : good (2*d) m (fun _ => low d) :=
      fun _ _ => ⟨by positivity,by change (low d:ℤ) < 2^(2*d);exact_mod_cast hl⟩
    apply Int.ofNat_lt.mp
    rw [Nat.cast_mul,repunit hn,Radix.mul]
    simp only [mul_one]
    push_cast;exact (bounds hf).2
  intro i hi j hj
  rw [Nat.testBit_and,copy_at hl hn hi hj]
  rcases lt_or_ge j d with ht|ht
  · have hr : d*(2*i+b) < 2*d*m := by
      rw [show 2*d*m = d*(2*m) by ring]
      exact Nat.mul_lt_mul_of_pos_left (by omega) hd
    rw [low_iff.mpr ht,Bool.true_and,Nat.testBit_shiftRight,
      show d*b+(2*d*i+j) = d*(2*i+b)+j by ring,hu _ hr _ ht]
  have hh : (count x d (2*i+b)).toNat < 2^j := by
    apply Int.ofNat_lt.mp
    rw [Int.toNat_of_nonneg (count_fits ..).1]
    push_cast;exact (count_fits ..).2.trans_le (pow_le_pow_right₀ (by decide) ht)
  rw [Nat.testBit_lt_two_pow ((low_lt d).trans_le (Nat.pow_le_pow_right (by decide) ht)),
    Bool.false_and,Nat.testBit_lt_two_pow hh]

lemma combine (hu : Packed n x d u) (hd : 0 < d) (he : n = (2*d)*m) :
    (fold n d u : ℤ) = val (2*d) m (count x (2*d)) := by
  subst n
  rw [fold,Nat.mul_div_cancel_left _ (by omega : 0 < 2*d),Nat.cast_add]
  have h₀ := one_side hu hd (by decide : 0 < 2)
  have h₁ := one_side hu hd (by decide : 1 < 2)
  rw [mul_zero,Nat.shiftRight_zero] at h₀
  rw [mul_one] at h₁
  rw [h₀,h₁,plus]
  exact eqv (fun i _ => (twice x d i).symm)

lemma next (hu : Packed n x d u) (hd : 0 < d) (he : n = (2*d)*m) :
    Packed n x (2*d) (fold n d u) := by
  intro i hi j hj
  have hi' : i < m := lt_of_mul_lt_mul_left (hi.trans_eq he) (Nat.zero_le _)
  have hf : good (2*d) m (count x (2*d)) := fun i _ => count_fits .. 
  simpa only [← combine hu hd he,Int.toNat_natCast] using Radix.bit hf hi' hj

lemma total (x d m : ℕ) : ∑ i ∈ range m, count x d i = count x (d*m) 0 := by
  induction m with
  | zero => simp [count]
  | succ m ih =>
    rw [sum_range_succ,ih]
    simp only [count,mul_zero,zero_add,Nat.mul_succ,sum_range_add]

lemma rem (x m : ℕ) :
    val 32 m (count x 32) ≡ count x (32*m) 0 [ZMOD 4294967295] := by
  rw [← total]
  apply Int.ModEq.sum
  intro i _
  have he : (2:ℤ)^32 ≡ 1 [ZMOD 4294967295] := by decide
  rw [pow_mul]
  simpa only [one_pow,mul_one] using (he.pow i).mul_left (count x 32 i)

lemma eq_pop (x n : ℕ) (hn : n ≤ 1000000000) :
    (pop n x : ℤ) = count x (32*((n+31)/32)) 0 := by
  let m := (n+31)/32
  have ha := next (init (32*m) x) (by decide) (m:=16*m) (by ring)
  have hb := next ha (by decide) (m:=8*m) (by ring)
  have hc := next hb (by decide) (m:=4*m) (by ring)
  have hd := next hc (by decide) (m:=2*m) (by ring)
  have he := combine hd (by decide) (m:=m) (by ring)
  unfold pop
  dsimp only
  rw [Int.natCast_emod,he]
  have hu := count_le x (32*m) 0
  exact (show val 32 m (count x 32) % 4294967295 = count x (32*m) 0 % 4294967295 from
    rem x m).trans (Int.emod_eq_of_lt hu.1 (hu.2.trans_lt (by unfold m;omega)))

lemma le_pop (n x : ℕ) (hn : n ≤ 1000000000) :
    ∑ i ∈ range n, (if x.testBit i then 1 else 0 : ℕ) ≤ pop n x := by
  apply Int.ofNat_le.mp
  rw [eq_pop _ _ hn,count]
  simp only [mul_zero,zero_add,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
    (fun _ _ _ => by split <;> decide)

end Polygonal456.Pop
end

section
/-! The entire numerical test on a surviving set of edges. -/

namespace Polygonal456.PlaneTest.Circuit
open Route State Move Sky Wire Finset Pop

def census (c : Circuit) (k : ℕ) (E : Array) :=
  fourSum (fun s => pop (c.cell*3^k) (E s))

def test (c : Circuit) (h : ℕ) (E : Array) :=
  c.census (h+1) E + c.extras h E (21-h)

def Sparse (c : Circuit) (n : ℕ) := ∀ j : ℕ, (c.samples n (22+5*j)).card ≤ 16200*14^j

variable {c : Circuit} {n h k t : ℕ} {u : Net} {E : Array}

lemma census_le (c : Circuit) (k : ℕ) (E : Array) (hk : c.cell*3^k ≤ 1000000000) :
    c.bill k E (fun _ => 1) ≤ c.census k E := by
  rw [bill,blocks,sum_product,census,show fourSum = (fun g => ∑ s ∈ sites, g s) from
    funext fun g => (sites_sum g).symm]
  exact sum_le_sum (fun s _ => le_pop _ (E s) hk)

lemma test_ok (hc : c.Sound n) (hd : c.Invertible) (hp : 0 < h) (hl : h ≤ 21)
    (hk : c.cell*3^(h+1) ≤ 1000000000) (he : c.All n (h+1) E) (ht : c.test h E ≤ 16200) :
    c.Sparse n := by
  have hx : c.extras h E (21-h) ≤ 16200 := (Nat.le_add_left ..).trans ht
  intro j
  induction j with
  | zero =>
    rw [pow_zero,mul_one,mul_zero,add_zero,show 22 = h+1+(21-h) by omega]
    refine (first_bound hc hd hp he _).trans ?_
    rw [Nat.add_assoc]
    exact (Nat.add_le_add (census_le _ _ _ hk) (extras_le hx)).trans ht
  | succ j ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,pow_succ,← Nat.mul_assoc]
    exact (grow hc hd (by omega) hp he (extras_bound hx)).trans (Nat.mul_le_mul_right _ ih)

end Polygonal456.PlaneTest.Circuit
end

section
/-! Verify each label via its image in the packed permutation. -/

namespace Polygonal456.PlaneTest.Circuit
open Polygonal345 Plane Grid Route State Move Sky Wire

def fastWiring (c : Circuit) : Bool :=
  Net.test c.width c.k && Net.test c.width c.inv && moves (fun a => Net.test c.width (c.r a)) &&
    (List.range c.g.κ).all fun i =>
      let j := c.g.rev i
      (Net.quick c.width c.k i == j) && decide (j < c.g.κ) &&
      (Net.quick c.width c.inv i == c.g.model.inv i) && moves fun a =>
        let l := Net.quick c.width (c.r a) i
        decide (l < c.g.κ) && (c.g.rev l == c.next i a) &&
          (Net.quick c.width (c.r a) j == c.g.pull i a)

def fastSymmetry (c : Circuit) (u : Net) :=
  Net.test c.width u && (List.range c.g.κ).all fun i =>
    let j := Net.quick c.width u i
    let k := Net.quick c.width c.k i
    (decide (j < c.g.κ) && (Net.quick c.width u j == i) && (Net.quick c.width c.k k == i)) &&
    (eqM (c.g.model.M j) (reflM (c.g.model.M i)) &&
     eqM (c.g.model.M k) (backM (c.g.model.M i))) &&
    moves fun a => c.next j (conjugate a) == Net.quick c.width u (c.next i a)

end Polygonal456.PlaneTest.Circuit
end

section
/-! Shorten the word after the first eliminations. A surviving word
can be extended on either end, so both projections still contain it. -/

namespace Polygonal456.PlaneTest.Circuit
open Polygonal345 Plane Grid Route State Move Sky Wire

def shorten (c : Circuit) (k : ℕ) (E : Array) : Array :=
  store fun s => anyLast c.cell (3^k) (E s) &&& c.entering (3^k) E s

def reducedTest (c : Circuit) (h : ℕ) (E : Array) (m : ℕ) :=
  if m = 0 then c.test h E else c.test (h-1) (c.loop (h-1) (c.shorten h E) m)

def complete (c : Circuit) (u : Net) (h t m : ℕ) :=
  c.g.fast && c.fastWiring && c.fastSymmetry u &&
    decide (c.reducedTest h (c.remaining u (h+1) t) m ≤ 16200)

variable {c : Circuit} {n h t m : ℕ} {u : Net} {E : Array}

lemma all_shorten (hc : c.Sound n) (he : c.All n (h+1) E) : c.All n h (c.shorten h E) := by
  simp only [shorten,store_eq]
  intro s l i j hl hz
  refine and_iff.mpr ⟨?_,before_test hc he hl hz⟩
  obtain ⟨b,ht⟩ := hz.extend
  have hf := he (by simp [hl]) ht
  have hw : number l < 3^h := hl ▸ number_lt l
  rw [number_last,idx_cell] at hf
  rw [idx_cell]
  exact anyLast_get hw (slot_lt hz.bounds.1 hz.bounds.2.1) hf

lemma fastWiring_eq (c : Circuit) : c.fastWiring = c.wired := by
  simp only [fastWiring,wired,Net.quick_eq]

lemma fastSymmetry_eq (c : Circuit) (u : Net) : c.fastSymmetry u = c.symmetric u := by
  simp only [fastSymmetry,symmetric,Net.quick_eq]

lemma complete_sparse (hs : c.complete u h t m = true) (hd : h = 4 ∨ h = 5)
    (hp : c.g.p.Prime) (hl : 3 < c.g.p) (hx : ¬ Sieve.NoSplit (6*n+1) c.g.p) (hn : ¬Has n) :
    c.Sparse n := by
  simp only [complete,fastWiring_eq,fastSymmetry_eq,Bool.and_eq_true,decide_eq_true_eq] at hs
  obtain ⟨⟨⟨hf,hw⟩,hu⟩,ht⟩ := hs
  have hc := sound hf hw hp hl hx
  have hb : c.g.p ≤ 200 := by
    simp only [Panel.fast,Bool.and_eq_true,decide_eq_true_eq] at hf
    exact hf.1.1
  have hk (q : ℕ) (hq : q ≤ 6) : c.cell*3^q ≤ 1000000000 := by
    have hm : c.width ≤ 202 := Nat.succ_le_succ (Nat.succ_le_succ hb)
    exact (Nat.mul_le_mul (Nat.mul_le_mul hm hm)
      (Nat.pow_le_pow_right (by decide : 0 < 3) hq)).trans (by decide)
  have ho : Odd c.cell := by
    have hw : Odd c.width := (hp.odd_of_ne_two (by omega)).add_even (by exact ⟨1,rfl⟩ : Even 2)
    exact hw.mul hw
  have he := all_remaining hc (sym hu) ho hn (show h+1 = 5 ∨ h+1 = 6 by omega) t
  unfold reducedTest at ht
  split at ht
  · exact test_ok hc (invertible hc hf) (by omega) (by omega) (hk _ (by omega)) he ht
  · have hq : c.All n (h-1+1) (c.shorten h (c.remaining u (h+1) t)) := by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ h)]
      exact all_shorten hc he
    exact test_ok hc (invertible hc hf) (by omega) (by omega) (hk _ (by omega))
      (check_loop hc hq m) ht

end Polygonal456.PlaneTest.Circuit
end

section
/-! The list of local certificates used to exclude split primes. -/

namespace Polygonal456.PlaneTest
open Wire Sieve

structure Packet where
  c : Circuit
  j : Net
  h : ℕ
  steps : ℕ
  extra : ℕ

namespace Packet

def prime (r : Packet) := r.c.g.p
def accepted (r : Packet) :=
  decide ((r.h = 4 ∨ r.h = 5) ∧ (prime r).Prime ∧ 3 < prime r) && r.c.complete r.j r.h r.steps r.extra

def Good (l : List Packet) := l.all accepted = true

end Packet
end Polygonal456.PlaneTest
end

section
-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Adapted from Ranbaixin, Square divisors and nonnegative square–pentagonal–hexagonal
-- representations, https://github.com/Ranbaixin/a160324-square-divisors
-- Revision 844d0c67589e03e1e88839d57ec3409f386eb1bb.
-- Changes for this proof include the port to version 4.36, consolidation of modules,
-- use of the community three-square theorem and the count supplied by Reduction.

namespace SquareTransfer

/- Packed sets of residue classes. All calculations below are natural-number
operations evaluated by the kernel. A set is used only through its membership lemma. -/

def tab (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => f n ||| tab f n

theorem tab_bit (f : ℕ → ℕ) (n k : ℕ) :
    (tab f n).testBit k = true ↔ ∃ i < n, (f i).testBit k = true := by
  induction n with
  | zero => simp [tab]
  | succ n ih =>
    rw [tab, Nat.testBit_or, Bool.or_eq_true, ih]
    constructor
    · rintro (h|⟨i,hi,h⟩)
      · exact ⟨n, by omega, h⟩
      · exact ⟨i, by omega, h⟩
    · rintro ⟨i,hi,h⟩
      by_cases e : i = n
      · exact .inl (e ▸ h)
      · exact .inr ⟨i, by omega, h⟩

def gather {α : Type} (f : α → ℕ) : List α → ℕ
  | [] => 0
  | x :: xs => f x ||| gather f xs

theorem gather_bit {α : Type} (f : α → ℕ) (xs : List α) (k : ℕ) :
    (gather f xs).testBit k = true ↔ ∃ x ∈ xs, (f x).testBit k = true := by
  induction xs with
  | nil => simp [gather]
  | cons x xs ih => simp [gather, Nat.testBit_or, ih]

def low (w : ℕ) := (1 <<< w) - 1

theorem low_bit (w j : ℕ) : (low w).testBit j = true ↔ j < w := by
  simp [low, Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one]

theorem single_bit (i j : ℕ) : (1 <<< i : ℕ).testBit j = true ↔ i = j := by
  simp [Nat.shiftLeft_eq, Nat.testBit_two_pow]

def pack (w n : ℕ) (f : ℕ → ℕ) :=
  tab (fun i => (f i &&& low w) <<< (w*i)) n

theorem pack_bit (w n : ℕ) (f : ℕ → ℕ) (i j : ℕ) (hi : i < n) (hj : j < w) :
    (pack w n f).testBit (w*i+j) = true ↔ (f i).testBit j = true := by
  simp only [pack, tab_bit, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    Nat.testBit_and, low_bit]
  constructor
  · rintro ⟨k,_,hk,h,h'⟩
    have eq : k = i := by
      rcases lt_trichotomy k i with a|a|a
      · have b := Nat.mul_le_mul_left w (show k+1 ≤ i by omega)
        rw [Nat.mul_add, Nat.mul_one] at b
        omega
      · exact a
      · have b := Nat.mul_le_mul_left w (show i+1 ≤ k by omega)
        rw [Nat.mul_add, Nat.mul_one] at b
        omega
    subst k
    simpa using h
  · intro h
    exact ⟨i, hi, by omega, by simpa using h, by omega⟩

def fetch (w i t : ℕ) := (t >>> (w*i)) &&& low w

theorem fetch_pack (w n : ℕ) (f : ℕ → ℕ) (i j : ℕ) (hi : i < n) (hj : j < w) :
    (fetch w i (pack w n f)).testBit j = true ↔ (f i).testBit j = true := by
  simp only [fetch, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight, low_bit]
  rw [pack_bit w n f i j hi hj, and_iff_left hj]

def flags (n : ℕ) (f : ℕ → Bool) :=
  tab (fun i => if f i then 1 <<< i else 0) n

theorem flags_bit (n : ℕ) (f : ℕ → Bool) (j : ℕ) (hj : j < n) :
    (flags n f).testBit j = true ↔ f j = true := by
  simp only [flags, tab_bit]
  constructor
  · rintro ⟨i,_,h⟩
    split at h
    · obtain rfl := (single_bit i j).mp h
      assumption
    · simp at h
  · intro h
    exact ⟨j,hj,by rw [ite_eq_left h, single_bit]⟩

end SquareTransfer

namespace SquareTransfer

abbrev Vec := ℤ × ℤ × ℤ
abbrev Mat := Vec × Vec × Vec

def dot (x y : Vec) := x.1*y.1 + x.2.1*y.2.1 + x.2.2*y.2.2
def norm3 (x : Vec) := dot x x
def mulV (m : Mat) (x : Vec) : Vec := (dot m.1 x, dot m.2.1 x, dot m.2.2 x)
def tr (m : Mat) : Mat :=
  ((m.1.1,m.2.1.1,m.2.2.1),(m.1.2.1,m.2.1.2.1,m.2.2.2.1),(m.1.2.2,m.2.1.2.2,m.2.2.2.2))
def comp (m n : Mat) : Mat := (mulV (tr n) m.1, mulV (tr n) m.2.1, mulV (tr n) m.2.2)
def gram (d : ℤ) (m : Mat) : Bool :=
  let x := (tr m).1
  let y := (tr m).2.1
  let z := (tr m).2.2
  dot x x == d*d && dot y y == d*d && dot z z == d*d &&
    dot x y == 0 && dot x z == 0 && dot y z == 0

theorem norm_mul (d : ℤ) (m : Mat) (h : gram d m = true) (v : Vec) :
    norm3 (mulV m v) = d^2 * norm3 v := by
  simp only [gram, Bool.and_eq_true, beq_iff_eq, dot, tr] at h
  obtain ⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩ := h
  simp only [norm3, mulV, dot]
  linear_combination v.1^2*h₁ + v.2.1^2*h₂ + v.2.2^2*h₃ + 2*v.1*v.2.1*h₄ +
    2*v.1*v.2.2*h₅ + 2*v.2.1*v.2.2*h₆

theorem comp_mul (m n : Mat) (v : Vec) : mulV (comp m n) v = mulV m (mulV n v) := by
  ext <;> simp only [mulV, comp, tr, dot] <;> ring

def mix (x : Vec) (k : ℤ) (y : Vec) : Vec :=
  (x.1+k*y.1,x.2.1+k*y.2.1,x.2.2+k*y.2.2)
def left (m : Mat) := mix m.1 1 m.2.2
def middle (m : Mat) := mix (mix m.1 (-1) m.2.1) (-1) m.2.2
def right (m : Mat) := mix (mix m.1 2 m.2.1) (-1) m.2.2
def wall (m : Mat) (i : Bool) := if i then right m else left m

def key (p : ℕ) (v : Vec) :=
  ((v.1 % p).toNat*p+(v.2.1 % p).toNat)*p+(v.2.2 % p).toNat
def digit (p i : ℕ) : Vec := ((i/p/p:ℕ),(i/p % p:ℕ),(i % p:ℕ))

def eqV (p : ℤ) (u v : Vec) :=
  u.1 ≡ v.1 [ZMOD p] ∧ u.2.1 ≡ v.2.1 [ZMOD p] ∧ u.2.2 ≡ v.2.2 [ZMOD p]

theorem key3 (v : Vec) : key 3 v < 27 ∧ eqV 3 (digit 3 (key 3 v)) v := by
  simp only [key, eqV, digit, Int.ModEq]
  norm_num
  omega

theorem key4 (v : Vec) : key 4 v < 64 ∧ eqV 4 (digit 4 (key 4 v)) v := by
  simp only [key, eqV, digit, Int.ModEq]
  norm_num
  omega

theorem dot_congr {p : ℤ} {x y z w : Vec} (h : eqV p x y) (g : eqV p z w) :
    dot x z ≡ dot y w [ZMOD p] :=
  ((h.1.mul g.1).add (h.2.1.mul g.2.1)).add (h.2.2.mul g.2.2)

def pos (v : Vec) := 64 * key 3 v + key 4 v

def target4 := flags 64 fun j => norm3 (digit 4 j) % 4 == 2
def target := pack 64 27 fun i => if norm3 (digit 3 i) % 3 = 2 then target4 else 0

theorem target_bit (v : Vec) (hv : norm3 v % 12 = 2) : target.testBit (pos v) = true := by
  have h3 : norm3 (digit 3 (key 3 v)) % 3 = norm3 v % 3 :=
    dot_congr (key3 v).2 (key3 v).2
  have h4 : norm3 (digit 4 (key 4 v)) % 4 = norm3 v % 4 :=
    dot_congr (key4 v).2 (key4 v).2
  rw [target, pos, pack_bit _ _ _ _ _ (key3 v).1 (key4 v).1, ite_eq_left (by omega), target4,
    flags_bit _ _ _ (key4 v).1, beq_iff_eq]
  omega

def band3 (u : Vec) (c : ℤ) := pack 64 27 fun i =>
  if dot u (digit 3 i) % 3 = c then low 64 else 0
def bank3 (c : ℤ) := pack 1728 27 fun i => band3 (digit 3 i) c
def band4 (u : Vec) :=
  let b := flags 64 fun j => dot u (digit 4 j) % 4 == 1
  pack 64 27 fun _ => b
def bank4 := pack 1728 64 fun i => band4 (digit 4 i)
def select3 (u : Vec) (c : ℤ) := fetch 1728 (key 3 u) (bank3 c)
def select4 (u : Vec) := fetch 1728 (key 4 u) bank4
def hits (m : Mat) := select3 (left m) 2 &&& select3 (middle m) 0 &&& select4 (right m)

theorem pos_lt (v : Vec) : pos v < 1728 := by
  unfold pos
  have := (key3 v).1
  have := (key4 v).1
  omega

theorem select3_bit (u v : Vec) (c : ℤ) (h : (select3 u c).testBit (pos v) = true) :
    dot u v % 3 = c := by
  rw [select3, bank3, fetch_pack _ _ _ _ _ (key3 u).1 (pos_lt v), band3, pos,
    pack_bit _ _ _ _ _ (key3 v).1 (key4 v).1] at h
  split at h
  · exact (show dot (digit 3 (key 3 u)) (digit 3 (key 3 v)) % 3 = dot u v % 3 from
      dot_congr (key3 u).2 (key3 v).2).symm.trans (by assumption)
  · simp at h

theorem select4_bit (u v : Vec) (h : (select4 u).testBit (pos v) = true) :
    dot u v % 4 = 1 := by
  simp only [select4, bank4, fetch_pack _ _ _ _ _ (key4 u).1 (pos_lt v), band4] at h
  rw [pos, pack_bit _ _ _ _ _ (key3 v).1 (key4 v).1,
    flags_bit _ _ _ (key4 v).1, beq_iff_eq] at h
  exact (show dot (digit 4 (key 4 u)) (digit 4 (key 4 v)) % 4 = dot u v % 4 from
    dot_congr (key4 u).2 (key4 v).2).symm.trans h

def passes (m : Mat) (v : Vec) :=
  dot (left m) v % 3 = 2 ∧ dot (middle m) v % 3 = 0 ∧ dot (right m) v % 4 = 1

theorem hits_bit (m : Mat) (v : Vec) (h : (hits m).testBit (pos v) = true) :
    passes m v := by
  simp only [hits, Nat.testBit_and, Bool.and_eq_true] at h
  exact ⟨select3_bit _ _ _ h.1.1, select3_bit _ _ _ h.1.2, select4_bit _ _ h.2⟩

def full (x : ℕ) := (x &&& target) == target

theorem full_bit (x : ℕ) (v : Vec) (hv : norm3 v % 12 = 2) (hx : full x = true) :
    x.testBit (pos v) = true := by
  have h := target_bit v hv
  rw [full, beq_iff_eq] at hx
  rw [← hx, Nat.testBit_and, Bool.and_eq_true] at h
  exact h.1

end SquareTransfer

namespace SquareTransfer

abbrev Ray := Mat → Bool → ℤ
def ray (x : Vec) : Ray := fun m i => dot (wall m i) x
def rx := ray (1,0,0)
def ry := ray (1,1,0)
def rz := ray (1,1,1)
def lineOK (m : Mat) (X : Ray) := decide (0 ≤ X m false) && decide (0 ≤ X m true)
def rowDigits (d b w : ℕ) : Vec := ((w/b/b % b:ℕ) - (d:ℤ), (w/b % b:ℕ) - (d:ℤ), (w % b:ℕ) - (d:ℤ))
def unpack (d w : ℕ) : Mat :=
  let b := 2*d+1
  let k := b*b*b
  (rowDigits d b (w/k/k),rowDigits d b (w/k),rowDigits d b w)

def leafTest (d : ℕ) (xs : List ℕ) (X Y Z : Ray) := full (gather (fun w =>
  let m := unpack d w
  if gram d m && lineOK m X && lineOK m Y && lineOK m Z then hits m else 0) xs)

def direct := gather fun p : ℕ × List ℕ => if leafTest p.1 p.2 rx ry rz then 1 <<< p.1 else 0

def divide {α : Type} (f : α → Ray → Ray → Ray → Bool)
    (p : α × α × α × α) (X Y Z : Ray) :=
  f p.1 (X+X) (X+Y) (Z+X) && f p.2.1 (Y+Y) (X+Y) (Y+Z) &&
    f p.2.2.1 (Z+Z) (Z+X) (Y+Z) && f p.2.2.2 (Y+Z) (Z+X) (X+Y)

end SquareTransfer

namespace SquareTransfer

/- Direct certificates. Each entry stores the nine signed coordinates of
one matrix as digits with offset d in base 2d+1. -/

def seven : (List ℕ × List ℕ × List ℕ × List ℕ) ×
    (List ℕ × List ℕ × List ℕ × List ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ) ×
    (List ℕ × List ℕ × List ℕ × List ℕ) := (
    (
    [37162268444,37161559680,37161890542,37161937582,27324811150,27917191288,20423010944,25409149494,34225721026,35135608576,26641678294,25867082176,34292823950,34065477148,34908261774,27188138230,35090024536,34908551938,37161937792,34976563854],
    [37162268444,37161559680,37161890542,37161937582,26505003574,27917191288,20423010944,19147261042,20423010930,34908261774,27962734348,34065477148,27188138230,26641678294,34111586230,35087616088,35135608576,25867082176,19306729792,35090024536,26641677580],
    [37162268444,37161559680,37161937582,26641677580,27962734348,20423010944,19147261042,27917191288,20423010930,34065477148,19306729792,25340846240,34224520704,27188138230,26641678294,34292822424,34294051288,34908260600,34290130700,35135608576,34976565020,27962733526],
    [37162268444,37161559680,37161890542,37161937582,27324811150,27917191288,20423010944,14679396760,35135608576,26641678294,25867082176,34065477148,34908261774,27962734348,27188138230,34225721026,19306729792,35087616088,35090024536,20423010930,34976563854,34224520704]),
    (
    [37162268444,37161937792,19301770012,27188138230,27185557880,15091597048,34973264270,11947784824,14542722754,37161890332,20423010944,27917191288,4381508398,26505003574,25867082176,25409146880,20423010930,19306729792,23769115510,35133158326],
    [37162268444,37161937792,19301770012,27188138230,37161890332,34973264270,19306729792,14542722754,20423010944,25404428630,34908260600,27917191288,35133158326,34111059886,25340843634,20423010930,25912624438,27962733526,34976563854,34904588686,35087616088,23769115510,23905816504],
    [37162268444,37161937792,20417720512,27962733526,25912624438,35133158326,4381508398,27188138230,34111058488,34973264270,11947784824,19301770012,26505003574,34908261774,27956903254,20423010944,37161937582,20423010930,23769115510],
    [37162268444,37161937792,19301770012,27188138230,15091597048,34973264270,11947784824,27322225134,34908260600,35133158326,4381508398,20423010944,34908261774,27962733526,25912624438,20423010930,37161937582,19147261042,27917191288,23769115510]),
    (
    [37162268444,37161937792,20417720512,27962733526,19306729792,20423010944,19301770012,27324811150,24926400310,35133158326,11947784824,23905816504,37162268430,20423010930,25340846240,25340843634,25404428630,34973264270,37161937582,27316016974,27953844598,35135607298],
    [37162268444,37161559680,37161937582,20417720512,27324811150,37161937792,20423010944,19301770012,19306729792,27962733526,20423010930,25404428630,25340846240,12585612448,23905816504,25340843634,24926400310,35133158326,35135607298,27188138230,25409149494],
    [37162268444,37161937792,20417720512,27962733526,25912624438,35133158326,12585612448,19301770012,34111058488,34973264270,19306729792,25340846240,25409146880,20423010944,34111059886,19142301262,27324811150,11947784824,35135607298,34908260600,27324812224],
    [37162268444,37161937792,20417720512,27962733526,25912624438,35133158326,12585612448,19301770012,34111058488,34973264270,19306729792,25340846240,25409146880,20423010944,34111059886,27324811150,34908260600,11947784824,24926403064,35135607298]),
    (
    [37162268444,37161937792,20417720512,27962733526,25912624438,35133158326,19301770012,27188138230,34973264270,27324811150,11947784824,34111058488,34908260600,34111059886,34908261774,20423010944,37161937582,20423010930,23769115510,35135607298],
    [37162268444,37161559680,37161937582,20417720512,27324811150,37161937792,20423010944,19301770012,19306729792,27962733526,20423010930,14542722754,25404428630,25340843634,27188138230,23905816504,35133158326,34225721848,34290130700,35135607298,25340846240,25409149494],
    [37162268444,37161937792,19301770012,27188138230,37161890332,34973264270,19306729792,14542722754,20423010944,25404428630,34908260600,27917191288,35133158326,34111059886,25340843634,20423010930,25912624438,27962733526,34976563854,34904588686,35087616088,23769115510,23905816504],
    [37162268444,37161937792,20417720512,27962733526,25912624438,35133158326,19301770012,27188138230,34973264270,27324811150,34111058488,34908260600,34111059886,34908261774,20423010944,19306729792,20423010930,35087616088,25404428630,23769115510,35135607298,25340843634]))

def nineteen : List ℕ × List ℕ × List ℕ × List ℕ := (
    [206052400483916,206052312573120,206052357654838,73678556331016,137797132904080,185996023126216,106973283966042,104432750971360,138571219279978,135158046136840,206052357656320,183294037124942,185503456539478,159964369870080,185433385994878,206052400483878,186038249237758,158761015856716,185503760158240,138500430839680],
    [206052400483916,206052357656320,104431080695116,185433083443816,206052355400716,106973283966080,185994627848220,206052400483878,74347153710760,104432750971360,104297368432198,25435815931816,183786683299678,137902694001280,157009482832458,185503760139238,185502025789318,138571219279978,158655454730278,159965189627338,74276779547338],
    [206052400483916,206052357656320,106971570862240,106973283966080,104432750971360,104431080695116,206052355400716,185996023126216,135052081529342,138500430794842,74347153710760,73678556331016,183857057463100,185996406333416,138571219279978,137902694030542,106973283966042,104299038708442,157113162273340,159964369824938,159964369870080,186038629496060,158761015856716,159922965888616],
    [206052400483916,206052357656320,104431080695116,185433083443816,206052355400716,106973283966080,138500430794842,206052400483878,74347153710760,104432750971360,73678556331016,185996023126216,138571219279978,137797132904080,137902694001280,185503760158240,106973283966042,158761015811878,158655454730278,185996406333416,137902694030542,159964369870080])

set_option maxRecDepth 12000 in
theorem cut7 : divide (divide (leafTest 7)) seven rx ry rz = true := by
  decide +kernel

set_option maxRecDepth 12000 in
theorem cut19 : divide (leafTest 19) nineteen rx ry rz = true := by
  decide +kernel


end SquareTransfer

namespace SquareTransfer

/-- Each ray records the values of all walls, for every candidate witness.
Four-way subdivision at the midpoints preserves the conclusion. Multiply
each ray by two to work with integers. The predicate, the candidates, the
number of inequalities and the depth of subdivision are arbitrary. -/
theorem interpolate {α β : Type} (P : α → Prop) (k : ℕ) (X Y Z : α → β → ℤ) :
    let R := α → β → ℤ
    let leaf (X Y Z : R) := ∃ m, P m ∧ ∀ i, 0 ≤ X m i ∧ 0 ≤ Y m i ∧ 0 ≤ Z m i
    let step (C : R → R → R → Prop) (X Y Z : R) := C X Y Z ∨
      (C (X+X) (X+Y) (Z+X) ∧ C (Y+Y) (X+Y) (Y+Z) ∧
       C (Z+Z) (Z+X) (Y+Z) ∧ C (Y+Z) (Z+X) (X+Y))
    (step^[k] leaf) X Y Z → ∀ a b c : ℤ, 0 ≤ a → 0 ≤ b → 0 ≤ c →
      ∃ m, P m ∧ ∀ i, 0 ≤ a*X m i+b*Y m i+c*Z m i := by
  intro R leaf step cert a b c ha hb hc
  induction k generalizing X Y Z a b c with
  | zero =>
    obtain ⟨m,hm,hv⟩ := cert
    exact ⟨m,hm,fun i => add_nonneg (add_nonneg (mul_nonneg ha (hv i).1)
      (mul_nonneg hb (hv i).2.1)) (mul_nonneg hc (hv i).2.2)⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at cert
    rcases cert with hv|⟨h1,h2,h3,h4⟩
    · exact ih X Y Z hv a b c ha hb hc
    by_cases h : b+c ≤ a
    · obtain ⟨m,hm,hw⟩ := ih _ _ _ h1 (a-b-c) (2*b) (2*c) (by omega) (by omega) (by omega)
      refine ⟨m,hm,fun i => ?_⟩
      have hi := hw i
      change 0 ≤ (a-b-c)*(X m i+X m i)+(2*b)*(X m i+Y m i)+
        (2*c)*(Z m i+X m i) at hi
      linarith only [hi]
    by_cases g : a+c ≤ b
    · obtain ⟨m,hm,hw⟩ := ih _ _ _ h2 (b-a-c) (2*a) (2*c) (by omega) (by omega) (by omega)
      refine ⟨m,hm,fun i => ?_⟩
      have hi := hw i
      change 0 ≤ (b-a-c)*(Y m i+Y m i)+(2*a)*(X m i+Y m i)+
        (2*c)*(Y m i+Z m i) at hi
      linarith only [hi]
    by_cases f : a+b ≤ c
    · obtain ⟨m,hm,hw⟩ := ih _ _ _ h3 (c-a-b) (2*a) (2*b) (by omega) (by omega) (by omega)
      refine ⟨m,hm,fun i => ?_⟩
      have hi := hw i
      change 0 ≤ (c-a-b)*(Z m i+Z m i)+(2*a)*(Z m i+X m i)+
        (2*b)*(Y m i+Z m i) at hi
      linarith only [hi]
    obtain ⟨m,hm,hw⟩ := ih _ _ _ h4 (b+c-a) (c+a-b) (a+b-c) (by omega) (by omega) (by omega)
    refine ⟨m,hm,fun i => ?_⟩
    have hi := hw i
    change 0 ≤ (b+c-a)*(Y m i+Z m i)+(c+a-b)*(Z m i+X m i)+
        (a+b-c)*(X m i+Y m i) at hi
    linarith only [hi]


end SquareTransfer

namespace SquareTransfer

def Transfer (d : ℕ) :=
  ∀ s t u : ℤ, t ≤ s → u ≤ t → 0 ≤ u → norm3 (s,t,u) % 12 = 2 →
    ∃ m : Mat, norm3 (mulV m (s,t,u)) = (d:ℤ)^2 * norm3 (s,t,u) ∧
      passes m (s,t,u) ∧ ∀ i, 0 ≤ dot (wall m i) (s,t,u)

def atLeaf (P : Mat → Prop) (X Y Z : Ray) :=
  ∃ m, P m ∧ ∀ i, 0 ≤ X m i ∧ 0 ≤ Y m i ∧ 0 ≤ Z m i
def atStep (C : Ray → Ray → Ray → Prop) (X Y Z : Ray) :=
  C X Y Z ∨ (C (X+X) (X+Y) (Z+X) ∧ C (Y+Y) (X+Y) (Y+Z) ∧
    C (Z+Z) (Z+X) (Y+Z) ∧ C (Y+Z) (Z+X) (X+Y))

def detects {α : Type} (f : α → Ray → Ray → Ray → Bool) (C : Ray → Ray → Ray → Prop) :=
  ∀ p X Y Z, f p X Y Z = true → C X Y Z

theorem divide_sound {α : Type} {f : α → Ray → Ray → Ray → Bool}
    {C : Ray → Ray → Ray → Prop} (h : detects f C) : detects (divide f) (atStep C) := by
  intro p X Y Z t
  simp only [divide, Bool.and_eq_true] at t
  exact .inr ⟨h _ _ _ _ t.1.1.1,h _ _ _ _ t.1.1.2,h _ _ _ _ t.1.2,h _ _ _ _ t.2⟩

def suitable (d : ℕ) (v : Vec) (m : Mat) := gram d m = true ∧ passes m v

theorem leaf_sound (d : ℕ) (v : Vec) (hv : norm3 v % 12 = 2) :
    detects (leafTest d) (atLeaf (suitable d v)) := by
  intro p X Y Z t
  have h := full_bit _ v hv t
  obtain ⟨w,_,hw⟩ := (gather_bit _ _ _).mp h
  dsimp only at hw
  split at hw
  next g =>
    simp only [Bool.and_eq_true, lineOK, decide_eq_true_eq] at g
    refine ⟨unpack d w, ⟨g.1.1.1, hits_bit _ _ hw⟩, ?_⟩
    intro i
    cases i
    · exact ⟨g.1.1.2.1,g.1.2.1,g.2.1⟩
    · exact ⟨g.1.1.2.2,g.1.2.2,g.2.2⟩
  · simp at hw

theorem by_fan (d k : ℕ) (h : ∀ v : Vec, norm3 v % 12 = 2 →
    (atStep^[k] (atLeaf (suitable d v))) rx ry rz) : Transfer d := by
  intro s t u hst htu hu hv
  obtain ⟨m,⟨hm,hpass⟩,hw⟩ := interpolate (suitable d (s,t,u)) k rx ry rz
    (h _ hv) (s-t) (t-u) u (by omega) (by omega) hu
  refine ⟨m,norm_mul _ _ hm _,hpass,fun i => ?_⟩
  have hi := hw i
  simp only [rx,ry,rz,ray,dot] at hi ⊢
  linarith only [hi]

theorem by_direct (ps : List (ℕ × List ℕ)) (d : ℕ) (h : (direct ps).testBit d = true) :
    Transfer d := by
  obtain ⟨⟨j,ws⟩,_,hj⟩ := (gather_bit _ _ _).mp h
  dsimp only at hj
  split at hj
  next g =>
    obtain rfl := (single_bit j d).mp hj
    exact by_fan _ 0 fun v hv => leaf_sound j v hv ws _ _ _ g
  · simp at hj

theorem seven_transfer : Transfer 7 :=
  by_fan 7 2 fun v hv => divide_sound (divide_sound (leaf_sound 7 v hv)) seven rx ry rz cut7

theorem nineteen_transfer : Transfer 19 :=
  by_fan 19 1 fun v hv => divide_sound (leaf_sound 19 v hv) nineteen rx ry rz cut19

end SquareTransfer
end

section
-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Adapted from Ranbaixin, Square divisors and nonnegative square–pentagonal–hexagonal
-- representations, https://github.com/Ranbaixin/a160324-square-divisors
-- Revision 844d0c67589e03e1e88839d57ec3409f386eb1bb.
-- Changes for this proof include the port to version 4.36, consolidation of modules,
-- use of the community three-square theorem and the count supplied by Reduction.

namespace SquareTransfer

def class0 := direct [
  (13,[7484389625492,7484382972976,3948955623064,7172185514416,7484389192576,5220469664680,7234832964826,3940446619288,7254255205480,3818021744992,7484389192330,7484385609828,7254320313510,7158998854276,7242688367252,3860637998760,3807948812278,3936572414422,7234928860708,3948969869910,3869936090486]),
  (17,[77689726487204,77689701706032,73701062235920,58024547629480,66473042711800,39439962724032,67024048777026,77689723143232,38921571817720,58388687737170,77689701704842,40502480254670,39951000567704,73200681821152,60212083636290,56822357839444,73171269590752,72671678504704]),
  (23,[1107224942004572,1107224832160896,711697332811746,891601562463496,1081959811589360,991351459301778,1086484308719310,571222843257216,559818433440192,989842183721222,994819887380152,1084996800884670,571222843257170,696045956382856,981046403840440,1086486221145800,994822294998558,991347683649392,640274238356990,902075464710544]),
  (29,[8589580951256276,8589580605810480,8589580593895076,4403689535191920,4282631403643480,7320383113658176,4332741877609440,7269007461924760,4384623933985000,4382936712641720,4382177463036200,8589580951256218,7415781061164098,7414093839818500,7414107791146040,8589580605807058,7464710134738962,8589580858426098,8589580858423780,7415781061024900]),
  (31,[15509736755061884,15509736274473472,14492618162186230,14541628654503544,14462348848704046,14571878115224566,13099976945896936,13005934415129176,7818876072530176,12367325541854182,7939046243773890,11397836361662152,9413090191534942,11221526359018952,7939046243773952,7814999615393218,14572628386249048,13301287498224760]),
  (37,[74584122874804724,74584121719713712,65856438854484384,65737906692795700,58410925136864308,25906352871421940,38007488803711872,37388479526369824,72742016698242150,58937740512895040,74584121688489412,74584122806461872,72579756152463712,65856438854249990,72742044082927312,50023169224804650,49841259321139474,38036321323242150,37535845737307462,37549016147463712,74584122098552074,25814143610523808]),
  (41,[185814111097262084,185814109174917552,181633834939200832,180982633067271870,181636419276979326,162973449908980158,147405857090689470,168445821829271572,93483693689748096,147209773909288520,94582867225011230,85523317790687042,103533809458503090,67499741768851994,147644597107344340,148419444090587810,181636419277030520]),
  (43,[283903098348770732,283903095913630336,271454467373930710,271452907946636206,271454564387345212,202206379368126334,280541671489222636,142790937369157792,203322527326401286,201942730283838054,270094795039067662,173006873203136170,280692539707679070,280961333068660630,283903095856991596,271454467373901916,267145267348056746,144394487060485376,144394487060485290]),
  (47,[626932311396343484,626932307608465152,600827587295980204,601656771512764064,626932307527862972,318407253830985984,357946307269435686,600827773847279788,436401232321989424,494639554770784816,599989861043510924,541964370331021230,539410939664614830,493801428229246604,599142942393745590,539450634636997004,434991259092781996,276608391300245900]),
  (53,[1829868288468213812,1829868281585927856,927740640805539640,1797443395600766594,1796771289357061472,1793565732780140466,1829868285246355456,1696909575333192424,1692371759454206728,919309888271148192,927740879218313478,1829868287453875204,923794070562472120,1407548380685217750,1797419383966859526,1745274951436404018]),
  (59,[4765341648220158956,4765341636488088960,2170664507104142080,3975218270448053094,3975298442419597372,2392893235401365280,2170743992538946950,4043401592720865280,4686980949746756944,4682846926120322648,4765341636488074918,4686981426680174104,4686901913518166104,2653310256452752480,3956214600925581808,2653230723301013694,4083851080231046728]),
  (61,[6417664081424288084,6417664067575723312,4288754294203917152,5490076204327156642,5490077879971084952,3818530228052355538,5594703702597117472,5564036924770790416,3247912608090277232,6365237191743316258,5571045690178572436,5116611659159532692,5570796366782201812,4751269778020858368,5127173260045098400,5116300004954263146,5485007974037854272,5751977990370558562]),
  (67,[14838583091275381004,14838583069186143232,14408618181338259580,14408619601471053128,14838583068856434892,7501628959531973504,14411912844360143560,14411911239098809564,9042787479399809440,14385955696983286780,14385737773027620220,11082312404679534400,11134930352775814984,14408836105431697420,11069262772341365520,11131831168265030944]),
  (71,[24917425278190329884,24917425248708484992,21999933014445236118,21957434648934962850,24917425248293227292,12589249817717937792,10809326221808177884,14317436866936237278,7299915823386373160,17791463346098224578,20359324622041348192,14317437378151778610,20334800866728873784,20582247881463734118,24917425278190329742,21957434648936378776,20437206976396735936,21999762300416211856,14306509244294429406,21889711128237348136]),
  (79,[64745003913538102076,64745003863364481280,48174455949931723614,48013621021433193010,64745003862729346876,32677589784582629120,60757871479117122264,59364777070569378526,46532272449344156790,43590031029458307708,60676177603988358568,60674949610255851664,59346906562476325410,43334737509871517008,39915839870098049234,60747784960153148920]),
  (83,[100727025038586079052,100727024974415567616,98372750722988812422,98242343326001553030,88779099504555301566,99451843719210262208,98372750658818273430,88505433785864870118,49534219572831626886,99582339914428189048,98371974427423471278,76094809199821835790,99509454972758993896,88823261743924627854,88432026633479315886,61697643167543347958,61340680522685296396]),
  (89,[188131911658005092036,188131911567145867440,132748691461293705104,135904955487972337280,169444037703071670738,86375894360392473678,179651947349941402984,94326534634617023582,179911934336951179144,132703042672043981150,161448082396516472564,132749224537445919230,179654307686390603860,94801788785669219358,169300365029822760688,94853498332004641982,132748698231217856248,171479339047623357232,132062462751828538240]),
  (97,[406627266219765837284,406627266080232738352,204876264217519096240,179690080440394074570,203841650639323692352,204611815680012561040,313416744476684940058,179694377012030505520,406627266174030874212,339723212037696612352,388230390702245460570,406627266080232700522,406627266184100275834,406627266184100301040,355058426851642208272,204537152335833843662,354921206857012097920]),
  (101,[583973757062523466484,583973756891852045232,578490228418844362278,397847694344646433242,396304627355359381892,294142676022142981872,561133009881242495236,292714936536001706016,351790683702627015210,339876663764024936032,501324302881763009080,397397027974804894192,583973757062523466282,294142675332514735024,500575093234901905792,577922001612673900720,578490228418844362480]),
  (103,[696117929489445549212,696117929301247363456,682925198932767601804,682925213994813542200,696117929299420153756,350579134559995542656,289837162749963364312,682990654170947339340,411190821932726056000,288589262005742196856,682928660516084347036,682342410954105391756,682274123214536638656,682928660516085898510,424675261168292078392,348893658328852850098,682928675576058163612,423365366684841984000,409229835171109083544,411194283516044352706]),
  (107,[979343343801059856044,979343343573490968192,447384090806209262272,743839819150790877532,490823715279368940192,970426068563923269832,901338716078940351002,970595165338125428072,493085380452743948544,902896132450506879222,979343343573490922182,538698140297976752262,901944402162518646472,538701711164759119072,902896132450512110152,970426065202466355352,574912461042771014022,408428477548582868442,490802578221673846442]),
  (127,[4549977302555368493564,4549977302020486531072,4479733993346877505750,4480292675168684020598,4479734001284548010710,4479719743505049493294,4373030731062838446048,4374426259164566495696,4374133768354672628104,4480292684108731867510,4476646992046828425430,4373007567528605755864,4369384970592909636064,4369361875464314583544,2288362310347342935810,2609454416760999987664,2288362310347342936064,2279493231411645187072,2279423396144434968322,2609880570386560341544,2609894867371791489310,4479733993346875141624]),
  (137,[8978502325383741992324,8978502324603068936112,4513723257695555870224,8915469162608776590882,8911649284533628475682,8978502325105687802224,7942294843206577897312,7931790178491934686112,4497487697547299908612,8910701222267416682622,8915469149704524242622,8978502325202559593092,7931866162631782212292,7921361497734791992324,8914503837702602543874,8910711590250386399982]),
  (139,[10224894266038565505836,10224894265199352538240,10079894002391183855518,10081991954628656805598,10079894076679149103880,10074096483143090142238,8972624441774193453640,8980601038068777631840,8978497425958314637000,10224894265193314957036,5139917193489718895360,10076181229020669344998,10074083303713028699740,6236827372870922820520,8292875135571168039580,10081991927469399370780,8988462569894195467936]),
  (149,[19068381932109807785396,19068381930922902452400,18939748829541684305384,18945745256551060175368,19068381930914936555396,9581995005025452207600,18945750972871217055584,9326027835454129804240,18935495900119638683464,18941492328605522436568,18567588866347015221508,18434736953789127283784,18945750925808206435784,18567594478447290803908,18547084401140809963784,18419303041039432654184,8048428592010365459714,12646555411903630199114]),
  (151,[21491484109290909211484,21491484108022347029632,14633062882037703471160,6960067114077071088664,13212104284394692723320,20793682086215870895112,20768358679840175610472,18317649315333084255582,17823809051751430411870,10763620847846913543616,20780594767352394306376,10654430735819151226822,14600578283911328851752,20780511191753800805296,18284632585496143428592,17821967476442270298382,10798909872997631756672,18304175446386485978310]),
  (157,[30486325350817382149844,30486325349276530073392,28763625284214215958368,27988197013630548252010,15267550502433096935392,29725621288915703987096,15315711183869023167344,29725621399977333201400,30486325349266715629732,28745102697504578860120,27951292517805579724218,22287138285562587419858,29714578261494149225448,16476526377891553599648,19960701323117842811178,27988197013630562452864,29725597953672684516580,10660340083945065666056,27980834869665328949846,27988103228386549002784,14147012086353619295786]),
  (163,[42684009403666040151692,42684009401808028427776,40095806358425310992566,38008920916334033839174,40067065472373306901148,22216345853075075322790,30060223933850786794822,30053871139261740742990,40071863067229199229214,20621654413985931201100,40038177827808091542396,37951365518890175745948,38008759532354582066470,29971973655919376345500,42684009403666040151366,21439854440447835594810,22190439075370476656710,30034031066351424531850,21374489034290179297978,40100545312169260047376,38004138080175490294350]),
  (167,[53058452401594060168604,53058452399497065397632,49892567571630773219190,49923001160822342870654,49892787591958430285358,35724995527781459461494,48495002222135385686344,38808399820700386422256,49879309748682485915958,35828380977361329926118,38756872263362485304200,53058452399484508430492,28859057489824117352070,46582619123469674909896,49892788063927836122344,49923000690836908188254,28826704674170351437960,49849096648272071818854]),
  (173,[72834817655139848170772,72834817652638865883696,72834817652624409218276,36574757933128103650416,36574757892878580719624,36501748051143775560808,36470262081284148036192,36470262040282884744016,36569821011262777285240,36438748179759087259160,36570002567088093353768,72834817655139848170426,71184705377532477421002,71153296481476589138116,71184705636755292946840,72834817652638865763634,72834817655026034194468,71153296481476601660322,72834817655021688910564]),
  (181,[109285114395792859320884,109285114392658801450672,98140711209290246903170,98221049028659314439674,109285114392641486082052,54868250213913967546352,104511226032837535971520,51248929733674215576754,51220056475979278961794,104425090639393388991604,104424816089683214219572,104498175017034393041716,108692073359603024972232,108692182953194128932472,108702121652214584085464,87459264111777363799320,72943633232448093773542,58484247956231841527594,104425090639393400543386]),
  (191,[177101251936937643449084,177101251932838500682752,104607897568298852455640,104300432214986468543104,130377843665575998453158,164954088868393804502776,165143005721028139110904,88897280445778753139712,104518035352347766664262,160353396040296172413510,177101251932817039055612,73123799328983703687532,58295396413270078520384,119412690414488282957442,177101251936937643448702,130536624162368889019960,130416560933104442239206,104608465721078274609222,165171691417806946254398]),
  (197,[233788838093912257824884,233788838089128670264752,232645605117788857341990,233788838089104387938372,117338136257828651142384,145624255889621115715096,170898400280433240799264,117335029296287773372192,216645225304904819123954,117338136238595327380832,216751477307171487443236,233788838093912257824490,229119781100948249285764,117041827842514522282502,232645605117788857342384,232561588554459281542384,216561207793052002360290,233788838093865295870802,117338136257828651141990]),
  (199,[255983216169889206727196,255983216164858200803200,253455485648533826311180,253455486210673688022296,255983216164832919207196,128472580311026019036800,253461942158060760758296,253461941552595629330380,145167559278005783809600,218793013179821944629280,253372011360251160583180,253455727745100464967196,253371769263691128083980,249550137983831789104648,249549637650950232410224,218510034579362356951144]),
  (211,[433061576244240703691084,433061576237501384864512,334065609565432854452272,333603879647508462058776,398244922701264512122192,398487972589375336665712,379922317742529226326502,379796405643664562972134,312977919133244342846032,398372117987913070261840,433061576237469444785932,397935491127233566580704,100366268471929027540432,380057694046356226981446,342221677156276987287672,398372119333176721094368]),
  (223,[711674898824533680226172,711674898815650626551296,705235431869251965101836,705235430868753320671960,711674898815610792030076,357031093067573093474816,328326990715193418877288,705434953783939687607136,628857586796983014715708,705363798036470061498172,705234825609533618962156,327683030676487251075852,705434954142146518263532,582634810252527817072444,705234825609533611895638,576059540795680977133836,417585049163473612073320,385433771651104988203846]),
  (227,[834881928920223718881164,834881928910516028969472,827655614643744694154622,827413384085981603938302,752741521150402785291894,834881928910473263608652,827655083426844912847564,654128989826550084346936,831086948023265871379712,415134987122947168687614,473001839890994291576560,418816643236241003873664,422482682867099705843260,831329179118803973282872,495367759999237336177144,418816643236241003873210,417898185704721191601722,473916269100007438004752,421697159976931381490872,473916304591841342349302,655034561098473826995386]),
  (229,[903318332805303914079476,903318332795161554293680,903318332795117264302276,453134644874850321620720,452153852350625256308176,453099745491903764016840,452153852516275601067040,451896240458019499876360,571309902849511523974976,453134644711857363736440,570363373982103350839240,903318332805303914079018,903318332804954624391218,903318332804943020082180,903318332797823969694976,903318332795161554083458,903318332797823969492218,887556492196652678004900,887814590516983252264162,887556493408913294735560]),
  (233,[1055326132819905930005252,1055326132808847525418416,1050743270963363565319826,1050665930426016542241054,1037188988391731314824340,1037188989894316303242328,1050937450895460563701470,888059155814490290735786,1037518930416952602841144,1036937633156778082216916,1050860110358967837674514,888735885504328446126174,1055326132808800064236436,1037518931914165569154936,1050743850958419205405170,1050937202301051118385454]),
  (239,[1326068776854156778453436,1326068776841601326979840,847958375065415910598000,846740161510572053154224,1270886736354023660601390,1254559379730389796208264,813137382254511990797704,1271140771419326317071750,1298460677731962960830384,1298737806878012253883168,814702007253803116756720,1253703597530337138957032,1254558079072556426323888,1270747978716882818023278,1271186766557180278764134,1254513243373138432010864,846734629556602441332990]),
  (241,[1429138647168087587138084,1429138647154998617231152,716787719572890419884432,715312872936753846035620,1334354871345864087050340,1334354874487172469351136,1376339207337917820915298,1375308054473780805173070,1429138647166332505524900,1429138647161525862403312,1375601799865075065492898,1163594875493743316030990,1335092281960054887466144,1333620511022596054381220,716787722753554482102030,716043049748884778798350,1072024931283308221917872,823306305079543978490370]),
  (251,[2059111890821826058741484,2059111890805790599938432,991631048146567965278056,1847252144586880186646140,1030584452458634274198816,909676671522787638409550,1154737651983973198035292,2059111890805790599685926,2050998372715272904940560,1032625181519009328885770,991632021546459145942238,2050834469782347657794490,988384302931015630014784,1854146103827534942048526,2051160656041227431015070,1073585751909043383301158,1645325372804780135392864,1152293674784807483071292,2050998371424099930689296,1153435004103160398744344,1645155924769723865011422]),
  (257,[2545910964369361623737444,2545910964351318242463792,2536321790415462327554430,1867687771720541403710692,1433696031456477373331044,1870152332956668144836192,1434702953347684706038672,1273889860729429337673544,1434988971083689045746930,2230369216254718434707344,2545910964369216564244672,2545910964369225306027712,2388717112749716620095712,2387255001219164364968992,2387874407153433226237482,1276661927764089944104430,1274504797662141772673480,1276661927691630952040392,1276643308011090944994712]),
  (263,[3132443866936887289502492,3132443866916639699630976,3108441514091523593292750,3108847934739744552469806,3108171080473467193563630,3108171850697259606509814,2694184989652610727317752,1567703700365572572721778,1676860168145407663744626,2626261073807134478542976,2694184983003978496197400,1463542110620036653659160,2692375672072058046757720,3108443311115259641973772,2628863997354222446462968,2692654323856342549111424,2690121287408088520752376,1820515256370712061796448]),
  (271,[4100137103522702968077884,4100137103499186718350592,3950399525629622203039622,3948893852169049670243926,3541769903661436978814768,3366111451588575503733160,3543275891502941903763544,3369765329314213227734320,3949060876054623744793014,3950399526195549512627782,3422516910856606372740592,3421020448292788574608368,3541769912129965724136280,3538435575044055162238248,2100796143835310493342870,2008037028405906788025670,2644055067259122503965294,2638956310106921463835794,2826352819053568228530760,3948899081295453203133040]),
  (277,[4991664817637185935574964,4991664817610951695978672,4901382189296492425926310,4901905432712285034875110,4902811180947815610173920,4901386397729192425967590,4633723474369497146154340,4633594182384832609863460,2498091043945460210464672,3690206011161784802508730,2502575888888359003091910,2358382180699595730032644,2358377972266895764343170,2069927200428845799378610,2502575888888359003092464,2498074853169493066808422,4901386397729192391615784,4902812115744567497648074]),
  (281,[5677925444336244350226884,5677925444308062609335472,5171503847384000858407502,5175518949236459451020152,5175518951019138219443022,5677925444307962318125652,2846524340751970697027952,2841495209101081542898176,2846524337923730078223272,2845632980492422392077610,4456547962592587019001416,5496665187328781016216290,3088212836709684765454552,5176089618182366922292926,5355348950888806088849666,5173215874112892563135512,5677925444331192330401344,5677925444331249435356224,5176089618182366821122952,5497952259137152800234280,3815233452957193817414888,5677925444324128781883786]),
  (283,[6051518779293823682380652,6051518779264625753862016,6008376526265721848043772,6008376522508108602647912,6051518779264522580648236,3033761705683902753053696,2798677300079250307988056,5499014891361541419896280,5496459434720822490049836,3268698176130010476301690,6009205482323883455428396,6008373735151366317766492,4715448607713770881581176,6008373735151366303804222,2579368471287622998638876,2794220085702765611728252,4720582862662308865203136,3477510013836227743706796,2798674508964894763748506,3482343360055264556904880,2798677296029141912944376]),
  (307,[12575429111828113083031244,12575429111784266869748992,12494438585994949053644134,12494970131192262893700454,12494438591958066656637608,12492174985912032366076774,11881026773800411564884520,11878231628520097298113000,11881041274384232119110400,12575429111784124047829132,6303046312612959835823744,12492703717563290266263934,12492172173753713830142044,7161416272249632629266480,9044154328422306032521180,9044158873381432188166300]),
  (313,[14964472137505905636877892,14964472137457608510502576,9505934710223020060936696,9496616217723316641753780,14580312809147583459509716,14579095696814970957245140,10542410272798361381428756,14013910075626992347253016,8727088700179868678749780,14584284924114271650147988,8741579906935053058872440,14964472137457454206191316,14579095699893563361428800,10555988647626107944824552,8741590126800227935745470,10555988665910417276684032,7488188539085019280363678,5493109061314364654877496,14585495717588989022719402,9489757599960060101012824,10542377098794717598687018,10542410291059062213814040])]

set_option maxRecDepth 12000 in
theorem class0_ok : class0 = 16948139342776256103313639000524525429932747962946902420377999410462496423171035701253524037632 := by decide +kernel

end SquareTransfer
end

section
/-! Rational lower and upper bounds for real logarithms. -/

namespace Polygonal456.Calc
open Real Finset

def terms (x : ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 => terms x n + x^(2*n+1)/(2*n+1)

lemma expand (x : ℚ) (n : ℕ) :
    (terms x n : ℝ) = ∑ i ∈ range n, (x:ℝ)^(2*i+1)/(2*i+1) := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    rw [terms,sum_range_succ,Rat.cast_add,ih]
    push_cast
    rfl

def base (a : ℚ) (k : ℕ) := (a - 2^k)/(a + 2^k)

def main (a : ℚ) (k : ℕ) := 2*terms (base a k) 14
def rest (a : ℚ) (k : ℕ) := 2*((base a k)^29/(1-(base a k)^2))
def lo (a : ℚ) (k : ℕ) := main a k + k*6931471805599/10000000000000
def hi (a : ℚ) (k : ℕ) := main a k + rest a k + k*6931471805600/10000000000000

lemma bounds (a : ℚ) (k : ℕ) (ha : 2^k ≤ a) :
    (main a k:ℝ) ≤ log a - k*log 2 ∧ log a - k*log 2 ≤ ((main a k+rest a k:ℚ):ℝ) := by
  let x := (base a k:ℝ)
  have hx : x = ((a:ℝ)-2^k)/(a+2^k) := by unfold x base; push_cast;rfl
  have h₁ : (2:ℝ)^k ≤ a := by exact_mod_cast ha
  have h₂ : 0 < (a:ℝ) := lt_of_lt_of_le (by positivity) h₁
  have h₃ : 0 ≤ x := by rw [hx];exact div_nonneg (by linarith) (by positivity)
  have h₄ : x < 1 := by
    rw [hx,div_lt_iff₀ (by positivity)]
    linarith [(show 0 < (2:ℝ)^k by positivity)]
  have he : (1+x)/(1-x) = (a:ℝ)/2^k := by
    rw [div_eq_div_iff (by linarith) (by positivity),hx]
    field_simp
    ring
  have hl := sum_range_le_log_div h₃ h₄ 14
  have hu := log_div_le_sum_range_add h₃ h₄ 14
  rw [he,log_div h₂.ne' (by positivity),log_pow] at hl hu
  rw [← expand (base a k)] at hl hu
  unfold main rest
  push_cast
  dsimp only [x] at hu
  norm_num at hu
  constructor <;> linarith only [hl,hu]

lemma log2 : 0.6931471805599 ≤ log 2 ∧ log 2 ≤ 0.6931471805600 := by
  have h := bounds 2 0 (by decide)
  have h₁ : ((6931471805599/10000000000000:ℚ):ℝ) ≤ (main 2 0:ℝ) :=
    Rat.cast_le.mpr (by decide +kernel)
  have h₂ : ((main 2 0+rest 2 0:ℚ):ℝ) ≤ ((6931471805600/10000000000000:ℚ):ℝ) :=
    Rat.cast_le.mpr (by decide +kernel)
  norm_num at h h₁ h₂
  constructor <;> linarith

lemma bracket (a : ℚ) (k : ℕ) (ha : 2^k ≤ a) :
    (lo a k : ℝ) ≤ log a ∧ log a ≤ (hi a k : ℝ) := by
  have h := bounds a k ha
  rw [Rat.cast_add] at h
  have h₁ := mul_le_mul_of_nonneg_left log2.1 (Nat.cast_nonneg (α:=ℝ) k)
  have h₂ := mul_le_mul_of_nonneg_left log2.2 (Nat.cast_nonneg (α:=ℝ) k)
  unfold lo hi
  push_cast
  constructor <;> linarith only [h,h₁,h₂]

lemma lower (a b : ℚ) (k : ℕ) (ha : 2^k ≤ a) (h : b ≤ lo a k) : (b:ℝ) ≤ log a :=
  (Rat.cast_le.mpr h).trans (bracket a k ha).1

lemma upper (a b : ℚ) (k : ℕ) (ha : 2^k ≤ a) (h : hi a k ≤ b) : log a ≤ (b:ℝ) :=
  (bracket a k ha).2.trans (Rat.cast_le.mpr h)

end Polygonal456.Calc
end

section
/-! Coefficients for the completed L-value and the local weights.
The three interior maxima of the zero kernel occur at rational points. -/

noncomputable section
namespace Polygonal456.Ideals
open Real Set

def mix (f : ℝ → ℝ) := 2117034318595078615171891200*f (3/4) - 13893952634299517221970841600*f (1) + 
    41580712748763352087663346600*f (5/4) - 71791757996170784014599861760*f (3/2) + 
    76211523058569681408320606808*f (7/4) - 49344200026414453415307624448*f (2) + 
    17949220052286632745106329600*f (9/4) - 2819866011622239633857126400*f (5/2)

def kernel (t : ℝ) := mix fun x => log (1+(x+x^2)*t)

lemma peak1 : kernel (1/100) ≤ 0 := by
  have h0 := Calc.upper (1621/1600) (13039613512/1000000000000) 0 (by decide +kernel) (by decide +kernel)
  have h1 := Calc.lower (51/50) (19802627292/1000000000000) 0 (by decide +kernel) (by decide +kernel)
  have h2 := Calc.upper (329/320) (27736754976/1000000000000) 0 (by decide +kernel) (by decide +kernel)
  have h3 := Calc.lower (83/80) (36813973118/1000000000000) 0 (by decide +kernel) (by decide +kernel)
  have h4 := Calc.upper (1677/1600) (47002853600/1000000000000) 0 (by decide +kernel) (by decide +kernel)
  have h5 := Calc.lower (53/50) (58268908119/1000000000000) 0 (by decide +kernel) (by decide +kernel)
  have h6 := Calc.upper (1717/1600) (70574952674/1000000000000) 0 (by decide +kernel) (by decide +kernel)
  have h7 := Calc.lower (87/80) (83881483976/1000000000000) 0 (by decide +kernel) (by decide +kernel)
  unfold kernel mix
  norm_num at *
  linarith

lemma peak2 : kernel (1/10) ≤ 0 := by
  have h0 := Calc.upper (181/160) (123323216036/1000000000000) 0 (by decide +kernel) (by decide +kernel)
  have h1 := Calc.lower (6/5) (182321556789/1000000000000) 0 (by decide +kernel) (by decide +kernel)
  have h2 := Calc.upper (41/32) (247836163909/1000000000000) 0 (by decide +kernel) (by decide +kernel)
  have h3 := Calc.lower (11/8) (318453731114/1000000000000) 0 (by decide +kernel) (by decide +kernel)
  have h4 := Calc.upper (237/160) (392886325906/1000000000000) 0 (by decide +kernel) (by decide +kernel)
  have h5 := Calc.lower (8/5) (470003629241/1000000000000) 0 (by decide +kernel) (by decide +kernel)
  have h6 := Calc.upper (277/160) (548843690958/1000000000000) 0 (by decide +kernel) (by decide +kernel)
  have h7 := Calc.lower (15/8) (628608659418/1000000000000) 0 (by decide +kernel) (by decide +kernel)
  unfold kernel mix
  norm_num at *
  linarith

lemma peak3 : kernel (8/15) ≤ 0 := by
  have h0 := Calc.upper (17/10) (530628251067/1000000000000) 0 (by decide +kernel) (by decide +kernel)
  have h1 := Calc.lower (31/15) (725937003378/1000000000000) 1 (by decide +kernel) (by decide +kernel)
  have h2 := Calc.upper (5/2) (916290731879/1000000000000) 1 (by decide +kernel) (by decide +kernel)
  have h3 := Calc.lower (3) (1098612288664/1000000000000) 1 (by decide +kernel) (by decide +kernel)
  have h4 := Calc.upper (107/30) (1271631452804/1000000000000) 1 (by decide +kernel) (by decide +kernel)
  have h5 := Calc.lower (21/5) (1435084525285/1000000000000) 2 (by decide +kernel) (by decide +kernel)
  have h6 := Calc.upper (49/10) (1589235205121/1000000000000) 2 (by decide +kernel) (by decide +kernel)
  have h7 := Calc.lower (17/3) (1734601055384/1000000000000) 2 (by decide +kernel) (by decide +kernel)
  unfold kernel mix
  norm_num at *
  linarith

lemma peak4 : kernel (4) ≤ 0 := by
  have h0 := Calc.upper (25/4) (1832581463753/1000000000000) 2 (by decide +kernel) (by decide +kernel)
  have h1 := Calc.lower (9) (2197224577332/1000000000000) 3 (by decide +kernel) (by decide +kernel)
  have h2 := Calc.upper (49/4) (2505525936995/1000000000000) 3 (by decide +kernel) (by decide +kernel)
  have h3 := Calc.lower (16) (2772588722235/1000000000000) 4 (by decide +kernel) (by decide +kernel)
  have h4 := Calc.upper (81/4) (3008154793557/1000000000000) 4 (by decide +kernel) (by decide +kernel)
  have h5 := Calc.lower (25) (3218875824864/1000000000000) 4 (by decide +kernel) (by decide +kernel)
  have h6 := Calc.upper (121/4) (3409496184481/1000000000000) 4 (by decide +kernel) (by decide +kernel)
  have h7 := Calc.lower (36) (3583518938452/1000000000000) 5 (by decide +kernel) (by decide +kernel)
  unfold kernel mix
  norm_num at *
  linarith

lemma mix_deriv {f f' : ℝ → ℝ → ℝ} {t : ℝ}
    (hd : ∀ x : ℝ, 0 < x → x ≤ 5/2 → HasDerivAt (f x) (f' x t) t) :
    HasDerivAt (fun y => mix (fun x => f x y)) (mix (fun x => f' x t)) t := by
  exact ((((((((hd (3/4) (by norm_num) (by norm_num)).const_mul 2117034318595078615171891200).sub
    ((hd (1) (by norm_num) (by norm_num)).const_mul 13893952634299517221970841600)).add
    ((hd (5/4) (by norm_num) (by norm_num)).const_mul 41580712748763352087663346600)).sub
    ((hd (3/2) (by norm_num) (by norm_num)).const_mul 71791757996170784014599861760)).add
    ((hd (7/4) (by norm_num) (by norm_num)).const_mul 76211523058569681408320606808)).sub
    ((hd (2) (by norm_num) (by norm_num)).const_mul 49344200026414453415307624448)).add
    ((hd (9/4) (by norm_num) (by norm_num)).const_mul 17949220052286632745106329600)).sub
    ((hd (5/2) (by norm_num) (by norm_num)).const_mul 2819866011622239633857126400)

end Polygonal456.Ideals
end
end

section
namespace Polygonal456.PlaneTest.Packet
open Wire

def list139 : List Packet := [
  ⟨⟨⟨139,1,50,0x85871183738b8b8586844e8a16851926777ddf90a827dec67967087854b8a1572848784864e8b198716267886216fa827dd3a7967084161c555d59481417154e8887198527f7961193a6a75de2a3670861912233000761b181a4e8985168727f89dfb72a6a8be66616708a8b720d52015f898a881b858a0609267885df6fa82826c686e7088063117646a500407051b84098b8a27f89e0572a6a7459a9ee708b8a0c2b143b0d888b891b878b090626777e2190a828253a86e7089096527108a1e0b080a1b86068a8b27f795ef93a6a8a61e5ce7080265f56175a1c242725e48082812927f7d1ea7a27375284a126782813511631e22838082e48129268226790a005f267802008028b818287892e5837808381e4822629812676fa00a1267802008028b83297119127a182b282ae48381822627f7d2167a2738b17c5f26778226504247c3b2023211b7d2f56511ef885cb51a2284666b6e287a56056e4e796b5457551b7c51222f2378cdd55a9da74552b0e28792f253a60550c2d2e2c1b7f2251561ef68e1190a22924c28ce287b51786f72667f5350521b7e562f222376d5e3999da904fe5ce287c5e2028472b085c5f5d4e7a23592d2376d61d999da6ff02a36287e5946014b15805b585a4e7b2d5e232378ce2b5a9da8beae4f6287d23417e55567e2122204e785e2d591ef68def90a226df3e736287f2d60283e2a6e2f2c2e4e7959235e1ef8863551a227bd9a49628677270341536197073714e6d1327605a76d605a59aa83de28b6886527161f2088422526241b6f60721358f80e21909928a6a2a4e5866132d226f5d62111210b16e7260275fb78a36a126185104a72196460492080120e626163e46c27137263781a34ad207781e8bc1fb6f257a595e20052724264e6501776858f885e58199273d3a616586d77811c54198a7576741b676825015a792e055a9aa7c5e274e886e017a486f320b030002b1662568775fb90a2a71261730bc712196c684930700d546a696be46477012563796a04832076c0c8981fb732a2d6c252149282b291b76671e6398f8861b819928c6c69ee58711e164684782d1c1f1db175632a679fb909d6712618d3448f219726770361316266566644e772a631e9a792dfb5a9aa83e1e8b6887063600b5b505a616260e4741e672aa37969fc8320794338681fb60644131177e68666567e4683d47702377e9cc5320778218bc1fb62474625270486454644e46970643d1ef921da501e37f1c4a7267613d20551a68073f3c3ee46a6470471ef681f6a41e38d11c7d267637078470f6b69727173e46b473d6423769a047d207940c8681fb776d25138702576f6c6e1b722b0f6b9a76d5fba59aa7c61e74e88750f057b41607c0d0e0cb1716b6d2b9fb789caa12617b2fc59219762b6510186123292a284e736d6b0f98f80ddf9099275d5e5b658746b7142744527696a68e4700f2b6da37819ccad20788218441fb686c8718145b306e6d6fe460423b74237699fc7d2076c338981fb6a3b35294b753a393a38e461746c421ef92226501e38123c5926769425f26471365404341e4626c743b1ef6820aa41e3732e4832676b74653a885466767577e4633b426c2377ea3453207881e8441fb535a0c3a058756585b59b15a0a7b549fb9820c501f58424874285517b316c0f4703797a781b59545a0aa3792e1d669da907025ce28520a7268825c75080b09e45b5a547b98f8c2128c1e3932b4b32075054124c07235d5655574e587b0a5a9a78b5dd69a3a8fed2af5f857071c04233863050604e45d7a5f5058f8621e981e39126cb9207555f4b0b096c835d5e5cb15f50077a5fb6820cb01f57c2488c285567a80022a0989787b791b5e07505f6377362ba59da746aeb0e285450437d0043815251534e5c5f7a075a774e2396a3a8fd2eaf5f85b1b608710671f191a18e452537e5c98f861e2981e36f19447207597e7f706e5f797c7f7d4e515c1b53a37735d5a59da8bd524f6285a53297f794f7d515250b1531b5c7e9fb681f4b01f5841b874285585c45807770605e5d5f1b507e531b9a774ddd96a3a706d250df85f55270e871c14575456b1557c15585fb981f4501f57c1b88c2855d151d0d6e3724171416e45758557c58f8c1ee8c1e36d14c4d2075e7c614910303e7e7d7f4e5655581563792de3669da6fcfea36285c58610611866c5a595b1b54157c555a78b62369a3a7052e50df84a1d7c143e2e551f1c1e4e4e45123e237945e993a2291f1a615e0481267410b44391013114e4f3e1d4523789e2fa8a2275d76b55e04b458a702e2f454744464e4c1d3e121ef8fe2b8aa6a73cb6855e0493e86286503123c3f3d4e4d12451d1ef855c99fa6a81f025b5e04d3a1323554632383b391b4941020d1ef8fdd58aa6a8c74a7ade04f020a245805460003011b480d3a412379461793a226e4e69ede04c417781306f334340421b4b3a0d021ef856379fa6a7e4fea4de04e0d2f807f89170f0c0e1b4a02413a23789dd1a8a228a68a4ade03b6a12022c085e686b69e43d4d1a325ef6e1dab01e3811c459267391a041f2d4a4b181b19b13f326a4d5cb952147a1c592338922253a4d5d27214d644f4c4e1b3e6a321a5ef7062b75a6a8c4b67ade038320b581c344e3033314e3c1a4d6a67f80e17909aa71e4eaf5b03f0b54285c3e58090a08b1394961335cb7d1ccaa1c57a1884a2253d616b463b7616636062e43b330b495ef9820a5c1e38d2e47d2673e492f2e3635404b484a4e3a0b33615ef7ae3760a6a81cfe5b5e03c331a3b2a41113132301b3861490b67f885f3819aa70576aadb043170068530f31151614b146694c379cb7d234aa1c586278b6225414c55520151434e4d4f1b453717699ef7adc960a6a7e702a4de0426903676f0c016b686ae44717374c9ef981f65c1e37311c83267403736490425093536344e444c6917a7f8860d819aa8fe8a555b047623e763f7f85606361e442054b359ef6e226b01e37f23ca7267454b1807116238494a484e413562059ef705d575a6a73f4a855e046051e206e4e10070406b14362354b9cb951ec7a1c56e0c86e22544356a5c223a5b3734361b404b0562a7f80de9909aa8e5b250db0333c3c441781523e3d3f1b3238312ea7f77e0d7e9aa7068aaadb031312672051a77333032b1312e3c38a8b80200801f56c200bc1f532380f676910413a393b4e333c2e31a7f7f5e96f9aa71db2af5b0302e3f014d0e442c2f2de43031383ca7f8920a921b3711c4ad1a73740663e6449254241434e3536442167f77df37e9aa8fd76555b035448973414b714645471b3721403667f7f6176f9aa8e64e50db03636333f033f2b343735b13640214468b80200801f594200441f53421843d306351232022e43444364067f891f6921b38f23c531a7237d59634c244d7f7c7e4e227834249ef976116fa226dcc27362821341e834e184f363537e421247d78a7f7720a6e1b38f1c4531a72278097d316e047a797b1b237d24349ef77e35aea228459ab6e2820240965491b0a262527b12034787d9cb6e1e05c2557a2c09219527651e2b1b317b6764661b25806f2058f7f5df6f9928a55ea4e58256f593a7506786d6e6c4e2720658058f77e1b7e99273ec6616582680843f2e1702828183e42665206f67f83216862737517ca12672420336d601115222123b1246f80655cb92220a42557a140921952b7689724264137477754e2a73832c98f7f6216f99275ea25b65829836613046d1b818280e4292c7673a7f831ea862738b2845f2672a733f2628333c7172701b2b762c8398f77de57e9928c53a9ee58282c0f0144522f2e2d2fb1288373769cb921e0a4255862c06e1952f79260f68655c7b787a1b2d307f285ef975ef6fa229273e8ce282d7f3c2f2c82007d7e7c4e2f2879305ef77dcbaea227be66496282e306a6e101f6f323133e42e79287f67f771f66e1b37123cad1a72c281e27670b732a292bb12c7f30795cb6e2205c255861406e195030e18051357210c0f0de4114f6e045a7879d8712678c2f0a41cb016e3e2a0084826c6f6db113040e4f5fb6f9d68f2617334471219024f36232a14064d4e4c1b120e046e6376bde96ca226e71a9ede0000403044783530605074e106e4f0e58f735f163a6a85e12975800757551d36262c555654e41588460058f7a1e2681e391194b92070546003b800736444745b1170057885cb6b214861c56e3386e22506881a3d2877728a898b1b1657004667f765fb8da6a746669ee7004002f0460802e0201034e1446885758f8ce0f9ca6a85dee975800b3f6b404148293d3e3cb11a52890c9cb83234561c57a2784a2250989541a6a426d8b888a1b190c3f52a7f86e116ca6a8a5e25ce700a520b6d07287a505351e41b3f0c8998f741ee741e39314cb3207080c5d884b531d0e0d0f4e1889523f98f8e5fd99a6a87e5a915800f750407452761777476b11e034e089fb87a365f2617b104592190d4e1215194c744c4f4d1b1d087503a377662f57a228a5764ade00e032f452f4028010200e41f75084e9a778a288f2678c110a41cb0c08771d0939350a090b4e1c4e037598f71e0366a6a87da69158013660a1a620a3f646765b101481f145fb879ca5f261852fca7219111f13195f74341d1e1ce4031466485a7789d88f267742f05c1cb124886642985704a494b4e0266141f637765d157a2275e8ab55e010148a6a347d3d1615171b001f486658f71dfd66a6a7865a6ed8017436770677120414240b105845d105cb831cc561c586188b6225155d7c153d2c0f5f5c5ee40710438458f74212741e36d2b44d2071684614b573c598685874e0643105d67f86def6ca6a75e1ea367014106129307b471211131b045d844358f8e60399a6a785a66ed801b5b1d7605691a595a58e40a39861c98f7a21e681e36f26c4720719862782131d2a8487854e091c5b39a7f766058da6a8bd9a616701a3945412b734a3b383ab10b5b1c869cb6b1ec861c5920c892225181c2988702d6a1e1d1f1b0886395b98f8cdf19ca6a7a61268d801f117f8a545e4c131012e40e714a189a787a2871267741105c1cb1d4a600a022967484b494e0d181171a376be176ca2291ce6615e01e714307763d87737072b10f11184a9fb6fa2a8f2618d0bc8f2191c1880141822881a191b1b0c4a711198f7360f63a6a7a5ee68d80⟩, [⟨1,0x44154050114044014545015545005515545⟩,⟨2,0x33323302331121033113330301223331100⟩,⟨4,0xb05070b07060603090c09070d010b0603⟩,⟨8,0xf007f00af008f004f00ee007500af006d⟩,⟨16,0xff7f0000fbbf00002e9600009e25⟩,⟨32,0xffffffb3000000003f5fe939⟩,⟨64,0xd13⟩,⟨128,0x2ec⟩,⟨64,0xb877445e4d865c12⟩,⟨32,0xce7f6f89000000002e5fe9b3⟩,⟨16,0xdbb90000fbbf000024120000211c⟩,⟨8,0x4002f0014009a00b4000600c300160076⟩,⟨4,0x301090a080c0c0002050a0901030a0d03⟩,⟨2,0x11001120113303211331112123001113322⟩,⟨1,0x44154050114044014545015545005515545⟩], [⟨1,0x55555554545454555554445454555445544⟩,⟨2,0x33333333333333333333333333333333333⟩,⟨4,0xf0f0f0f000f0f0f0f0f0f0f0f0f0f0f0f⟩,⟨8,0xf00ff00f000ff00ff000000ff00ff00ff⟩,⟨16,0xffff0000ffff000000ff0000ffff⟩,⟨32,0xffffffff0000000000ffffff⟩,⟨64,0xfff⟩,⟨64,0xff00000000000fff⟩,⟨32,0xffffffff0000000000ffffff⟩,⟨16,0xff0000ffff000000ff0000ffff⟩,⟨8,0xf00ff00f000ff00ff0000000000000000⟩,⟨4,0xf0f0f0f0000000f0f0f00000000000000⟩,⟨2,0x30003112020212130112221212111221122⟩,⟨1,0x5050001010101005001110101000110011⟩],
    (fun | .Z => [⟨1,0x55555555555555555555555555555555555⟩,⟨2,0x33333333333333333333333333333333333⟩] | .U => [⟨1,0x55555555555555555555555555555555555⟩] | .W => [⟨2,0x33333333333333333333333333333333333⟩])⟩,[⟨1,0x44444444444444444444444444444444444⟩,⟨2,0x33333333333333333333333333333333333⟩,⟨4,0xf0f0f0f000f0f0f0f0f0f0f0f0f0f0f0f⟩,⟨8,0xf00ff00f000ff00ff000000ff00ff00ff⟩,⟨16,0xffff0000ffff000000ff0000ffff⟩,⟨32,0xffffffff0000000000ffffff⟩,⟨64,0xfff⟩,⟨64,0xff00000000000fff⟩,⟨32,0xffffffff0000000000ffffff⟩,⟨16,0xff0000ffff000000ff00000000⟩,⟨8,0xff000f000000ff0000000000000000⟩,⟨4,0xf0000000f000000000000000000000000⟩,⟨2,0x12222111212111121111111111111111111⟩,⟨1,0x11444444444444411444444444444444444⟩],5,3,36⟩]

set_option maxRecDepth 65535 in
theorem good139 : Good list139 := by
  unfold Good
  decide +kernel

end Polygonal456.PlaneTest.Packet
end

