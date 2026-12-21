import Mathlib
import Conjectures.AbelianCayleyHamilton.ElementaryAbelianBasisPlusOne.Switching

namespace LiftOdd
noncomputable section
open Finset Function CaySq
open scoped Classical
variable {p n m i j k l r : ℕ} [Fact p.Prime]
variable {z a b c s t u v : ZMod p}
variable {pos : ℕ → ℕ → ℕ} {M : ℕ → Finset ℕ} {twist : ℕ → ZMod p}
variable {a₁ b₁ d e : ℕ}

/- A reserve of secondary edges. Positions are measured in
   cycle zero. Only the larger ends need a spacing condition. -/
def lo (pos : ℕ → ℕ → ℕ) (i j : ℕ) := min (pos i j) (pos i (j+1))
def hi (pos : ℕ → ℕ → ℕ) (i j : ℕ) := max (pos i j) (pos i (j+1))

def Mark (k : ℕ) (M : ℕ → Finset ℕ) (i j : ℕ) :=
  0 < i ∧ i < k ∧ j ∈ M i

structure Reserve (p n k : ℕ) (pos : ℕ → ℕ → ℕ) (M : ℕ → Finset ℕ) : Prop where
  size : ∀ i, 0 < i → i < k → (M i).card=p-1
  span : ∀ i j, Mark k M i j → j+1<n ∧ lo pos i j < hi pos i j ∧ hi pos i j + p < n
  apart : ∀ i j, Mark k M i j → ∀ a b, Mark k M a b →
    (lo pos i j = lo pos a b → i=a ∧ j=b) ∧
    (hi pos i j = hi pos a b → i=a ∧ j=b) ∧
    hi pos i j ≠ lo pos a b ∧ (p=3 → hi pos i j + 1 ≠ hi pos a b)

/- The table records the origin of the parent edge at each position.
   A cycle with nonzero monodromy keeps all its edges. -/
structure Table (k : ℕ) (pos : ℕ → ℕ → ℕ) (M : ℕ → Finset ℕ) (twist : ℕ → ZMod p) where
  kind : ℕ → ℕ
  idx : ℕ → ℕ
  nil : ∀ e, kind e=0 → idx e=e
  real : ∀ e, kind e≠0 → Mark k M (kind e) (idx e) ∧ twist (kind e)=0 ∧ lo pos (kind e) (idx e)=e
  full : ∀ i j, Mark k M i j → twist i=0 → kind (lo pos i j)=i ∧ idx (lo pos i j)=j

set_option maxHeartbeats 1000000 in
lemma Reserve.table (h : Reserve p n k pos M) (twist : ℕ → ZMod p) :
    Nonempty (Table k pos M twist) := by
  let Q := fun e (y : ℕ × ℕ) => Mark k M y.1 y.2 ∧ twist y.1=0 ∧ lo pos y.1 y.2=e
  let T := fun e => if hx : ∃ y, Q e y then hx.choose else (0,e)
  have hn (e) : T e = (0,e) ∨ Q e (T e) := by
    unfold T
    split
    · rename_i he;exact .inr he.choose_spec
    exact .inl rfl
  refine ⟨fun e => (T e).1,fun e => (T e).2,?_,?_,?_⟩
  · intro e he
    rcases hn e with hh|hh
    · rw [hh]
    exact False.elim (hh.1.1.ne' he)
  · intro e he
    exact (hn e).resolve_left (fun ht => he (by rw [ht]))
  intro i j hij ht
  have he : ∃ y, Q (lo pos i j) y := ⟨(i,j),hij,ht,rfl⟩
  have hh : Q (lo pos i j) (T (lo pos i j)) := by
    rw [show T (lo pos i j) = he.choose from dite_eq_left he]
    exact he.choose_spec
  exact (h.apart _ _ hh.1 _ _ hij).1 hh.2.2

variable {T : Table k pos M twist} {w : ℕ → ℕ → ZMod p}
variable {Y : Type} [AddCommGroup Y] [Fintype Y] {q : ℕ → ℕ → Y}
variable {G₀ : SimpleGraph Y} {φ : Y → Y → ZMod p}
variable {A ι : Type} [AddCommGroup A] [Fintype A] {P : ℕ → ZMod p → A}
variable {x y : A} {f g : Net A}

lemma Table.uniq (T : Table k pos M twist) (hh : T.kind e=T.kind d) (hi : T.idx e=T.idx d) :
    e=d := by
  by_cases hk : T.kind e=0
  · exact (T.nil e hk).symm.trans (hi.trans (T.nil d (hh.symm.trans hk)))
  have he := (T.real e hk).2.2
  rw [hh,hi] at he
  exact he.symm.trans (T.real d (fun ht => hk (hh.trans ht))).2.2

set_option maxHeartbeats 1000000 in
lemma Table.count (T : Table k pos M twist) (h : Reserve p n k pos M) (hi : i≠0) :
    ((Finset.range (n-1)).filter (fun e => T.kind e=i)).card =
      if i<k ∧ twist i=0 then p-1 else 0 := by
  split
  · rename_i ht
    rw [← h.size i (by omega) ht.1]
    refine card_bij (fun e _ => T.idx e) ?_ ?_ ?_
    · intro e he
      have he' := (mem_filter.mp he).2
      rw [← he']
      exact (T.real e (fun hc => hi (he'.symm.trans hc))).1.2.2
    · intro e he d hd heq
      exact T.uniq ((mem_filter.mp he).2.trans (mem_filter.mp hd).2.symm) heq
    intro j hj
    have hh : Mark k M i j := ⟨by omega,ht.1,hj⟩
    have hm := h.span _ _ hh
    exact ⟨lo pos i j,mem_filter.mpr ⟨mem_range.mpr (by omega),(T.full i j hh ht.2).1⟩,
      (T.full i j hh ht.2).2⟩
  rename_i ht
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  intro e _ he
  have hh := T.real e (fun hc => hi (he.symm.trans hc))
  rw [he] at hh
  exact ht ⟨hh.1.2.1,hh.2.1⟩

def Table.tgt (T : Table k pos M twist) (e : ℕ) :=
  if T.kind e=0 then e+1 else hi pos (T.kind e) (T.idx e)

def Table.starts (T : Table k pos M twist) (e : ℕ) :=
  pos (T.kind e) (T.idx e)=e

def Table.left (T : Table k pos M twist) (w : ℕ → ℕ → ZMod p) (e : ℕ) :=
  (if T.kind e=0 ∨ T.starts e then w (T.kind e) (T.idx e) else w (T.kind e) (T.idx e+1)) - w 0 e
def Table.right (T : Table k pos M twist) (w : ℕ → ℕ → ZMod p) (e : ℕ) :=
  (if T.kind e=0 ∨ T.starts e then w (T.kind e) (T.idx e+1) else w (T.kind e) (T.idx e)) - w 0 (T.tgt e)

def Table.tree (T : Table k pos M twist) (h : Reserve p n k pos M) (w : ℕ → ℕ → ZMod p) :
    Tree p n where
  dst := T.tgt
  kind := T.kind
  left := T.left w
  right := T.right w
  later := by
    intro e he
    rw [tgt]
    split
    · exact ⟨by omega,he⟩
    rename_i hn
    have hh := T.real e hn
    have := h.span _ _ hh.1
    omega
  plain := by
    intro e he hk
    simp [left,right,tgt,hk,T.nil e hk]
  few := by
    intro i hi
    rw [T.count h hi]
    have := (Fact.out : p.Prime).two_le
    split <;> omega
  early := by
    intro e he hk
    rw [tgt,ite_eq_right hk]
    exact (h.span _ _ (T.real e hk).1).2.2
  distinct := by
    intro e he hk d hd hl
    rw [tgt,tgt,ite_eq_right hk,ite_eq_right hl]
    have ha := T.real e hk
    have hb := T.real d hl
    obtain ⟨_,hu,hv,hw⟩ := h.apart _ _ ha.1 _ _ hb.1
    rw [hb.2.2] at hv
    exact ⟨fun hh => T.uniq (hu hh).1 (hu hh).2,hv,hw⟩

def layer (q : ℕ → ℕ → Y) (w : ℕ → ℕ → ZMod p) (i j : ℕ) (z : ZMod p) :=
  (q i j, z+w i j)

set_option maxHeartbeats 1000000 in
lemma Table.fits (T : Table k pos M twist) (h : Reserve p n k pos M) (w : ℕ → ℕ → ZMod p)
    (hq : ∀ i < k, ∀ j < n, q 0 (pos i j) = q i j) (e : ℕ) (z : ZMod p) :
    exchange (layer q w (T.kind e) (T.idx e)) (layer q w (T.kind e) (T.idx e+1)) z =
      exchange (fromCol (T.tree h w) (layer q w 0) e) (toCol (T.tree h w) (layer q w 0) e) z := by
  change _ = exchange (fun x => layer q w 0 e (x + T.left w e))
    (fun x => layer q w 0 (T.tgt e) (x + T.right w e)) z
  by_cases ht : T.kind e=0
  · simp [left,right,tgt,ht,T.nil e ht]
  have hh := T.real e ht
  have hu := h.span _ _ hh.1
  have hj := hq _ hh.1.2.1 (T.idx e) (by omega)
  have hl := hq _ hh.1.2.1 _ hu.1
  have he := hh.2.2
  have hd : T.tgt e = hi pos (T.kind e) (T.idx e) := ite_eq_right ht
  unfold lo at he
  unfold hi at hd
  by_cases hs : T.starts e
  · have ha : pos (T.kind e) (T.idx e)=e := hs
    have hb : pos (T.kind e) (T.idx e+1)=T.tgt e := by omega
    rw [ha] at hj
    rw [hb] at hl
    simp only [left,right,hs,or_true,ite_true,layer,hj,hl,add_assoc,sub_add_cancel];rfl
  have ha : pos (T.kind e) (T.idx e)=T.tgt e := by unfold starts at hs;omega
  have hb : pos (T.kind e) (T.idx e+1)=e := by unfold starts at hs;omega
  rw [ha] at hj
  rw [hb] at hl
  rw [exchange_swap]
  simp only [left,right,hs,ht,or_false,ite_false,layer,hj,hl,add_assoc,sub_add_cancel];rfl

def Table.assign (T : Table k pos M twist) (h : Reserve p n k pos M) (w : ℕ → ℕ → ZMod p)
    (hk : 0 < k) (hq : ∀ i < k, ∀ j < n, q 0 (pos i j) = q i j) :
    Dispatch (T.tree h w) k (layer q w) twist where
  idx := T.idx
  bound := by
    intro e he
    change T.kind e < k ∧ _
    by_cases ha : T.kind e=0
    · rw [ha,T.nil e ha];omega
    have hh := (T.real e ha).1
    have := (h.span _ _ hh).1
    exact ⟨hh.2.1, by omega⟩
  unique := fun _ _ _ _ h₁ h₂ => T.uniq h₁ h₂
  same := fun e _ => T.nil e
  quota := by
    intro i hi hn
    have hh := T.count h hn
    simp only [hi,true_and] at hh
    exact hh
  fits := fun e _ => T.fits h w hq e

/- Cycles on the quotient, with the closing vertex repeated at n.
   We need only coverage. Exact multiplicity follows from row sums. -/
structure Lists (G₀ : SimpleGraph Y) (n k : ℕ) (q : ℕ → ℕ → Y) : Prop where
  all : ∀ i < k, ∀ x, ∃ j < n, q i j=x
  inj : ∀ i < k, ∀ j < n, ∀ l < n, q i j=q i l → j=l
  wrap : ∀ i < k, q i n=q i 0
  cover : ∀ x y, G₀.Adj x y → ∃ i < k, ∃ j < n,
    (q i j=x ∧ q i (j+1)=y) ∨ (q i j=y ∧ q i (j+1)=x)

def offset (φ : Y → Y → ZMod p) (q : ℕ → ℕ → Y) (i j : ℕ) :=
  ∑ l ∈ Finset.range j, φ (q i l) (q i (l+1))

lemma Lists.chart (h : Lists G₀ n k q) (w : ℕ → ℕ → ZMod p) (hi : i<k) :
    Chart n (layer q w i) := by
  constructor
  · rintro ⟨x,z⟩
    obtain ⟨j,hj,rfl⟩ := h.all i hi x
    exact ⟨j,hj,z - w i j,by simp [layer]⟩
  intro j hj l hl z u he
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  obtain rfl := h.inj i hi j hj l hl h₁
  exact ⟨rfl,add_right_cancel h₂⟩

def lifted (n k : ℕ) (q : ℕ → ℕ → Y) (φ : Y → Y → ZMod p) :=
  let R := layer q (offset φ q)
  pillar n (R 0) + ∑ i ∈ Finset.range k, sweepNet n (R i)

lemma Lists.wind (h : Lists G₀ n k q) (φ : Y → Y → ZMod p) (hi : i<k) (z : ZMod p) :
    layer q (offset φ q) i n z = layer q (offset φ q) i 0 (z + offset φ q i n) := by
  simp [layer,h.wrap i hi,offset]

lemma Lists.pack (h : Lists G₀ n k q) (hr : Reserve p n k pos M)
    (hq : ∀ i < k, ∀ j < n, q 0 (pos i j) = q i j)
    (hp : 2<p) (ho : p % 2=1) (hn : p ≤ n) (hk : 0<k) (φ : Y → Y → ZMod p) :
    Packed (lifted n k q φ) := by
  obtain ⟨T⟩ := hr.table (fun i => offset φ q i n)
  exact (T.assign hr (offset φ q) hk hq).pack hp ho hn hk
    (fun _ hi => h.chart _ hi) (fun _ hi => h.wind φ hi)

lemma exact_cover (G : SimpleGraph A) (hf : Good f) (hr : ∀ x, row (adjNet G) x = row f x)
    (hc : ∀ x y, G.Adj x y → 0 < f x y) : adjNet G = f := by
  funext x y
  refine (sum_eq_sum_iff_of_le (f:=adjNet G x) (g:=f x) ?_).mp (hr x) y (mem_univ _)
  intro v _
  by_cases h : G.Adj x v
  · rw [adjNet,bit_yes h]
    exact hc x v h
  rw [adjNet,bit_no h]
  exact hf.nn x v

lemma Chart.sweep_row (h : Chart n P) (hw : ∀ z, P n z = P 0 (z+s)) (x : A) :
    row (sweepNet n P) x = 2 := by
  rw [sweepNet,row_sum]
  have he (i) : row (sweep (P i) (P (i+1))) x =
      lineWeight (P i) x + lineWeight (P (i+1)) x := lane_row _ _ none x
  simp only [he,sum_add_distrib,h.mass]
  have hh : lineWeight (P n) x = lineWeight (P 0) x := by
    rw [show P n = (fun z => P 0 (z+s)) from funext hw,shift_weight]
  have ht := Finset.sum_range_succ' (fun i => lineWeight (P i) x) n
  rw [sum_range_succ,hh,h.mass] at ht
  omega

lemma Lists.rows (h : Lists G₀ n k q) (hk : 0<k) (φ : Y → Y → ZMod p) (x) :
    row (lifted n k q φ) x = 2*((k:ℤ)+1) := by
  let R := layer q (offset φ q)
  change row (pillar n (R 0) + ∑ i ∈ Finset.range k, sweepNet n (R i)) x = _
  rw [row_add,row_sum,(h.chart _ hk).pillar_row,
    sum_congr rfl (g:=fun _ => (2:ℤ)) (fun _ hi =>
      (h.chart _ (mem_range.mp hi)).sweep_row (h.wind φ (mem_range.mp hi)) x)]
  simp;ring

lemma good_pillar (n : ℕ) (P : ℕ → ZMod p → A) : Good (pillar n P) :=
  good_sum fun _ _ => good_sum fun _ _ => good_vert _ _

lemma good_sweepNet (n : ℕ) (P : ℕ → ZMod p → A) : Good (sweepNet n P) :=
  good_sum fun _ _ => good_sum fun _ _ => good_rail _ _ _

lemma good_lifted (n k : ℕ) (q : ℕ → ℕ → Y) (φ : Y → Y → ZMod p) :
    Good (lifted n k q φ) :=
  (good_pillar _ _).add (good_sum fun _ _ => good_sweepNet _ _)

lemma sum_hit {s : Finset ι} {q : ι → Net A} (h : ∀ i ∈ s, Good (q i))
    {i : ι} (hi : i ∈ s) (hh : 0 < q i x y) : 0 < (∑ i ∈ s, q i) x y := by
  rw [net_apply]
  exact hh.trans_le (single_le_sum (f:=fun i => q i x y) (fun _ ht => (h _ ht).nn _ _) hi)

lemma edge_hit (x y : A) : 0 < edge x y x y := by
  have hx := bit_nn (x=y ∧ y=x)
  rw [edge,bit_yes (show x=x ∧ y=y from ⟨rfl,rfl⟩)]
  omega

lemma Lists.up (h : Lists G₀ n k q) (hk : 0<k) (φ : Y → Y → ZMod p) (x : Y) (z : ZMod p) :
    0 < lifted n k q φ (x,z) (x,z+1) := by
  let R := layer q (offset φ q)
  obtain ⟨j,hj,u,hu⟩ := (h.chart (offset φ q) hk).all (x,z)
  have he : R 0 j (u+1) = (x,z+1) := by
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hu
    exact Prod.mk.injEq _ _ _ _ ▸ And.intro h₁ ((add_right_comm _ _ _).trans (congrArg (· + 1) h₂))
  have ht : 0 < vert (R 0 j) u (x,z) (x,z+1) := by
    rw [vert,he,show R 0 j u=(x,z) from hu]
    apply edge_hit
  change 0 < pillar n (R 0) _ _ + (∑ i ∈ Finset.range k, sweepNet n (R i)) _ _
  exact add_pos_of_pos_of_nonneg (sum_hit (fun _ _ => good_sum fun _ _ => good_vert _ _)
    (mem_range.mpr hj) (sum_hit (fun _ _ => good_vert _ _) (mem_univ u) ht))
    ((good_sum fun _ _ => good_sweepNet _ _).nn _ _)

set_option maxHeartbeats 1000000 in
lemma along_hit (φ : Y → Y → ZMod p) (q : ℕ → ℕ → Y) (hi : i<k) (hj : j<n)
    (z : ZMod p) :
    0 < lifted n k q φ (q i j,z) (q i (j+1),z + φ (q i j) (q i (j+1))) := by
  let R := layer q (offset φ q)
  let u := z - offset φ q i j
  have hu : R i j u = (q i j,z) := by simp [R,u,layer]
  have he : R i (j+1) u = (q i (j+1),z + φ (q i j) (q i (j+1))) := by
    simp [R,u,layer,offset,sum_range_succ,← add_assoc]
  have ht : 0 < rail (R i j) (R i (j+1)) u (q i j,z) (q i (j+1),z + φ (q i j) (q i (j+1))) := by
    rw [rail,hu,he]
    apply edge_hit
  apply add_pos_of_nonneg_of_pos ((good_pillar n (R 0)).nn _ _)
  exact sum_hit (fun _ _ => good_sweepNet _ _) (mem_range.mpr hi)
    (sum_hit (fun _ _ => good_sum fun _ _ => good_rail _ _ _) (mem_range.mpr hj)
      (sum_hit (fun _ _ => good_rail _ _ _) (mem_univ u) ht))

structure Extension (G₀ : SimpleGraph Y) (G : SimpleGraph (Y × ZMod p))
    (φ : Y → Y → ZMod p) : Prop where
  skew : ∀ x y, φ y x = -φ x y
  edges : ∀ x y a b, G.Adj (x,a) (y,b) →
    (x=y ∧ (b=a+1 ∨ a=b+1)) ∨ (G₀.Adj x y ∧ b=a+φ x y)

set_option maxHeartbeats 1000000 in
lemma Lists.total {G : SimpleGraph (Y × ZMod p)}
    (h : Lists G₀ n k q) (hk : 0<k) (he : Extension G₀ G φ)
    (hr : ∀ x, row (adjNet G) x = 2*((k:ℤ)+1)) :
    adjNet G = lifted n k q φ := by
  apply exact_cover G (good_lifted n k q φ) (fun x => (hr x).trans (h.rows hk φ x).symm)
  rintro ⟨x,a⟩ ⟨y,b⟩ ha
  rcases he.edges _ _ _ _ ha with ⟨rfl,rfl|rfl⟩|⟨hadj,rfl⟩
  · exact h.up hk _ _ _
  · rw [(good_lifted _ _ _ _).sym]
    exact h.up hk _ _ _
  obtain ⟨i,hi,j,hj,hh⟩ := h.cover x y hadj
  rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact along_hit _ _ hi hj _
  rw [(good_lifted _ _ _ _).sym]
  simpa only [he.skew (q i (j+1)) (q i j),add_neg_cancel_right] using
    along_hit φ q hi hj (a + φ (q i (j+1)) (q i j))

end
end LiftOdd

namespace LiftOdd
noncomputable section
open Finset Function CaySq
open scoped Classical
variable {p n m i j k l r : ℕ} [Fact p.Prime]
variable {z a b c s t u v : ZMod p}
variable {pos : ℕ → ℕ → ℕ} {M : ℕ → Finset ℕ} {twist : ℕ → ZMod p}
variable {a₁ b₁ d e : ℕ}
variable {B₀ C₀ : Finset ℕ}

/- Greedy reserves. Pair successive entries starting at the even
   positions. The unmatched vertex is the common final vertex. -/
structure Order (n k : ℕ) (pos : ℕ → ℕ → ℕ) : Prop where
  bound : ∀ i < k, ∀ j < n, pos i j < n
  uniq : ∀ i < k, ∀ j < n, ∀ l < n, pos i j=pos i l → j=l
  last : ∀ i < k, pos i (n-1)=n-1

def pairs (n : ℕ) := (Finset.range (n/2)).image (fun j => 2*j)
def segment (pos : ℕ → ℕ → ℕ) (i j : ℕ) := ({lo pos i j,LiftOdd.hi pos i j} : Finset ℕ)

lemma pairs_len (n : ℕ) : (pairs n).card = n/2 := by
  rw [pairs,card_image_of_injective _ (show Injective (fun j : ℕ => 2*j) by
    intro a b ha;dsimp at ha;omega),card_range]

lemma segment_iff : e ∈ segment pos i j ↔ e=pos i j ∨ e=pos i (j+1) := by
  simp only [segment,mem_insert,mem_singleton,lo,hi]
  omega

lemma Order.pair (h : Order n k pos) (hi : i<k) (ho : n % 2=1) (hj : j ∈ pairs n) :
    j+1 < n ∧ lo pos i j < LiftOdd.hi pos i j ∧ LiftOdd.hi pos i j < n-1 := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
  rw [mem_range] at ha
  have hd (l) (hl : l<n-1) : pos i l < n-1 := by
    have ht := h.bound i hi l (by omega)
    have he : pos i l ≠ n-1 := fun he => (show l≠n-1 by omega)
      (h.uniq _ hi _ (by omega : l<n) _ (by omega) (he.trans (h.last i hi).symm))
    omega
  have := hd (2*a) (by omega)
  have := hd (2*a+1) (by omega)
  have hn := mt (h.uniq _ hi (2*a) (by omega) (2*a+1) (by omega)) (by omega)
  unfold lo LiftOdd.hi
  omega

lemma Order.free (h : Order n k pos) (hi : i<k) (hj : j ∈ pairs n) (hl : l ∈ pairs n)
    (hu : e ∈ segment pos i j) (hv : e ∈ segment pos i l) : j=l := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hl
  rw [mem_range] at ha hb
  rcases segment_iff.mp hu with rfl|rfl <;>
    rcases segment_iff.mp hv with he|he <;>
      have := h.uniq _ hi _ (by omega) _ (by omega) he <;> omega

def unusedPairs (n : ℕ) (pos : ℕ → ℕ → ℕ) (i : ℕ) (B₀ : Finset ℕ) :=
  (pairs n).filter fun j => Disjoint (segment pos i j) B₀

lemma Order.many (h : Order n k pos) (hk : i<k) (B₀ : Finset ℕ) :
    n/2 ≤ (unusedPairs n pos i B₀).card + B₀.card := by
  let H := fun j => Disjoint (segment pos i j) B₀
  let R := (pairs n).filter (fun j => ¬H j)
  have he (j) (hj : j ∈ R) : ∃ e, e ∈ segment pos i j ∧ e ∈ B₀ :=
    not_disjoint_iff.mp (mem_filter.mp hj).2
  choose! w hw hw' using he
  have hr : R.card ≤ B₀.card := by
    apply card_le_card_of_injOn w (fun _ hj => hw' _ hj)
    intro j hj l hl hh
    exact h.free hk (mem_filter.mp hj).1 (mem_filter.mp hl).1 (hw _ hj) (hh.symm ▸ hw _ hl)
  rw [← pairs_len n, ← card_filter_add_card_filter_not H]
  exact Nat.add_le_add_left hr _

lemma lo_mem : lo pos i j ∈ segment pos i j := mem_insert_self _ _
lemma hi_mem : hi pos i j ∈ segment pos i j := mem_insert_of_mem (mem_singleton_self _)

def fence (p : ℕ) (pos : ℕ → ℕ → ℕ) (i j : ℕ) : Finset ℕ :=
  if p=3 then insert (hi pos i j + 1) (insert (hi pos i j - 1) (segment pos i j))
  else segment pos i j

def tax (p : ℕ) := if p=3 then 4 else 2
def need (p : ℕ) := if p=3 then 4 else p-1

lemma fence_size (p : ℕ) (pos : ℕ → ℕ → ℕ) (i j : ℕ) : (fence p pos i j).card ≤ tax p := by
  have ht : (segment pos i j).card ≤ 2 := by
    refine (card_insert_le _ _).trans ?_
    rw [card_singleton]
  rw [fence,tax]
  split
  · exact (card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (Nat.add_le_add_right ht 1)) 1)
  exact ht

def reserved (p n i : ℕ) (pos : ℕ → ℕ → ℕ) (M : ℕ → Finset ℕ) :=
  Ico (n-p) (n-1) ∪ (Ico 1 i).biUnion fun a => (M a).biUnion fun j => fence p pos a j

lemma Reserve.block (h : Reserve p n i pos M) :
    (reserved p n i pos M).card ≤ (p-1) + (i-1) * ((p-1) * tax p) := by
  refine (card_union_le _ _).trans (add_le_add ?_ ?_)
  · rw [Nat.card_Ico];omega
  refine card_biUnion_le.trans ?_
  refine (sum_le_sum (g:=fun _ => (p-1)*tax p) ?_).trans ?_
  · intro a ha
    obtain ⟨hl,hu⟩ := mem_Ico.mp ha
    refine card_biUnion_le.trans ?_
    refine (sum_le_sum (fun j _ => fence_size p pos a j)).trans ?_
    rw [sum_const,h.size a hl hu,smul_eq_mul]
  rw [sum_const,Nat.card_Ico,smul_eq_mul]

set_option maxHeartbeats 1000000 in
lemma Order.pick (h : Order n k pos) (hk : i<k) (hsub : B₀ ⊆ pairs n)
    (hcard : need p ≤ B₀.card) : ∃ C₀ ⊆ B₀, C₀.card=p-1 ∧
      ∀ j ∈ C₀, ∀ l ∈ C₀, p=3 → hi pos i j + 1 ≠ hi pos i l := by
  by_cases hp : p=3
  · subst p
    change 4 ≤ B₀.card at hcard
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < B₀.card by omega)
    let H := hi pos i j
    let D := ({H-1,H,H+1} : Finset ℕ)
    have hd : D.card ≤ 3 := by
      refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      refine (card_insert_le _ _).trans ?_
      rw [card_singleton]
    have hi' : Set.InjOn (hi pos i) ↑B₀ := fun a ha b hb he =>
      h.free hk (hsub ha) (hsub hb) hi_mem (he.symm ▸ hi_mem)
    obtain ⟨x,hx,hx'⟩ := exists_mem_notMem_of_card_lt_card
      (show D.card < (B₀.image (hi pos i)).card by rw [card_image_of_injOn hi'];omega)
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hx
    simp only [D,H,mem_insert,mem_singleton,not_or] at hx'
    refine ⟨{j,l},insert_subset hj (singleton_subset_iff.mpr hl),
      card_pair (show j ≠ l by rintro rfl;omega),?_⟩
    intro a ha b hb _
    simp only [mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> omega
  rw [need,ite_eq_right hp] at hcard
  obtain ⟨S,hs,he⟩ := exists_subset_card_eq hcard
  exact ⟨S,hs,he,fun _ _ _ _ he => (hp he).elim⟩

lemma cross_clear (ha : Mark i M a₁ l)
    (hj : j ∈ unusedPairs n pos i (reserved p n i pos M)) :
    lo pos i j ≠ lo pos a₁ l ∧ hi pos i j ≠ hi pos a₁ l ∧
    hi pos i j ≠ lo pos a₁ l ∧ hi pos a₁ l ≠ lo pos i j ∧
    (p=3 → hi pos i j + 1 ≠ hi pos a₁ l ∧ hi pos a₁ l + 1 ≠ hi pos i j) := by
  have he (e) (he : e ∈ segment pos i j) : e ∉ fence p pos a₁ l := fun hm =>
    disjoint_left.mp (mem_filter.mp hj).2 he (mem_union_right _ (mem_biUnion.mpr
      ⟨a₁,mem_Ico.mpr ⟨ha.1,ha.2.1⟩,mem_biUnion.mpr ⟨l,ha.2.2,hm⟩⟩))
  have hu := he _ lo_mem
  have hv := he _ hi_mem
  by_cases hp : p=3 <;> simp [fence,hp,segment] at hu hv <;> omega

set_option maxHeartbeats 1000000 in
lemma Reserve.extend (h : Reserve p n i pos M) (ha : Order n k pos)
    (hk : i<k) (ho : n % 2=1)
    (hn : (p-1) + (i-1)*((p-1)*tax p) + need p ≤ n/2) :
    ∃ N, Reserve p n (i+1) pos N := by
  let U := unusedPairs n pos i (reserved p n i pos M)
  have hu : need p ≤ U.card := by
    have := ha.many hk (reserved p n i pos M)
    have := h.block
    unfold U;omega
  have ps : U ⊆ pairs n := filter_subset _ _
  obtain ⟨S,hs,hh,hg⟩ := ha.pick hk ps hu
  have de (a b) (hd : Mark (i+1) (update M i S) a b) :
      Mark i M a b ∨ a=i ∧ b ∈ S := by
    obtain ⟨h₁,h₂,h₃⟩ := hd
    by_cases ht : a=i
    · subst a; exact .inr ⟨rfl, by rwa [update_self] at h₃⟩
    rw [update_of_ne ht] at h₃
    exact .inl ⟨h₁,by omega,h₃⟩
  refine ⟨update M i S,?_,?_,?_⟩
  · intro a ha' hi'
    by_cases ht : a=i
    · rw [ht,update_self,hh]
    rw [update_of_ne ht,h.size _ ha' (by omega)]
  · intro a b hd
    rcases de _ _ hd with ht|⟨rfl,hb⟩
    · exact h.span _ _ ht
    obtain ⟨hl,hr,hd'⟩ := ha.pair hk ho (ps (hs hb))
    have hg' := disjoint_left.mp (mem_filter.mp (hs hb)).2 hi_mem
    exact ⟨hl,hr,by by_contra! hn';exact hg' (mem_union_left _ (mem_Ico.mpr ⟨by omega,hd'⟩))⟩
  intro a b hab c d hcd
  rcases de _ _ hab with hm|⟨rfl,hb⟩ <;> rcases de _ _ hcd with hw|⟨rfl,hd⟩
  · exact h.apart _ _ hm _ _ hw
  · obtain ⟨h₁,h₂,_,h₄,h₅⟩ := cross_clear hm (hs hd)
    exact ⟨fun he => (h₁ he.symm).elim,fun he => (h₂ he.symm).elim,h₄,fun he => (h₅ he).2⟩
  · obtain ⟨h₁,h₂,h₃,_,h₅⟩ := cross_clear hw (hs hb)
    exact ⟨fun he => (h₁ he).elim,fun he => (h₂ he).elim,h₃,fun he => (h₅ he).1⟩
  have hf {e : ℕ} := ha.free (e:=e) hk (ps (hs hb)) (ps (hs hd))
  refine ⟨fun he => ⟨rfl,hf lo_mem (he.symm ▸ lo_mem)⟩,
    fun he => ⟨rfl,hf hi_mem (he.symm ▸ hi_mem)⟩,?_,hg b hb d hd⟩
  intro he
  obtain rfl := hf hi_mem (he.symm ▸ lo_mem)
  exact (ha.pair hk ho (ps (hs hb))).2.1.ne' he

def Room (p n k : ℕ) := (p-1) + (k-2)*((p-1)*tax p) + need p ≤ n/2

lemma Order.reserve (h : Order n k pos) (ho : n % 2=1) (hr : Room p n k) :
    ∃ M, Reserve p n k pos M := by
  suffices ∀ i ≤ k, ∃ M, Reserve p n i pos M from this _ le_rfl
  intro i hi'
  induction i with
  | zero =>
    exact ⟨fun _ => ∅,fun _ _ h => (Nat.not_lt_zero _ h).elim,
      fun _ _ h => (Nat.not_lt_zero _ h.2.1).elim,fun _ _ h => (Nat.not_lt_zero _ h.2.1).elim⟩
  | succ i ih =>
    obtain ⟨M,hm⟩ := ih (by omega)
    exact hm.extend h hi' ho (le_trans
      (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _
        (show i-1 ≤ k-2 by omega)) _) _) hr)

lemma room_up (hp : 2≤p) (hr : 2≤r) (h : Room p (p^r) (r+1)) :
    Room p (p^(r+1)) (r+1+1) := by
  unfold Room at h ⊢
  rw [show r+1+1-2 = (r+1-2)+1 by omega,add_mul,one_mul,pow_succ]
  have := Nat.mul_le_mul_right (p^r) hp
  have := Nat.mul_le_mul_left (p^r) hp
  have ht := Nat.mul_le_mul_right ((p-1)*tax p) (show 1 ≤ r+1-2 by omega)
  rw [one_mul] at ht
  omega

set_option maxHeartbeats 1000000 in
lemma roomy (hp : 2<p) (ho : p % 2=1) (hr : 2≤r) (h₃ : p=3 → 4≤r) (h₅ : p=5 → 3≤r) :
    Room p (p^r) (r+1) := by
  have up (l) (hl : 2≤l) (hle : l ≤ r) (h : Room p (p^l) (l+1)) :
      Room p (p^r) (r+1) := by
    clear hr h₃ h₅
    induction r, hle using Nat.le_induction with
    | base => exact h
    | succ a ha ih => exact room_up hp.le (by omega) ih
  by_cases h : p=3
  · subst p
    apply up 4 (by decide) (h₃ rfl)
    norm_num [Room,tax,need]
  by_cases h' : p=5
  · subst p
    apply up 3 (by decide) (h₅ rfl)
    norm_num [Room,tax,need]
  apply up 2 (by decide) hr
  have hp' : 7≤p := by omega
  have ht : 8*(p-1) ≤ p^2 := by
    have := Nat.sub_add_cancel (show 1 ≤ p by omega)
    nlinarith
  simp only [Room,tax,need,ite_eq_right h]
  omega

end
end LiftOdd

namespace LiftOdd
noncomputable section
open Finset Function CaySq
open scoped Classical
variable {p n m i j k l r : ℕ} [Fact p.Prime]
variable {z a b c s t u v : ZMod p}
variable {pos : ℕ → ℕ → ℕ} {M : ℕ → Finset ℕ} {twist : ℕ → ZMod p}
variable {a₁ b₁ d e : ℕ}
variable {T : Table k pos M twist} {w : ℕ → ℕ → ZMod p}
variable {Y : Type} [AddCommGroup Y] [Fintype Y] {q : ℕ → ℕ → Y}
variable {G₀ : SimpleGraph Y} {φ : Y → Y → ZMod p}
open SimpleGraph
variable [DecidableEq Y] {c₀ : G₀.Walk 0 0} {x₀ y₀ : Y}

/- Put zero last and repeat the first entry at the far end. -/
def roll (n : ℕ) (c : G₀.Walk 0 0) (j : ℕ) :=
  if j=n then c.getVert 1 else c.getVert (j+1)

lemma roll_last (h : c₀.length=n) (hn : 0<n) : roll n c₀ (n-1) = 0 := by
  rw [roll,ite_eq_right (by omega),show n-1+1=c₀.length by omega,Walk.getVert_length]

lemma roll_full (h : c₀.IsHamiltonianCycle) (hl : c₀.length=n) (x : Y) :
    ∃ j < n, roll n c₀ j=x := by
  have := h.isCycle.three_le_length
  obtain ⟨j,hj,hj'⟩ := Walk.mem_support_iff_exists_getVert.mp (h.mem_support x)
  by_cases he : j=0
  · rw [he,Walk.getVert_zero] at hj
    exact ⟨n-1,by omega,(roll_last hl (by omega)).trans hj⟩
  exact ⟨j-1,by omega,by rw [roll,ite_eq_right (by omega),Nat.sub_add_cancel (by omega),hj]⟩

lemma roll_unique (h : c₀.IsHamiltonianCycle) (hl : c₀.length=n)
    (hj : j<n) (hl' : l<n) (he : roll n c₀ j=roll n c₀ l) : j=l := by
  rw [roll,roll,ite_eq_right hj.ne,ite_eq_right hl'.ne] at he
  exact Nat.succ.inj (h.isCycle.getVert_injOn (show 1 ≤ j+1 ∧ j+1 ≤ c₀.length by omega)
    (show 1 ≤ l+1 ∧ l+1 ≤ c₀.length by omega) he)

lemma roll_hit (hl : c₀.length=n) (he : s(x₀,y₀) ∈ c₀.edges) :
    ∃ j < n, (roll n c₀ j=x₀ ∧ roll n c₀ (j+1)=y₀) ∨
      (roll n c₀ j=y₀ ∧ roll n c₀ (j+1)=x₀) := by
  obtain ⟨j,hj,hh⟩ := c₀.mk_mem_edges_iff_exists.mp he
  by_cases ht : j=0
  · rw [ht,Walk.getVert_zero] at hh
    refine ⟨n-1,by omega,?_⟩
    rw [roll_last hl (by omega),Nat.sub_add_cancel (by omega),roll,ite_eq_left rfl]
    exact Sym2.eq_iff.mp hh
  refine ⟨j-1,by omega,?_⟩
  rw [Nat.sub_add_cancel (by omega),roll,ite_eq_right (by omega),roll,
    ite_eq_right (by omega),Nat.sub_add_cancel (by omega)]
  exact Sym2.eq_iff.mp hh

set_option maxHeartbeats 1000000 in
lemma enumerate_cycles (h : Tours G₀ k) (hn : Fintype.card Y = n) :
    ∃ q, Lists G₀ n k q ∧ ∀ i < k, q i (n-1)=0 := by
  obtain ⟨u,c,hc,_,he⟩ := h
  let D (i : Fin k) := (c i).rotate 0 ((hc i).mem_support _)
  have hd (i : Fin k) : (D i).IsHamiltonianCycle := (hc i).rotate _
  have hl (i : Fin k) : (D i).length=n := (hd i).length_eq.trans hn
  have hm : 0<n := hn ▸ Fintype.card_pos
  let q := fun i => if hi : i<k then roll n (D ⟨i,hi⟩) else (0 : ℕ → Y)
  have ht (i) (hi : i<k) : q i = roll n (D ⟨i,hi⟩) := dite_eq_left hi
  refine ⟨q,⟨?_,?_,?_,?_⟩,?_⟩
  · intro i hi x
    rw [ht i hi]
    exact roll_full (hd _) (hl _) x
  · intro i hi j hj l hl'
    rw [ht i hi]
    exact roll_unique (hd _) (hl _) hj hl'
  · intro i hi
    simp [ht i hi,roll,hm.ne]
  · intro x y hx
    obtain ⟨i,hi⟩ := he _ (G₀.mem_edgeSet.mpr hx)
    refine ⟨i.val,i.isLt,?_⟩
    rw [ht _ i.isLt]
    exact roll_hit (hl i) (((c i).rotate_edges 0 ((hc i).mem_support _)).perm.mem_iff.mpr hi)
  intro i hi
  rw [ht i hi]
  exact roll_last (hl _) hm

def Ready (G₀ : SimpleGraph Y) (p n k : ℕ) := ∃ q pos M,
  Lists G₀ n k q ∧ Reserve p n k pos M ∧ ∀ i < k, ∀ j < n, q 0 (pos i j) = q i j

lemma prepare (h : Tours G₀ k) (hn : Fintype.card Y = n) (hk : 0<k)
    (ho : n % 2=1) (hr : Room p n k) : Ready G₀ p n k := by
  obtain ⟨q,hq,hl⟩ := enumerate_cycles h hn
  choose w hw hw' using hq.all 0 hk
  let pos := fun i j => w (q i j)
  have he (i j) : q 0 (pos i j)=q i j := hw' _
  have ha : Order n k pos := by
    refine ⟨fun _ _ _ _ => hw _,?_,?_⟩
    · intro i hi j hj l hl' ht
      exact hq.inj _ hi _ hj _ hl' (by rw [← he i j,← he i l,ht])
    intro i hi
    exact hq.inj 0 hk _ (hw _) _ (by omega) (by rw [he,hl _ hi,hl _ hk])
  obtain ⟨M,hm⟩ := ha.reserve ho hr
  exact ⟨q,pos,M,hq,hm,fun i _ j _ => he i j⟩

theorem Ready.lift {G : SimpleGraph (Y × ZMod p)}
    (h : Ready G₀ p n k) (hp : 2<p) (ho : p % 2=1) (hn : p ≤ n) (hk : 0<k)
    (he : Extension G₀ G φ) (hr : ∀ x, row (adjNet G) x = 2*((k:ℤ)+1)) :
    Packed (adjNet G) := by
  obtain ⟨q,pos,M,hq,hm,ht⟩ := h
  rw [hq.total hk he hr]
  exact hq.pack hm ht hp ho hn hk φ

end
end LiftOdd

namespace LiftOdd
noncomputable section
open Finset Function CaySq
open scoped Classical
variable {p n m i j k l r : ℕ} [Fact p.Prime]
variable {z a b c s t u v : ZMod p}
variable {pos : ℕ → ℕ → ℕ} {M : ℕ → Finset ℕ} {twist : ℕ → ZMod p}
variable {a₁ b₁ d e : ℕ}
variable {T : Table k pos M twist} {w : ℕ → ℕ → ZMod p}
variable {Y : Type} [AddCommGroup Y] [Fintype Y] {q : ℕ → ℕ → Y}
variable {G₀ : SimpleGraph Y} {φ : Y → Y → ZMod p}
variable {A ι : Type} [AddCommGroup A] [Fintype A] {P : ℕ → ZMod p → A}
variable {x y : A} {f g : Net A}

def necklace (n : ℕ) (q : ℕ → Y) := ∑ j ∈ Finset.range n, edge (q j) (q (j+1))

lemma good_necklace (n : ℕ) (q : ℕ → Y) : Good (necklace n q) :=
  good_sum fun _ _ => good_edge _ _

set_option maxHeartbeats 1000000 in
lemma Lists.round (h : Lists G₀ n k q) (hk : i<k) : Round (necklace n (q i)) := by
  have hg := good_necklace n (q i)
  refine ⟨hg.nn,hg.sym,?_,?_⟩
  · intro x
    have hx : ∑ j ∈ Finset.range n, bit (x=q i j) = 1 := by
      obtain ⟨j,hj,rfl⟩ := h.all i hk x
      rw [sum_eq_single_of_mem j (mem_range.mpr hj),bit_yes rfl]
      intro l hl hn
      exact bit_no fun he => hn (h.inj i hk _ hj _ (mem_range.mp hl) he).symm
    have he := Finset.sum_range_succ' (fun j => bit (x=q i j)) n
    rw [sum_range_succ,h.wrap i hk,hx] at he
    rw [necklace,row_sum]
    simp only [row_edge,sum_add_distrib,hx]
    omega
  intro F hf x y
  have hh (j) (hj : j<n) : F (q i j) = F (q i 0) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have ht := edge_still (part_still (fun _ _ => good_edge _ _) hf j (mem_range.mpr (by omega)))
      exact ht.symm.trans (ih (by omega))
  obtain ⟨j,hj,rfl⟩ := h.all i hk x
  obtain ⟨l,hl,rfl⟩ := h.all i hk y
  exact (hh j hj).trans (hh l hl).symm

set_option maxHeartbeats 1000000 in
lemma Lists.plain (h : Lists G₀ n k q) (hr : ∀ x, row (adjNet G₀) x = 2*(k:ℤ)) :
    Packed (adjNet G₀) := by
  let f := ∑ i ∈ Finset.range k, necklace n (q i)
  have ht : adjNet G₀ = f := by
    apply exact_cover _ (good_sum (fun _ _ => good_necklace _ _))
    · intro x
      rw [hr,row_sum,sum_congr rfl (g:=fun _ => (2:ℤ))
        (fun i hi => (h.round (mem_range.mp hi)).two x)]
      simp [mul_comm]
    intro x y hadj
    obtain ⟨i,hi,j,hj,he⟩ := h.cover x y hadj
    apply sum_hit (fun _ _ => good_necklace _ _) (mem_range.mpr hi)
    apply sum_hit (fun _ _ => good_edge _ _) (mem_range.mpr hj)
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact edge_hit _ _
    rw [edge_swap];exact edge_hit _ _
  rw [ht]
  exact pack_sum fun _ hi => (h.round (mem_range.mp hi)).pack

def pull (e : A ≃ Y) : Net Y →+ Net A where
  toFun f x y := f (e x) (e y)
  map_zero' := rfl
  map_add' _ _ := rfl

lemma pull_row (e : A ≃ Y) (f : Net Y) (x : A) : row (pull e f) x = row f (e x) :=
  e.sum_comp (f (e x))

lemma round_pull (e : A ≃ Y) {q : Net Y} (h : Round q) : Round (pull e q) := by
  refine ⟨fun _ _ => h.nn _ _,fun _ _ => h.sym _ _,fun _ => (pull_row _ _ _).trans (h.two _),?_⟩
  intro F hf x y
  have hs : Still q (F ∘ e.symm) := by
    intro u v hu
    apply hf
    change 0 < q (e (e.symm u)) (e (e.symm v))
    rwa [e.apply_symm_apply,e.apply_symm_apply]
  simpa using h.mono _ hs (e x) (e y)

lemma pack_pull (e : A ≃ Y) {q : Net Y} (h : Packed q) : Packed (pull e q) := by
  obtain ⟨L,hl,rfl⟩ := h
  refine ⟨L.map (pull e),?_,(map_list_sum (pull e) L).symm⟩
  intro f hf
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
  exact round_pull _ (hl _ hg)

lemma via_equiv (e : A ≃ Y) {G : SimpleGraph A} (ht : ∀ x y, G.Adj x y ↔ G₀.Adj (e x) (e y))
    (h : Packed (adjNet G₀)) : Packed (adjNet G) := by
  have he : adjNet G = pull e (adjNet G₀) := by
    funext x y
    exact congrArg bit (propext (ht x y))
  rw [he]
  exact pack_pull e h

end
end LiftOdd
