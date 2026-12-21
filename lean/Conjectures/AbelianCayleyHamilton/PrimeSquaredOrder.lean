import Mathlib

/- Hamilton decompositions on abelian groups of order p squared.

Inspired by B. Alspach, D. Bryant and D. L. Kreher, Vertex-Transitive
Graphs of Prime-Squared Order Are Hamilton-Decomposable,
doi:10.1002/jcd.21381. We use their orthogonal matchings and
reflected zigzag, with a direct connectivity argument in each case.

We represent the decomposition by nonnegative integral edge weights.
A function constant along the retained edges detects connectivity.
In the plane we follow the two reflected levels and bound their final
separation by a strict interval of length less than two periods.
A second horizontal direction gives a short direct construction for
the three-line case. In the cyclic group an induction on nested
intervals simultaneously constructs the matchings and checks the
connections along the seam. -/
namespace CaySq
noncomputable section
open Finset Function
open scoped Classical
variable {A ι : Type} {p k m n i j : ℕ} {J B : Finset ℕ}
variable [AddCommGroup A] [Fintype A] {x y a b h d v : A} {S T D : Finset A}
open SimpleGraph

section


abbrev Net (A : Type) := A → A → ℤ

def row (g : Net A) (x : A) := ∑ y, g x y

def Still (g : Net A) (F : A → ℤ) := ∀ ⦃x y⦄, 0 < g x y → F x = F y

structure Round (g : Net A) : Prop where
  nn : ∀ x y, 0 ≤ g x y
  sym : ∀ x y, g x y = g y x
  two : ∀ x, row g x = 2
  mono : ∀ F : A → ℤ, Still g F → ∀ x y, F x = F y

def Packed (g : Net A) : Prop :=
  ∃ L : List (Net A), (∀ f ∈ L, Round f) ∧ L.sum = g

variable {f g : Net A}

lemma Round.pack (h : Round f) : Packed f := ⟨[f],by simpa,by simp⟩
lemma pack_zero : Packed (0 : Net A) := ⟨[],by simp,rfl⟩
lemma Packed.add (hf : Packed f) (hg : Packed g) : Packed (f+g) := by
  obtain ⟨L,hl,rfl⟩ := hf
  obtain ⟨K,hk,rfl⟩ := hg
  exact ⟨L++K,fun a ha => (List.mem_append.mp ha).elim (hl a) (hk a),List.sum_append⟩

lemma pack_sum {s : Finset ι} {q : ι → Net A} (hq : ∀ i ∈ s, Packed (q i)) :
    Packed (∑ i ∈ s, q i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (pack_zero (A:=A))
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (hq i (mem_insert_self _ _)).add (ih fun a ha => hq a (mem_insert_of_mem ha))

set_option maxHeartbeats 960000 in
lemma packed_fin (h : Packed g) (hr : ∀ x, row g x = 2*(k:ℤ)) :
    ∃ q : Fin k → Net A, (∀ i, Round (q i)) ∧ ∀ x y, ∑ i, q i x y = g x y := by
  obtain ⟨L,hl,rfl⟩ := h
  have hs (x y : A) : ∑ i, L.get i x y = L.sum x y := by
    have he : ∑ i, L.get i = L.sum := by rw [← List.sum_ofFn,List.ofFn_get]
    rw [← he]
    change _ = (∑ i, (L.get i : A → A → ℤ)) x y
    simp only [Finset.sum_apply]
  have hk : k = L.length := by
    have he := hr 0
    have ht : row L.sum 0 = ∑ i, row (L.get i) 0 := by
      simp only [row,← hs]
      rw [sum_comm]
    rw [ht] at he
    simp only [fun i => (hl _ (L.get_mem i)).two 0,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul] at he
    omega
  subst k
  exact ⟨_,fun i => hl _ (L.get_mem i),hs⟩

end

section


def bit (P : Prop) : ℤ := if P then 1 else 0
lemma bit_yes {P : Prop} (h : P) : bit P = 1 := if_pos h
lemma bit_no {P : Prop} (h : ¬P) : bit P = 0 := ite_eq_right h
lemma bit_pos {P : Prop} : 0 < bit P ↔ P := by by_cases h : P <;> simp [bit,h]
lemma bit_nn (P : Prop) : 0 ≤ bit P := by unfold bit;split <;> decide
lemma bit_le (P : Prop) : bit P ≤ 1 := by unfold bit;split <;> decide

def adjNet (G : SimpleGraph A) : Net A := fun x y => bit (G.Adj x y)

lemma row_card (G : SimpleGraph A) (x : A) :
    row (adjNet G) x = ((G.neighborSet x).ncard : ℤ) := by
  have he : (univ.filter (fun y => G.Adj x y) : Finset A).card = (G.neighborSet x).ncard := by
    rw [Set.ncard_eq_toFinset_card]
    congr 1
    ext y
    simp
  rw [← he]
  simp only [row,adjNet,bit,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

set_option maxHeartbeats 960000 in
lemma Round.walk [DecidableEq A] {g : Net A} (hg : Round g) (G : SimpleGraph A)
    (hle : ∀ x y, g x y ≤ adjNet G x y) :
    ∃ q : G.Walk 0 0, q.IsHamiltonianCycle ∧ ∀ x y, s(x,y) ∈ q.edges ↔ 0 < g x y := by
  let H : SimpleGraph A :=
    { Adj := fun x y => 0 < g x y
      symm := ⟨fun x y h => by rw [hg.sym]; exact h⟩
      loopless := ⟨fun x h => G.loopless.irrefl x (bit_pos.mp (h.trans_le (hle x x)))⟩ }
  have heq : adjNet H = g := by
    funext x y
    have := (hle x y).trans (bit_le _)
    have := hg.nn x y
    change bit (0 < g x y) = g x y
    unfold bit
    split <;> omega
  have hd (x : A) : (H.neighborSet x).ncard = 2 := by
    have := row_card H x
    rw [heq,hg.two] at this
    omega
  have hc : H.IsCycles := fun x _ => hd x
  let C := H.connectedComponentMk 0
  have hall (x : A) : x ∈ C.supp := by
    have hi : Still g (fun y => bit (y ∈ C.supp)) := by
      intro u v h
      dsimp only
      rw [C.mem_supp_iff,C.mem_supp_iff,ConnectedComponent.sound (show H.Adj u v from h).reachable]
    have hz : (0:A) ∈ C.supp := (C.mem_supp_iff 0).mpr rfl
    have hh := hg.mono _ hi x 0
    exact bit_pos.mp (show 0 < bit (x ∈ C.supp) by rw [hh,bit_yes hz]; decide)
  obtain ⟨p,hp,hv⟩ := hc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp (hall 0)
    (Set.nonempty_of_ncard_ne_zero (by rw [hd];decide))
  have hm (x : A) : x ∈ p.toSubgraph.verts := by rw [hv];exact hall x
  have he (x y : A) : s(x,y) ∈ p.edges ↔ 0 < g x y := by
    rw [← Walk.mem_edgeSet,← Walk.edgeSet_toSubgraph,Subgraph.mem_edgeSet]
    exact hp.adj_toSubgraph_iff_of_isCycles hc (hm x) y
  have hsub : ∀ e ∈ p.edges, e ∈ G.edgeSet := by
    intro e hf
    induction e with
    | _ x y => exact G.mem_edgeSet.mpr (bit_pos.mp (((he x y).mp hf).trans_le (hle x y)))
  refine ⟨p.transfer G hsub,?_,?_⟩
  · rw [Walk.isHamiltonianCycle_transfer,Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support]
    exact ⟨hp,fun v => p.mem_verts_toSubgraph.mp (hm v)⟩
  rw [Walk.edges_transfer]
  exact he

end

section


def Tours [DecidableEq A] (G : SimpleGraph A) (k : ℕ) : Prop :=
  ∃ (u : Fin k → A) (c : ∀ i, G.Walk (u i) (u i)),
    (∀ i, (c i).IsHamiltonianCycle) ∧
    (∀ i j, (i ≠ j → ∀ e ∈ (c i).edges, e ∉ (c j).edges)) ∧
    (∀ e ∈ G.edgeSet, ∃ i, e ∈ (c i).edges)

set_option maxHeartbeats 960000 in
lemma tours [DecidableEq A] (G : SimpleGraph A) (hg : Packed (adjNet G))
    (hr : ∀ x, row (adjNet G) x = 2*(k:ℤ)) : Tours G k := by
  obtain ⟨q,hq,he⟩ := packed_fin hg hr
  have hl (i : Fin k) (x y : A) : q i x y ≤ adjNet G x y :=
    (single_le_sum (f:=fun i => q i x y) (fun j _ => (hq j).nn x y) (mem_univ i)).trans_eq (he x y)
  choose p hp hp' using fun i => (hq i).walk G (hl i)
  refine ⟨fun _ => 0,p,hp,?_,?_⟩
  · intro i j hij e hi hj
    induction e with
    | _ x y =>
      have ht : ∑ l ∈ ({i,j} : Finset (Fin k)), q l x y ≤ ∑ l, q l x y :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun l _ _ => (hq l).nn x y)
      rw [sum_pair hij,he] at ht
      have := (hp' _ _ _).mp hi
      have := (hp' _ _ _).mp hj
      have := ht.trans (bit_le _)
      omega
  intro e hx
  induction e with
  | _ x y =>
    by_contra! hn
    have h₁ := sum_nonpos (s:=univ) (f:=fun i => q i x y)
      (fun i _ => not_lt.mp (mt (hp' _ _ _).mpr (hn i)))
    exact not_lt.mpr h₁ ((he x y).symm ▸ (show 0 < adjNet G x y from bit_pos.mpr (G.mem_edgeSet.mp hx)))

end

section

variable {u t w F : A → ℤ} {f g : Net A}
variable {c : ℕ → A} {P : ℕ → A → Prop}

/- A translate of weight w counts the undirected edge x to x+d
   exactly once in each direction, with weight w x. -/
def step (d : A) (w : A → ℤ) : Net A :=
  fun x y => (if x+d=y then w x else 0) + if y+d=x then w y else 0
def strand (d : A) := step d 1
def bump (d : A) (w : A → ℤ) : A → ℤ := fun x => w x + w (x-d)

lemma row_add (f g : Net A) (x : A) : row (f+g) x = row f x + row g x := by
  simp [row,sum_add_distrib]

lemma net_apply {s : Finset ι} (q : ι → Net A) (x y : A) :
    (∑ i ∈ s, q i) x y = ∑ i ∈ s, q i x y := by
  change (∑ i ∈ s, (q i : A → A → ℤ)) x y = _
  simp only [Finset.sum_apply]

lemma row_sum {s : Finset ι} (q : ι → Net A) (x : A) :
    row (∑ i ∈ s, q i) x = ∑ i ∈ s, row (q i) x := by
  simp only [row,net_apply]; rw [sum_comm]

lemma row_step (d : A) (w : A → ℤ) (x : A) : row (step d w) x = bump d w x := by
  rw [row,bump]
  simp only [step,sum_add_distrib]
  congr 1
  · simp
  simp [← eq_sub_iff_add_eq]

lemma step_sym (d : A) (w : A → ℤ) (x y : A) : step d w x y = step d w y x :=
  by rw [step,step,add_comm]

lemma step_nn (d : A) (hw : ∀ x, 0 ≤ w x) (x y : A) : 0 ≤ step d w x y := by
  unfold step
  split_ifs <;> exact add_nonneg (by first | exact hw _ | exact le_rfl) (by first | exact hw _ | exact le_rfl)

lemma step_pos (d : A) (hw : ∀ x, 0 ≤ w x) (hx : 0 < w x) : 0 < step d w x (x+d) := by
  rw [step,if_pos rfl]
  exact add_pos_of_pos_of_nonneg hx (by split;exact hw _;exact le_rfl)

lemma step_add (d : A) (u w : A → ℤ) : step d u + step d w = step d (u+w) := by
  funext x y
  simp only [Pi.add_apply,step]
  split_ifs <;> abel

lemma step_sum {s : Finset ι} (d : A) (q : ι → A → ℤ) :
    ∑ i ∈ s, step d (q i) = step d (∑ i ∈ s, q i) := by
  induction s using Finset.induction_on with
  | empty => ext;simp [step]
  | @insert i s hi ih => rw [sum_insert hi,sum_insert hi,ih,step_add]

lemma strand_neg (a : A) : strand (-a) = strand a := by
  funext x y
  simp only [strand,step,Pi.one_apply,← sub_eq_add_neg,sub_eq_iff_eq_add]
  rw [add_comm]
  simp only [eq_comm]

end

section

variable {u t w F : A → ℤ} {f g : Net A}
variable {c : ℕ → A} {P : ℕ → A → Prop}

/- For every chosen square, interchange the two opposite vertical
   edges with the two opposite horizontal edges. -/
def mark (P : ℕ → A → Prop) (j : ℕ) (x : A) := bit (P j x)
def taken (J : Finset ℕ) (c : ℕ → A) (P : ℕ → A → Prop) :=
  ∑ j ∈ J, bump (c j) (mark P j)

def upright (h d : A) (t : A → ℤ) : Net A :=
  step d (1 - bump h t) + step h (bump d t)
def across (J : Finset ℕ) (c : ℕ → A) (h : A) (P : ℕ → A → Prop) : Net A :=
  step h (1 - taken J c P) + ∑ j ∈ J, step (c j) (bump h (mark P j))

structure Switch (J : Finset ℕ) (c : ℕ → A) (h : A) (P : ℕ → A → Prop) : Prop where
  successive : ∀ j ∈ J, ∀ x, P j x → ¬ P j (x-h)
  matching : ∀ x, taken J c P x ≤ 1

def UpLaw (h d : A) (U : A → Prop) (F : A → ℤ) : Prop :=
  (∀ x, ¬U x → ¬U (x-h) → F x = F (x+d)) ∧
  (∀ x, U x → F x = F (x+h) ∧ F (x+d) = F (x+d+h))

def SideLaw (J : Finset ℕ) (c : ℕ → A) (h : A) (P : ℕ → A → Prop) (F : A → ℤ) : Prop :=
  (∀ x, taken J c P x = 0 → F x = F (x+h)) ∧
  (∀ j ∈ J, ∀ x, P j x → F x = F (x+c j) ∧ F (x+h) = F (x+h+c j))

lemma bump_nn (d : A) (P : ℕ → A → Prop) (j : ℕ) (x : A) :
    0 ≤ bump d (mark P j) x := add_nonneg (bit_nn _) (bit_nn _)

lemma bump_hit (d : A) (hx : P j x) :
    0 < bump d (mark P j) x ∧ 0 < bump d (mark P j) (x+d) := by
  simp only [bump,add_sub_cancel_right,mark,bit_yes hx]
  exact ⟨add_pos_of_pos_of_nonneg zero_lt_one (bit_nn _),
    by exact add_pos_of_nonneg_of_pos (bit_nn _) zero_lt_one⟩

lemma free (hs : Switch J c h P) (hj : j ∈ J) (x : A) :
    0 ≤ (1 - bump h (mark P j)) x := by
  simp only [Pi.sub_apply,Pi.one_apply,bump,mark]
  by_cases ha : P j x
  · rw [bit_yes ha,bit_no (hs.successive _ hj _ ha)]
    decide
  rw [bit_no ha,zero_add]
  exact sub_nonneg.mpr (bit_le _)

lemma upright_two (h d : A) (t : A → ℤ) (x : A) : row (upright h d t) x = 2 := by
  rw [upright,row_add,row_step,row_step]
  simp only [bump,Pi.sub_apply,Pi.one_apply,sub_right_comm x d h]
  ring

set_option maxHeartbeats 960000 in
lemma Switch.up (hs : Switch J c h P) (hj : j ∈ J)
    (hm : ∀ F, UpLaw h (c j) (P j) F → ∀ x y, F x = F y) :
    Round (upright h (c j) (mark P j)) := by
  have ha := free hs hj
  have hb := bump_nn (c j) P j
  refine ⟨fun x y => add_nonneg (step_nn _ ha x y) (step_nn _ hb x y),?_,upright_two _ _ _,?_⟩
  · intro x y
    exact congrArg₂ (· + ·) (step_sym _ _ x y) (step_sym _ _ x y)
  intro F hf
  apply hm
  constructor
  · intro x hx hx'
    apply hf
    refine add_pos_of_pos_of_nonneg (step_pos _ ha ?_) (step_nn _ hb x _)
    simp [bump,mark,bit_no hx,bit_no hx']
  intro x hx
  obtain ⟨hl,hr⟩ := bump_hit (c j) hx
  exact ⟨hf (add_pos_of_nonneg_of_pos (step_nn _ ha _ _) (step_pos _ hb hl)),
    hf (add_pos_of_nonneg_of_pos (step_nn _ ha _ _) (step_pos _ hb hr))⟩

end

section

variable {u t w F : A → ℤ} {f g : Net A}
variable {c : ℕ → A} {P : ℕ → A → Prop}

lemma taken_nn (J : Finset ℕ) (c : ℕ → A) (P : ℕ → A → Prop) (x : A) :
    0 ≤ taken J c P x := by
  rw [taken,Finset.sum_apply]
  exact sum_nonneg fun _ _ => bump_nn _ _ _ _

lemma side_two (J : Finset ℕ) (c : ℕ → A) (h : A) (P : ℕ → A → Prop) (x : A) :
    row (across J c h P) x = 2 := by
  have he (d : A) (t : A → ℤ) : bump d (bump h t) x = bump d t x + bump d t (x-h) := by
    simp only [bump,sub_right_comm x d h]
    abel
  rw [across,row_add,row_sum,row_step]
  simp only [row_step,he,sum_add_distrib]
  rw [bump,Pi.sub_apply,Pi.sub_apply,Pi.one_apply,Pi.one_apply,taken,
    Finset.sum_apply,Finset.sum_apply]
  ring

set_option maxHeartbeats 960000 in
lemma Switch.side (hs : Switch J c h P) (hm : ∀ F, SideLaw J c h P F → ∀ x y, F x = F y) :
    Round (across J c h P) := by
  have ha (x : A) : 0 ≤ (1 - taken J c P) x := sub_nonneg.mpr (hs.matching x)
  let q := fun j => step (c j) (bump h (mark P j))
  have hb (j : ℕ) := step_nn (c j) (bump_nn h P j)
  have hc (x y : A) : 0 ≤ (∑ j ∈ J, q j) x y := by
    rw [net_apply];exact sum_nonneg fun _ _ => hb _ x y
  have hd (j : ℕ) (hj : j ∈ J) (x y : A) : q j x y ≤ (∑ i ∈ J, q i) x y := by
    rw [net_apply];exact single_le_sum (f:=fun i => q i x y) (fun _ _ => hb _ x y) hj
  refine ⟨fun x y => add_nonneg (step_nn _ ha x y) (hc x y),?_,side_two _ _ _ _,?_⟩
  · intro x y
    simp only [across,Pi.add_apply,net_apply]
    exact congrArg₂ (· + ·) (step_sym _ _ x y) (sum_congr rfl fun _ _ => step_sym _ _ x y)
  intro F hf
  have he (j : ℕ) (hj : j ∈ J) (x : A) (hx : 0 < bump h (mark P j) x) : F x = F (x+c j) :=
    hf (add_pos_of_nonneg_of_pos (step_nn _ ha x _) ((step_pos _ (bump_nn h P j) hx).trans_le (hd _ hj _ _)))
  apply hm
  constructor
  · intro x hx
    exact hf (add_pos_of_pos_of_nonneg (step_pos _ ha (by simp [hx])) (hc x _))
  intro j hj x hx
  exact ⟨he j hj x (bump_hit h hx).1,he j hj _ (bump_hit h hx).2⟩

lemma switch_sum (J : Finset ℕ) (c : ℕ → A) (h : A) (P : ℕ → A → Prop) :
    across J c h P + ∑ j ∈ J, upright h (c j) (mark P j) =
      strand h + ∑ j ∈ J, strand (c j) := by
  have he : step h (1-taken J c P) + step h (taken J c P) = strand h := by
    rw [step_add,sub_add_cancel,strand]
  have hj j : step (c j) (bump h (mark P j)) + step (c j) (1-bump h (mark P j)) =
      strand (c j) := by rw [step_add,add_sub_cancel,strand]
  rw [across]
  simp only [upright,sum_add_distrib,step_sum]
  rw [← he,← sum_congr (s₁:=J) rfl (fun j _ => hj j),sum_add_distrib,taken]
  abel

end

section

variable {u t w F : A → ℤ} {f g : Net A}
variable {c : ℕ → A} {P : ℕ → A → Prop}
variable [Fact p.Prime] {s r z α β : ZMod p} {m₀ : ℕ}
variable {L : ZMod p → ℤ} {V W : ZMod p →+ A} {π : A →+ ZMod p}

/- Two deletions from a cycle on a prime field. We compare the
   boundary values of a function by telescoping, also after applying
   an indicator function. This does not require sorting the cycle. -/
lemma by_shift (hs : s ≠ 0) (hh : ∀ x, L x = L (x+s)) (a b : ZMod p) : L a = L b := by
  have hi (n : ℕ) : L a = L (a + (n : ZMod p)*s) := by
    induction n with
    | zero => simp
    | succ n ih => simpa [add_mul,add_assoc] using ih.trans (hh (a + (n:ZMod p)*s))
  have h := hi ((b-a)/s).val
  rwa [ZMod.natCast_zmod_val,div_mul_cancel₀ _ hs,add_sub_cancel] at h

lemma balance (h : ∀ z, z ≠ α → z ≠ β → L z = L (z+s)) (hn : α ≠ β) :
    L α + L β = L (α+s) + L (β+s) := by
  have he : ∑ z ∈ ({α,β} : Finset (ZMod p)), (L z - L (z+s)) =
      ∑ z, (L z - L (z+s)) := by
    apply sum_subset (subset_univ _)
    intro z _ hz
    simp only [mem_insert,mem_singleton,not_or] at hz
    exact sub_eq_zero.mpr (h z hz.1 hz.2)
  rw [sum_pair hn,sum_sub_distrib] at he
  have ht : ∑ z, L (z+s) = ∑ z, L z := Equiv.sum_comp (Equiv.addRight s) L
  rw [ht] at he
  omega

lemma one_gap (hs : s ≠ 0) (α : ZMod p) (h : ∀ z, z ≠ α → L z = L (z+s))
    (a b : ZMod p) : L a = L b := by
  apply by_shift hs _ a b
  intro z
  by_cases ha : z = α
  · subst z
    have hn : α ≠ α+s := by simpa [eq_comm] using hs
    have ht := balance (α:=α) (β:=α+s) (L:=L) (fun z hz _ => h z hz) hn
    have := h _ hn.symm
    omega
  exact h z ha

set_option maxHeartbeats 960000 in
lemma two_gaps (hs : s ≠ 0) (hn : α ≠ β) (h : ∀ z, z ≠ α → z ≠ β → L z = L (z+s)) :
    L α = L (β+s) ∧ L β = L (α+s) := by
  have he := balance h hn
  by_cases heq : L α = L (β+s)
  · exact ⟨heq,by omega⟩
  let Q := fun z => bit (L α = L z)
  have hq : ∀ z, z ≠ α → z ≠ β → Q z = Q (z+s) := by
    intro z hz hz'
    unfold Q
    rw [h z hz hz']
  have he' := balance hq hn
  have hh : L α = L (α+s) := by
    by_contra ht
    simp only [Q,bit_yes rfl,bit_no heq,bit_no ht] at he'
    have := bit_nn (L α = L β)
    omega
  exact (heq (one_gap hs β (fun z hz => by
    by_cases hu : z = α
    · exact hu.symm ▸ hh
    exact h z hu hz) α (β+s))).elim

end

section

variable {u t w F : A → ℤ} {f g : Net A}
variable {c : ℕ → A} {P : ℕ → A → Prop}
variable [Fact p.Prime] {s r z α β : ZMod p} {m₀ : ℕ}
variable {L : ZMod p → ℤ} {V W : ZMod p →+ A} {π : A →+ ZMod p}

def Short (p : ℕ) (J : Finset ℕ) : Prop := ∀ j ∈ J, 0 < j ∧ 2*j < p

lemma cast_ne (hi : 0 < i) (hp : i < p) : (i : ZMod p) ≠ 0 :=
  fun h => (Nat.not_le_of_gt hp) (Nat.le_of_dvd hi ((ZMod.natCast_eq_zero_iff _ _).mp h))

lemma two_ne (hp : 2 < p) : (2:ZMod p) ≠ 0 := by
  simpa using (cast_ne (i:=2) (by decide) hp)

lemma cast_eq (ha : i < p) (hb : j < p) (he : (i:ZMod p) = j) : i = j := by
  simpa only [ZMod.val_natCast_of_lt ha,ZMod.val_natCast_of_lt hb] using congrArg ZMod.val he

lemma cast_opp (ha : 0 < i+j) (hb : i+j < p) : (i:ZMod p) ≠ -(j : ZMod p) := by
  intro he
  exact cast_ne ha hb (by rw [Nat.cast_add,he,neg_add_cancel])

lemma Short.nz (h : Short p J) (hj : j ∈ J) : (j:ZMod p) ≠ 0 := by
  have := h j hj
  exact cast_ne this.1 (by omega)

lemma Short.different (h : Short p J) (hi : i ∈ J) (hj : j ∈ J) :
    (i:ZMod p) ≠ -(j:ZMod p) := by
  have := h i hi
  have := h j hj
  exact cast_opp (by omega) (by omega)

lemma Short.same (h : Short p J) (hi : i ∈ J) (hj : j ∈ J) (he : (i:ZMod p) = j) :
    i = j := by
  have := h i hi
  have := h j hj
  exact cast_eq (by omega) (by omega) he

lemma halves (hp : p % 2 = 1) (z : ZMod p) :
    z.val ≤ p/2 ∨ (-z).val ≤ p/2 := by
  by_cases hz : z = 0
  · subst z; simp
  letI : NeZero z := ⟨hz⟩
  rw [ZMod.val_neg_of_ne_zero]
  omega

lemma choose_short (hp : p % 2 = 1) (hz : z ≠ 0) :
    ∃ j : ℕ, (0 < j ∧ 2*j < p) ∧ (j:ZMod p) = z ∨
      (0 < j ∧ 2*j < p) ∧ (j:ZMod p) = -z := by
  rcases halves hp z with h|h
  · have : z.val ≠ 0 := by simpa using hz
    exact ⟨_,Or.inl ⟨⟨by omega,by omega⟩,ZMod.natCast_zmod_val z⟩⟩
  have : (-z).val ≠ 0 := by simpa using hz
  exact ⟨_,Or.inr ⟨⟨by omega,by omega⟩,ZMod.natCast_zmod_val (-z)⟩⟩

end

section

variable {u t w F : A → ℤ} {f g : Net A}
variable {c : ℕ → A} {P : ℕ → A → Prop}
variable [Fact p.Prime] {s r z α β : ZMod p} {m₀ : ℕ}
variable {L : ZMod p → ℤ} {V W : ZMod p →+ A} {π : A →+ ZMod p}

def Hit (c : ℕ → A) (P : ℕ → A → Prop) (j : ℕ) (x : A) :=
  P j x ∨ P j (x-c j)

lemma no_hit (hn : ∀ j ∈ J, ¬ Hit c P j x) : taken J c P x = 0 := by
  rw [taken,Finset.sum_apply]
  apply sum_eq_zero
  intro j hj
  obtain ⟨ha,hb⟩ := not_or.mp (hn j hj)
  rw [bump,mark,mark,bit_no ha,bit_no hb,add_zero]

set_option maxHeartbeats 960000 in
lemma unique_hit (ha : ∀ j ∈ J, P j x → ¬ P j (x-c j))
    (hu : ∀ i ∈ J, ∀ j ∈ J, Hit c P i x → Hit c P j x → i = j) :
    taken J c P x = bit (∃ j ∈ J, Hit c P j x) := by
  by_cases he : ∃ j ∈ J, Hit c P j x
  · rw [bit_yes he]
    obtain ⟨j,hj,hh⟩ := he
    have hid (i) (hi : i ∈ J) (hne : i ≠ j) : bump (c i) (mark P i) x = 0 := by
      obtain ⟨h₁,h₂⟩ := not_or.mp (show ¬ Hit c P i x from fun h => hne (hu i hi j hj h hh))
      simp [bump,mark,bit_no h₁,bit_no h₂]
    rw [taken,Finset.sum_apply,sum_eq_single_of_mem j hj hid]
    rcases hh with hh|hh
    · simp [bump,mark,bit_yes hh,bit_no (ha _ hj hh)]
    simp [bump,mark,bit_yes hh,bit_no (show ¬ P j x from fun h => ha _ hj h hh)]
  rw [bit_no he]
  exact no_hit fun j hj h => he ⟨j,hj,h⟩

lemma Switch.combine (hs : Switch J c h P)
    (hu : ∀ j ∈ J, ∀ F, UpLaw h (c j) (P j) F → ∀ x y, F x = F y)
    (hy : ∀ F, SideLaw J c h P F → ∀ x y, F x = F y) :
    Packed (strand h + ∑ j ∈ J, strand (c j)) := by
  rw [← switch_sum J c h P]
  exact (hs.side hy).pack.add (pack_sum (fun j hj => (hs.up hj (hu j hj)).pack))

end

section

variable {u t w F : A → ℤ} {f g : Net A}
variable {c : ℕ → A} {P : ℕ → A → Prop}
variable [Fact p.Prime] {s r z α β : ZMod p} {m₀ : ℕ}
variable {L : ZMod p → ℤ} {V W : ZMod p →+ A} {π : A →+ ZMod p}

/- Coordinates for a plane. The projection is the vertical coordinate
   in this basis, chosen so the horizontal generator advances by one. -/
def node (W V : ZMod p →+ A) (i z : ZMod p) := W i + V z

def height (V : ZMod p →+ A) (j : ℕ) := V j

structure Plane (W V : ZMod p →+ A) (π : A →+ ZMod p) : Prop where
  all : ∀ x, ∃ i z, node W V i z = x
  level : ∀ i z, π (node W V i z) = z

lemma make_plane (hb : ∀ x, ∃ i z, node W V i z = x)
    (ha : Fintype.card A = p^2) : ∃ π, Plane W V π := by
  have hu : Surjective (W.coprod V) := by
    intro x
    obtain ⟨i,z,he⟩ := hb x
    exact ⟨(i,z),he⟩
  have hbij : Bijective (W.coprod V) := by
    apply (Fintype.bijective_iff_surjective_and_card _).mpr
    exact ⟨hu,by rw [Fintype.card_prod,ZMod.card,ha,pow_two]⟩
  let e := AddEquiv.ofBijective (W.coprod V) hbij
  refine ⟨(AddMonoidHom.snd _ _).comp e.symm.toAddMonoidHom,hb,fun i z => ?_⟩
  exact congrArg Prod.snd (e.symm_apply_apply (i,z))

lemma Plane.on_v (g : Plane W V π) (z : ZMod p) : π (V z) = z := by
  simpa [node] using g.level 0 z

lemma node_add (W V : ZMod p →+ A) (i z k u : ZMod p) :
    node W V i z + node W V k u = node W V (i+k) (z+u) := by
  simp only [node,map_add];abel

lemma node_move (W V : ZMod p →+ A) (i z : ZMod p) (j : ℕ) :
    node W V i z + height V j = node W V i (z+j) := by
  simp [node,height,add_assoc]

def base (p j : ℕ) [Fact p.Prime] : ZMod p := -(j:ZMod p)/2
def chosen (π : A →+ ZMod p) (j : ℕ) (x : A) := π x = base p j
def Bad (J : Finset ℕ) (z : ZMod p) := ∃ j ∈ J, z = base p j ∨ z = -base p j

lemma base_both (hp : 2 < p) (j : ℕ) : base p j + j = -base p j := by
  unfold base
  have := two_ne hp
  field_simp
  ring

lemma base_inj (hp : 2 < p) (hs : Short p J) (hi : i ∈ J) (hj : j ∈ J)
    (he : base p i = base p j) : i = j := by
  unfold base at he
  exact hs.same hi hj (neg_injective (div_left_inj₀ (two_ne hp) |>.mp he))

lemma base_opp (hp : 2 < p) (hs : Short p J) (hi : i ∈ J) (hj : j ∈ J) :
    base p i ≠ -base p j := by
  unfold base
  intro he
  rw [← neg_div] at he
  exact hs.different hi hj (neg_injective ((div_left_inj₀ (two_ne hp)).mp he))

end

section

variable {u t w F : A → ℤ} {f g : Net A}
variable {c : ℕ → A} {P : ℕ → A → Prop}
variable [Fact p.Prime] {s r z α β : ZMod p} {m₀ : ℕ}
variable {L : ZMod p → ℤ} {V W : ZMod p →+ A} {π : A →+ ZMod p}

lemma Plane.pair (g : Plane W V π) (hp : 2 < p) (j : ℕ) (x : A) :
    chosen π j (x - height V j) ↔ π x = -base p j := by
  rw [chosen,height,map_sub,g.on_v,sub_eq_iff_eq_add,base_both hp]

lemma Plane.taken (g : Plane W V π) (hp : 2 < p) (hs : Short p J) (x : A) :
    taken J (height V) (chosen π) x = bit (Bad J (π x)) := by
  have he (j : ℕ) : Hit (height V) (chosen π) j x ↔ π x = base p j ∨ π x = -base p j :=
    or_congr Iff.rfl (g.pair hp j x)
  rw [unique_hit]
  · simp only [Bad,he]
  · intro j hj ht ht'
    exact base_opp hp hs hj hj (ht.symm.trans ((g.pair hp j x).mp ht'))
  intro i hi j hj ha hb
  rcases (he i).mp ha with ha|ha <;> rcases (he j).mp hb with hb|hb
  · exact base_inj hp hs hi hj (ha.symm.trans hb)
  · exact (base_opp hp hs hi hj (ha.symm.trans hb)).elim
  · exact (base_opp hp hs hj hi (hb.symm.trans ha)).elim
  exact base_inj hp hs hi hj (neg_injective (ha.symm.trans hb))

lemma Plane.switch (g : Plane W V π) (hp : 2 < p) (hs : Short p J) (α : ZMod p) :
    Switch J (height V) (node W V α 1) (chosen π) := by
  constructor
  · intro j hj x hx h'
    unfold chosen at hx h'
    rw [map_sub,g.level,hx] at h'
    exact one_ne_zero (sub_eq_self.mp h')
  intro x
  rw [g.taken hp hs]
  exact bit_le _

lemma bad_neg : Bad J (-z) ↔ Bad J z := by
  simp only [Bad,neg_eq_iff_eq_neg,neg_neg,or_comm]

lemma good_zero (hp : 2 < p) (hs : Short p J) : ¬ Bad J (0:ZMod p) := by
  rintro ⟨j,hj,he⟩
  have ht : base p j ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hs.nz hj)) (two_ne hp)
  exact he.elim ht.symm (neg_ne_zero.mpr ht).symm

lemma some_bad (hp : 2 < p) (ho : p % 2 = 1) (hs : Short p J) (hj : J.Nonempty) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ p/2 ∧ Bad J (j:ZMod p) := by
  obtain ⟨i,hi⟩ := hj
  have ht : base p i ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hs.nz hi)) (two_ne hp)
  obtain ⟨j,h⟩ := choose_short ho ht
  rcases h with ⟨ha,he⟩|⟨ha,he⟩
  · exact ⟨j,ha.1,by omega,_,hi,Or.inl he⟩
  exact ⟨j,ha.1,by omega,_,hi,Or.inr he⟩

end

section

variable {u t w F : A → ℤ} {f g : Net A}
variable {c : ℕ → A} {P : ℕ → A → Prop}
variable [Fact p.Prime] {s r z α β : ZMod p} {m₀ : ℕ}
variable {L : ZMod p → ℤ} {V W : ZMod p →+ A} {π : A →+ ZMod p}

set_option maxHeartbeats 960000 in
lemma Plane.rise (g : Plane W V π) (hp : 2 < p) (hα : α ≠ 0)
    (hj : (j:ZMod p) ≠ 0) (F : A → ℤ)
    (hF : UpLaw (node W V α 1) (height V j) (chosen π j) F) (x y : A) :
    F x = F y := by
  let a := base p j
  let L := fun i z => F (node W V i z)
  have hgap (i z) (ha : z ≠ a) (hb : z ≠ a+1) : L i z = L i (z+j) := by
    unfold L
    rw [← node_move]
    apply hF.1
    · rwa [chosen,g.level]
    rwa [chosen,map_sub,g.level,g.level,sub_eq_iff_eq_add]
  have hn : a ≠ a+1 := by simp
  have hpairs i := two_gaps (L:=L i) hj hn (hgap i)
  have links (i) :
      L i a = L (i+α) (a+1) ∧ L i (a+j) = L (i+α) (a+j+1) := by
    have he := hF.2 (node W V i a) (g.level i a)
    rwa [node_add,node_move,node_add] at he
  have hfirst (i) : L i a = L (i+(α+α)) a := by
    rw [← add_assoc,(links i).1,(hpairs (i+α)).2,(links (i+α)).2]
    exact (show a+j+1 = a+1+j from add_right_comm _ _ _) ▸
      (hpairs (i+α+α)).1.symm
  have hs : α+α ≠ 0 := by rw [← two_mul];exact mul_ne_zero (two_ne hp) hα
  have hg (i) : L i (a+j) = L i a := by
    rw [(links i).2,add_right_comm a (j:ZMod p) 1,← (hpairs (i+α)).1]
    exact by_shift (L:=fun i => L i a) hs hfirst _ _
  have ht (i z) : L i z = L 0 a := by
    refine (one_gap (L:=L i) hj (a+1) ?_ z a).trans (by_shift (L:=fun i => L i a) hs hfirst i 0)
    intro w hw
    by_cases h : w = a
    · subst w
      exact (hg i).symm
    exact hgap i w h hw
  obtain ⟨i,z,rfl⟩ := g.all x
  obtain ⟨k,t,rfl⟩ := g.all y
  exact (ht i z).trans (ht k t).symm

end

section

variable {u t w F : A → ℤ} {f g : Net A}
variable {c : ℕ → A} {P : ℕ → A → Prop}
variable [Fact p.Prime] {s r z α β : ZMod p} {m₀ : ℕ}
variable {L : ZMod p → ℤ} {V W : ZMod p →+ A} {π : A →+ ZMod p}

/- The unswitched and switched levels form two rails. At an
   unchosen level we advance on both rails, in opposite directions.
   At a chosen level we interchange the rails. -/
structure Ladder (J : Finset ℕ) (L : ZMod p → ZMod p → ℤ) : Prop where
  advance : ∀ z, ¬ Bad J z → ∀ i, L i z = L (i+1) (z+1)
  turn : ∀ z, Bad J z → ∀ i, L i z = L i (-z) ∧ L i (1+z) = L i (1-z)

set_option maxHeartbeats 960000 in
lemma Plane.ladder (g : Plane W V π) (hp : 2 < p) (hs : Short p J)
    (hf : SideLaw J (height V) (node W V 1 1) (chosen π) F) :
    Ladder J (fun i z => F (node W V i z)) := by
  constructor
  · intro z hz i
    rw [← node_add]
    apply hf.1
    rw [g.taken hp hs,g.level,bit_no hz]
  intro z hz i
  obtain ⟨j,hj,he⟩ := hz
  have ht (a : ZMod p) := hf.2 j hj (node W V a (base p j)) (g.level _ _)
  have hk : F (node W V i (base p j)) = F (node W V i (-base p j)) ∧
      F (node W V i (1+base p j)) = F (node W V i (1-base p j)) := by
    have h₁ := (ht i).1
    have h₂ := (ht (i-1)).2
    rw [node_move,base_both hp] at h₁
    rw [node_add,sub_add_cancel,node_move,add_comm (base p j) 1,add_assoc,base_both hp,
      ← sub_eq_add_neg] at h₂
    exact ⟨h₁,h₂⟩
  rcases he with rfl|rfl
  · exact hk
  simpa only [neg_neg,← sub_eq_add_neg,sub_neg_eq_add] using And.intro hk.1.symm hk.2.symm

set_option maxHeartbeats 960000 in
lemma Ladder.traverse {L : ZMod p → ZMod p → ℤ} (h : Ladder J L)
    (hz : ¬ Bad J (0:ZMod p)) (n : ℕ) (hn : 1 ≤ n) :
    ∃ r : ℤ, (1-(n:ℤ) ≤ r ∧ r ≤ n) ∧
      (∀ j : ℕ, 1 ≤ j → j < n → Bad J (j:ZMod p) → 2-(n:ℤ) ≤ r ∧ r < n) ∧
      ∀ x : ZMod p, L (x+r) n = L x 0 ∧ L (x+1-r) (1-n) = L x 0 := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨1,by norm_num,fun j hj hl _ => by omega,fun x => ?_⟩
    simpa using And.intro (h.advance 0 hz x).symm (rfl : L x 0 = L x 0)
  | succ n hn ih =>
    obtain ⟨r,hr,ht,he⟩ := ih
    by_cases hb : Bad J (n:ZMod p)
    · refine ⟨1-r,by omega,fun _ _ _ _ => by omega,fun x => ?_⟩
      obtain ⟨h₁,h₂⟩ := he x
      rw [Int.cast_sub,Int.cast_one,Nat.cast_succ,← add_sub_assoc,
        sub_add_eq_sub_sub_swap,sub_self,zero_sub,add_comm (n:ZMod p) 1]
      have h₃ : x + 1 - (1-r) = x + (r:ZMod p) := by abel
      rw [h₃,(h.turn _ hb _).2,← (h.turn _ hb _).1]
      exact ⟨h₂,h₁⟩
    refine ⟨r+1,by omega,?_,fun x => ?_⟩
    · intro j hj hl hj'
      have : j ≠ n := fun he => hb (he ▸ hj')
      have := ht j hj (by omega) hj'
      omega
    obtain ⟨h₁,h₂⟩ := he x
    rw [Int.cast_add,Int.cast_one,Nat.cast_succ,← add_assoc,← h.advance _ hb]
    refine ⟨h₁,?_⟩
    have hb' := mt bad_neg.mp hb
    rw [show (1:ZMod p) - (n + 1) = -(n:ZMod p) by abel,h.advance _ hb',
      show x+1-(r+1)+1=x+1-(r:ZMod p) by abel,add_comm (-(n:ZMod p)) 1,← sub_eq_add_neg]
    exact h₂

end

section

variable {u t w F : A → ℤ} {f g : Net A}
variable {c : ℕ → A} {P : ℕ → A → Prop}
variable [Fact p.Prime] {s r z α β : ZMod p} {m₀ : ℕ}
variable {L : ZMod p → ℤ} {V W : ZMod p →+ A} {π : A →+ ZMod p}

set_option maxHeartbeats 960000 in
lemma Ladder.connected {L : ZMod p → ZMod p → ℤ} (h : Ladder J L)
    (hp : 2 < p) (ho : p % 2 = 1) (hs : Short p J) (hj : J.Nonempty) :
    ∀ i z, L i z = L 0 0 := by
  have hz := good_zero hp hs
  let n := p/2 + 1
  obtain ⟨r,_,hb,he⟩ := h.traverse hz n (Nat.succ_pos _)
  obtain ⟨j,hj,hj',hbad⟩ := some_bad hp ho hs hj
  obtain ⟨ha,hb⟩ := hb j hj (Nat.lt_succ_of_le hj') hbad
  have hn : (1:ZMod p) - n = n := by
    have h₁ : n+n = p+1 := by unfold n;omega
    rw [sub_eq_iff_eq_add,← Nat.cast_add,h₁,Nat.cast_add,ZMod.natCast_self,zero_add,Nat.cast_one]
  let δ := 2*r-1
  have hδ : (δ:ZMod p) ≠ 0 := by
    intro h'
    have hdiv := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd δ p).mp h')
    rw [Int.natAbs_natCast] at hdiv
    have hpos : 0 < δ.natAbs := by unfold δ;omega
    have := Nat.le_of_dvd hpos hdiv
    unfold n at ha hb
    unfold δ at this
    omega
  have he' (x : ZMod p) : L x 0 = L (x+δ) 0 := by
    have ht := (he (x+δ)).2
    rw [hn,show x+δ+1-(r:ZMod p) = x+(r:ZMod p) by unfold δ;push_cast;ring] at ht
    exact (he x).1.symm.trans ht
  have hc (x : ZMod p) : L x 0 = L 0 0 := by_shift (L:=fun w => L w 0) hδ he' _ _
  intro i z
  by_cases h' : z = 0
  · subst z;exact hc _
  have ht : z.val ≠ 0 := by simpa using h'
  obtain ⟨u,_,_,hu⟩ := h.traverse hz z.val (by omega)
  simpa using ((hu (i-u)).1.trans (hc _))

lemma Plane.straight (g : Plane W V π) (hp : 2 < p) (ho : p % 2 = 1)
    (hs : Short p J) (hj : J.Nonempty) (F : A → ℤ)
    (hf : SideLaw J (height V) (node W V 1 1) (chosen π) F) (x y : A) :
    F x = F y := by
  have ht := (g.ladder hp hs hf).connected hp ho hs hj
  obtain ⟨i,z,rfl⟩ := g.all x
  obtain ⟨k,t,rfl⟩ := g.all y
  exact (ht i z).trans (ht k t).symm

lemma Plane.block (g : Plane W V π) (hp : 2 < p) (ho : p % 2 = 1)
    (hs : Short p J) (hj : J.Nonempty) :
    Packed (strand (node W V 1 1) + ∑ j ∈ J, strand (height V j)) :=
  (g.switch hp hs 1).combine (fun _ hi => g.rise hp one_ne_zero (hs.nz hi))
    (g.straight hp ho hs hj)

end

section

variable {u t w F : A → ℤ} {f g : Net A}
variable {c : ℕ → A} {P : ℕ → A → Prop}
variable [Fact p.Prime] {s r z α β : ZMod p} {m₀ : ℕ}
variable {L : ZMod p → ℤ} {V W : ZMod p →+ A} {π : A →+ ZMod p}

/- When there are three pairwise independent directions, take a
   second horizontal generator advancing the same projection. Give
   its two chosen levels to the vertical cycle. Its other levels,
   together with the two levels freed from the original horizontal
   generator, form a third cycle with nonzero displacement. -/
set_option maxHeartbeats 960000 in
lemma helix {L : ZMod p → ZMod p → ℤ} (u : ZMod p → ZMod p)
    (hu : ∑ z, u z ≠ 0) (hl : ∀ i z, L i z = L (i+u z) (z+1)) :
    ∀ i z, L i z = L 0 0 := by
  let a (n : ℕ) := ∑ j ∈ Finset.range n, u j
  have he (x : ZMod p) (n : ℕ) : L x 0 = L (x+a n) n := by
    induction n with
    | zero => simp [a]
    | succ n ih =>
      rw [ih,hl (x+a n) n,Nat.cast_succ,add_assoc,show a (n+1) = a n + u n from sum_range_succ _ n]
  have ht : a p = ∑ z, u z := by
    refine sum_bij (fun j _ => (j:ZMod p)) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro i hi j hj h
      exact cast_eq (mem_range.mp hi) (mem_range.mp hj) h
    exact fun z _ => ⟨z.val,mem_range.mpr (ZMod.val_lt z),ZMod.natCast_zmod_val z⟩
  have h₁ (x) : L x 0 = L (x + ∑ z, u z) 0 := by
    simpa only [ht,ZMod.natCast_self] using he x p
  intro i z
  have hh := he (i-a z.val) z.val
  rw [sub_add_cancel,ZMod.natCast_zmod_val] at hh
  exact hh.symm.trans (by_shift (L:=fun w => L w 0) hu h₁ _ _)

def pace (j : ℕ) (α : ZMod p) (z : ZMod p) :=
  if Bad {j} z then (1:ZMod p) else α

lemma pace_sum (hp : 2 < p) (hs : Short p {j}) (hα : α ≠ 1) :
    ∑ z, pace j α z ≠ 0 := by
  have hn := base_opp hp hs (mem_singleton_self j) (mem_singleton_self j)
  have he (z : ZMod p) : pace j α z = α + (if z = base p j then 1-α else 0) +
      (if z = -base p j then 1-α else 0) := by
    by_cases ha : z = base p j
    · subst z;simp [pace,Bad,hn]
    by_cases hb : z = -base p j
    · simp [pace,Bad,ha,hb,Ne.symm hn]
    simp [pace,Bad,ha,hb]
  simp only [he,sum_add_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,
    ZMod.natCast_self,zero_mul,zero_add,sum_ite_eq',mem_univ,ite_true]
  rw [← two_mul]
  exact mul_ne_zero (two_ne hp) (sub_ne_zero.mpr hα.symm)

end

section

variable {u t w F : A → ℤ} {f g : Net A}
variable {c : ℕ → A} {P : ℕ → A → Prop}
variable [Fact p.Prime] {s r z α β : ZMod p} {m₀ : ℕ}
variable {L : ZMod p → ℤ} {V W : ZMod p →+ A} {π : A →+ ZMod p}

def mix (a b : A) (u : A → ℤ) := step a (1-u) + step b u

set_option maxHeartbeats 960000 in
lemma Plane.extra (g : Plane W V π) (hp : 2 < p) (hs : Short p {j}) (hα : α ≠ 1) :
    Round (mix (node W V α 1) (node W V 1 1) (CaySq.taken {j} (height V) (chosen π))) := by
  let u := CaySq.taken {j} (height V) (chosen π)
  have hu (x : A) : u x = bit (Bad {j} (π x)) := g.taken hp hs x
  have hu' (x : A) : 0 ≤ u x := taken_nn _ _ _ _
  have hv (x : A) : 0 ≤ (1-u) x := sub_nonneg.mpr ((g.switch hp hs 1).matching x)
  refine ⟨fun x y => add_nonneg (step_nn _ hv x y) (step_nn _ hu' x y),?_,?_,?_⟩
  · intro x y
    exact congrArg₂ (· + ·) (step_sym _ _ _ _) (step_sym _ _ _ _)
  · intro x
    rw [mix,row_add,row_step,row_step]
    simp only [bump,Pi.sub_apply,Pi.one_apply,g.taken hp hs,map_sub,g.level]
    ring
  intro F hf x y
  have hmove (i z) :
      F (node W V i z) = F (node W V (i+pace j α z) (z+1)) := by
    rw [← node_add]
    apply hf
    by_cases hb : Bad {j} z
    · rw [pace,if_pos hb]
      apply add_pos_of_nonneg_of_pos (step_nn _ hv _ _) (step_pos _ hu' ?_)
      rw [hu,g.level,bit_yes hb]
      decide
    rw [pace,ite_eq_right hb]
    apply add_pos_of_pos_of_nonneg (step_pos _ hv ?_) (step_nn _ hu' _ _)
    simp [hu,g.level,bit_no hb]
  have hh := helix (L:=fun i z => F (node W V i z)) _ (pace_sum hp hs hα) hmove
  obtain ⟨i,z,rfl⟩ := g.all x
  obtain ⟨k,t,rfl⟩ := g.all y
  exact (hh i z).trans (hh k t).symm

set_option maxHeartbeats 960000 in
lemma Plane.complement (g : Plane W V π) (hp : 2 < p) (hs : Short p {j}) (α : ZMod p) :
    across {j} (height V) (node W V 1 1) (chosen π) +
      upright (node W V α 1) (height V j) (mark (chosen π) j) +
      mix (node W V α 1) (node W V 1 1) (CaySq.taken {j} (height V) (chosen π)) =
    strand (node W V α 1) + (strand (node W V 1 1) + strand (height V j)) := by
  have he : bump (node W V α 1) (mark (chosen π) j) =
      bump (node W V 1 1) (mark (chosen π) j) := by
    funext x
    simp [bump,mark,chosen,map_sub,g.level]
  have h₁ := switch_sum {j} (height V) (node W V 1 1) (chosen π)
  rw [sum_singleton,sum_singleton] at h₁
  rw [← h₁,upright,upright,he,mix,CaySq.taken,sum_singleton]
  have ht (d : A) (u : A → ℤ) : strand d = step d (1-u) + step d u := by
    rw [step_add,sub_add_cancel,strand]
  rw [ht (node W V α 1) (bump (height V j) (mark (chosen π) j))]
  abel

lemma Plane.three (g : Plane W V π) (hp : 2 < p) (ho : p % 2 = 1)
    (hs : Short p {j}) (hα : α ≠ 0) (hα' : α ≠ 1) :
    Packed (strand (node W V α 1) + (strand (node W V 1 1) + strand (height V j))) := by
  rw [← g.complement hp hs]
  have hm := mem_singleton_self j
  exact (((g.switch hp hs 1).side (g.straight hp ho hs ⟨_,hm⟩)).pack.add
    ((g.switch hp hs α).up hm (g.rise hp hα (hs.nz hm))).pack).add (g.extra hp hs hα').pack

end

section

variable {u t w F : A → ℤ} {f g : Net A}
variable {c : ℕ → A} {P : ℕ → A → Prop}
variable [Fact p.Prime] {s r z α β : ZMod p} {m₀ : ℕ}
variable {L : ZMod p → ℤ} {V W : ZMod p →+ A} {π : A →+ ZMod p}
variable {U : ℕ → ZMod p} {lo hi l b' : ℕ}

/- The reflected zigzag. Recursion cuts a strictly shorter
   subinterval, switching between its right and left ends. -/
def Band (lo hi : ℕ) (x : ZMod p) : Prop :=
  ∃ i : ℕ, lo < i ∧ i < hi ∧ (x=i ∨ x= -(i:ZMod p))

def Rim (lo hi : ℕ) (x : ZMod p) : Prop :=
  x = -(lo : ZMod p) ∨ (x=hi ∧ hi ≤ p/2)

lemma Band.neg (h : Band lo hi z) : Band lo hi (-z) := by
  obtain ⟨i,hi,hj,he⟩ := h
  exact ⟨i,hi,hj,he.elim (fun h => Or.inr (congrArg Neg.neg h))
    (fun h => Or.inl (neg_eq_iff_eq_neg.mpr h))⟩

lemma Band.mono {a b : ℕ} (h : Band lo hi z) (ha : a ≤ lo) (hb : hi ≤ b) : Band a b z := by
  obtain ⟨i,hi,hj,he⟩ := h
  exact ⟨i,ha.trans_lt hi,hj.trans_le hb,he⟩

lemma Band.neq (ho : p % 2 = 1) (hh : hi ≤ p/2 + 1) (h : Band lo hi r)
    (hi' : i ≤ p/2) (he : i ≤ lo ∨ hi ≤ i) : r ≠ (i : ZMod p) := by
  obtain ⟨j,hj,hj',ht⟩ := h
  intro heq
  rcases ht with ht | ht
  · have := cast_eq (show i < p by omega) (show j < p by omega) (heq.symm.trans ht)
    omega
  exact cast_opp (by omega) (by omega) (heq.symm.trans ht)

lemma Band.off (ho : p % 2 = 1) (hh : hi ≤ p/2 + 1) (h : Band lo hi z) (he : Rim lo hi r) :
    z ≠ r := by
  rcases he with ha|⟨ha,hb⟩
  · intro ht
    obtain ⟨i,hi',hi'',ht'⟩ := h
    have hn := Band.neq ho hh (Band.neg (show Band lo hi z from ⟨i,hi',hi'',ht'⟩))
      (show lo ≤ p/2 by omega) (Or.inl le_rfl)
    exact hn (by rw [ht,ha,neg_neg])
  exact fun ht => Band.neq ho hh h hb (Or.inr le_rfl) (ht.trans ha)

lemma Band.asym (ho : p % 2 = 1) (hh : hi ≤ p/2 + 1) (h : Band lo hi z) : z ≠ -z := by
  obtain ⟨i,hi',hi'',h⟩ := h
  have ht : (i:ZMod p) ≠ -(i:ZMod p) := cast_opp (by omega) (by omega)
  rcases h with rfl|rfl
  · exact ht
  simpa using Ne.symm ht

def Touch (U : ℕ → ZMod p) (j : ℕ) (x : ZMod p) := x = U j ∨ x = U j + j
def Used (J : Finset ℕ) (U : ℕ → ZMod p) (x : ZMod p) := ∃ j ∈ J, Touch U j x
def Both (J : Finset ℕ) (U : ℕ → ZMod p) (x : ZMod p) := Used J U x ∨ Used J U (-x)
def Joins (J : Finset ℕ) (U : ℕ → ZMod p) (F : ZMod p → ℤ) :=
  ∀ j ∈ J, F (U j) = F (U j + j)

lemma both_neg : Both J U (-z) ↔ Both J U z := by simp only [Both,neg_neg,or_comm]

structure Zig (J : Finset ℕ) (U : ℕ → ZMod p) (lo hi : ℕ) (r : ZMod p) : Prop where
  inside : ∀ x, Used J U x → x = r ∨ Band lo hi x
  separate : ∀ i ∈ J, ∀ j ∈ J, ∀ x, Touch U i x → Touch U j x → i=j
  distinct : ∀ j ∈ J, U j ≠ -(U j+j)
  spare : J.Nonempty → ∃ x, Band lo hi x ∧ Both J U x ∧ ¬ Used J U x
  join : ∀ F : ZMod p → ℤ, F r = F (-r) → Joins J U F → Joins J U (fun x => F (-x)) →
    ∀ x, Both J U x → F x = F r
  front : ∀ F : ZMod p → ℤ, Joins J U F → Joins J U (fun x => F (1-x)) →
    (∀ i : ℕ, lo < i → i < hi → ¬ Both J U (i:ZMod p) → F i = F ((i:ZMod p)+1)) →
      ∀ i : ℕ, lo < i → i ≤ hi → F i = F hi

end

section

variable {u t w F : A → ℤ} {f g : Net A}
variable {c : ℕ → A} {P : ℕ → A → Prop}
variable [Fact p.Prime] {s r z α β : ZMod p} {m₀ : ℕ}
variable {L : ZMod p → ℤ} {V W : ZMod p →+ A} {π : A →+ ZMod p}
variable {U : ℕ → ZMod p} {lo hi l b' : ℕ}

lemma Band.index (ho : p % 2=1) (hh : hi ≤ p/2+1) (hi' : i ≤ p/2)
    (h : Band lo hi (i:ZMod p)) : lo < i ∧ i < hi := by
  by_contra hn
  exact h.neq ho hh hi' (by omega) rfl

lemma Band.pair (ho : p % 2=1) (hh : hi ≤ p/2+1) (hz : Band lo hi z) (hr : Rim lo hi r) :
    z ≠ r ∧ -z ≠ r ∧ z ≠ -r ∧ -z ≠ -r :=
  ⟨hz.off ho hh hr,hz.neg.off ho hh hr,
    fun he => hz.neg.off ho hh hr (neg_eq_iff_eq_neg.mpr he),
    fun he => hz.off ho hh hr (neg_injective he)⟩

lemma closed_strip {F : ZMod p → ℤ} (h : ∀ i : ℕ, lo < i → i < hi → F i = F ((i:ZMod p)+1))
    (i : ℕ) (ha : lo < i) (hb : i ≤ hi) : F i = F hi := by
  have aux (j : ℕ) (h₁ : i ≤ j) (h₂ : j ≤ hi) : F i = F j := by
    induction j, h₁ using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      rw [Nat.cast_succ]
      exact (ih (by omega)).trans (h j (by omega) h₂)
  exact aux _ hb le_rfl

def Strip (lo hi l b : ℕ) (z r : ZMod p) : Prop :=
  ∀ F : ZMod p → ℤ, F (-z)=F r → F (1-(-z))=F (1-r) →
    (∀ i : ℕ, l < i → i ≤ b → F i = F b) →
    (∀ i : ℕ, lo < i → i < hi → (i < l ∨ b < i) → F i = F ((i:ZMod p)+1)) →
    ∀ i : ℕ, lo < i → i ≤ hi → F i = F hi

lemma strip_right (hl : lo < n) (hr : n < hi) :
    Strip lo hi lo n (n:ZMod p) (-(lo:ZMod p)) := by
  intro F _ h ht hu i ha hb
  have ho := closed_strip (F:=F) (lo:=n) (hi:=hi) (fun k hk hk' =>
    hu k (by omega) hk' (Or.inr hk))
  by_cases hn : n < i
  · exact ho _ hn hb
  rw [sub_neg_eq_add,sub_neg_eq_add,add_comm (1:ZMod p),add_comm (1:ZMod p),
    ← Nat.cast_succ,← Nat.cast_succ] at h
  exact (ht i ha (by omega)).trans (((ht (lo+1) (by omega) hl).symm.trans h.symm).trans
    (ho (n+1) (by omega) hr))

lemma strip_left (hl : lo < n) (hr : n < hi) :
    Strip lo hi n hi (-(n:ZMod p)) (hi:ZMod p) := by
  intro F h _ ht hu i ha hb
  rw [neg_neg] at h
  by_cases hn : n < i
  · exact ht i hn hb
  exact (closed_strip (F:=F) (lo:=lo) (hi:=n) (fun k hk hk' =>
    hu k hk (by omega) (Or.inl hk')) i ha (by omega)).trans h

lemma Zig.none (lo hi : ℕ) (r : ZMod p) : Zig ∅ (fun _ => 0) lo hi r := by
  refine ⟨by simp [Used],by simp,by simp,by simp,by simp [Both,Used],?_⟩
  intro F _ _ h
  exact closed_strip fun i ha hb => h i ha hb (by simp [Both,Used])

end

section

variable {u t w F : A → ℤ} {f g : Net A}
variable {c : ℕ → A} {P : ℕ → A → Prop}
variable [Fact p.Prime] {s r z α β : ZMod p} {m₀ : ℕ}
variable {L : ZMod p → ℤ} {V W : ZMod p →+ A} {π : A →+ ZMod p}
variable {U : ℕ → ZMod p} {lo hi l b' : ℕ}

lemma added_pair (hn : n ∉ J) (he : -z + n = r) (U : ℕ → ZMod p) (x : ZMod p) :
    Used (insert n J) (update U n (-z)) x ↔ x = -z ∨ x = r ∨ Used J U x := by
  constructor
  · rintro ⟨i,hi,hh⟩
    rcases mem_insert.mp hi with rfl|hi
    · rw [Touch,update_self,he] at hh
      exact hh.imp_right Or.inl
    rw [Touch,update_of_ne (ne_of_mem_of_not_mem hi hn)] at hh
    exact Or.inr (Or.inr ⟨i,hi,hh⟩)
  rintro (h|h|⟨i,hi,hh⟩)
  · exact ⟨n,mem_insert_self _ _,Or.inl (by rwa [update_self])⟩
  · exact ⟨n,mem_insert_self _ _,Or.inr (by rwa [update_self,he])⟩
  exact ⟨i,mem_insert_of_mem hi,by rw [Touch,update_of_ne (ne_of_mem_of_not_mem hi hn)];exact hh⟩

lemma added_join (hn : n ∉ J) (he : -z + n = r) (h : Joins (insert n J) (update U n (-z)) L) :
    L (-z) = L r ∧ Joins J U L := by
  constructor
  · simpa only [update_self,he] using h n (mem_insert_self _ _)
  intro j hj
  simpa only [update_of_ne (ne_of_mem_of_not_mem hj hn)] using h j (mem_insert_of_mem hj)

set_option maxHeartbeats 960000 in
lemma Zig.extend (ho : p % 2=1) (hh : hi ≤ p/2+1) (hr : Rim lo hi r)
    (hz : Band lo hi z) (hz' : Rim l b' z) (hlb : l < b') (hl : lo ≤ l) (hb : b' ≤ hi)
    (hn : n ∉ J) (he : -z + n = r) (hf : Strip lo hi l b' z r) (h : Zig J U l b' z) :
    Zig (insert n J) (update U n (-z)) lo hi r := by
  have hm := added_pair hn he U
  have hhh := hb.trans hh
  obtain ⟨ha,ha',ha'',ha'''⟩ := hz.pair ho hh hr
  have old (x : ZMod p) (hx : Used J U x) : Band lo hi x ∧ x ≠ -z := by
    rcases h.inside x hx with rfl|hx'
    · exact ⟨hz,hz.asym ho hh⟩
    exact ⟨hx'.mono hl hb,(hx'.pair ho hhh hz').2.2.1⟩
  have separate (i j : ℕ) (hj : j ∈ J) (x : ZMod p) (hi : i=n)
      (h₁ : Touch (update U n (-z)) i x) (h₂ : Touch (update U n (-z)) j x) : False := by
    subst i
    rw [Touch,update_self,he] at h₁
    rw [Touch,update_of_ne (ne_of_mem_of_not_mem hj hn)] at h₂
    have ho' := old x ⟨j,hj,h₂⟩
    exact h₁.elim ho'.2 (ho'.1.off ho hh hr)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    rcases (hm x).mp hx with h'|h'|h'
    · exact Or.inr (h'.symm ▸ hz.neg)
    · exact Or.inl h'
    exact Or.inr (old x h').1
  · intro i hi j hj x hi' hj'
    rcases mem_insert.mp hi with hi|hi <;> rcases mem_insert.mp hj with hj|hj
    · exact hi.trans hj.symm
    · exact (separate _ _ hj x hi hi' hj').elim
    · exact (separate _ _ hi x hj hj' hi').elim
    rw [Touch,update_of_ne (ne_of_mem_of_not_mem hi hn)] at hi'
    rw [Touch,update_of_ne (ne_of_mem_of_not_mem hj hn)] at hj'
    exact h.separate _ hi _ hj x hi' hj'
  · intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · rwa [update_self,he]
    rw [update_of_ne (ne_of_mem_of_not_mem hj hn)]
    exact h.distinct _ hj
  · intro _
    by_cases h₀ : J.Nonempty
    · obtain ⟨x,hx,h₁,h₂⟩ := h.spare h₀
      refine ⟨x,hx.mono hl hb,Or.inr ((hm _).mpr (Or.inr (Or.inr (h₁.resolve_left h₂)))),?_⟩
      intro hx'
      exact ((hm x).mp hx').elim (hx.pair ho hhh hz').2.2.1
        (fun he => he.elim ((hx.mono hl hb).off ho hh hr) h₂)
    refine ⟨z,hz,Or.inr ((hm _).mpr (Or.inl rfl)),?_⟩
    intro hz''
    exact ((hm z).mp hz'').elim (hz.asym ho hh)
      (fun ht => ht.elim ha (by rintro ⟨j,hj,_⟩;exact h₀ ⟨j,hj⟩))
  · intro F heq h₁ h₂ x hx
    obtain ⟨h₁,hu⟩ := added_join hn he h₁
    obtain ⟨h₂,hv⟩ := added_join hn he h₂
    rw [neg_neg] at h₂
    have ht := h₂.trans heq.symm
    have hj := h.join F (ht.trans h₁.symm) hu hv
    rcases hx with hx|hx
    · rcases (hm _).mp hx with rfl|rfl|hx
      · exact h₁
      · rfl
      exact (hj x (Or.inl hx)).trans ht
    rcases (hm _).mp hx with hx|hx|hx
    · rw [neg_injective hx];exact ht
    · rw [← neg_neg x,hx];exact heq.symm
    exact (hj x (Or.inr hx)).trans ht
  intro F h₁ h₂ ht
  obtain ⟨h₁,hu⟩ := added_join hn he h₁
  obtain ⟨h₂,hv⟩ := added_join hn he h₂
  have gap (i : ℕ) (hi₁ : lo < i) (hi₂ : i < hi) (h₃ : (i:ZMod p) ≠ -z)
      (h₄ : -(i:ZMod p) ≠ -z) (h₅ : ¬ Both J U (i:ZMod p)) : F i = F ((i:ZMod p)+1) := by
    have hi' : Band lo hi (i:ZMod p) := ⟨i,hi₁,hi₂,Or.inl rfl⟩
    refine ht i hi₁ hi₂ ?_
    rw [Both,hm,hm]
    exact not_or.mpr ⟨not_or.mpr ⟨h₃,not_or.mpr ⟨hi'.off ho hh hr,(not_or.mp h₅).1⟩⟩,
      not_or.mpr ⟨h₄,not_or.mpr ⟨hi'.neg.off ho hh hr,(not_or.mp h₅).2⟩⟩⟩
  apply hf F h₁ h₂
  · apply h.front F hu hv
    intro i hi₁ hi₂ hi₃
    have hx : Band l b' (i:ZMod p) := ⟨i,hi₁,hi₂,Or.inl rfl⟩
    have hm' := hx.pair ho hhh hz'
    exact gap _ (hl.trans_lt hi₁) (hi₂.trans_le hb) hm'.2.2.1 hm'.2.2.2 hi₃
  intro i hi₁ hi₂ hi₃
  have h₆ : Band lo hi (i:ZMod p) := ⟨i,hi₁,hi₂,Or.inl rfl⟩
  have h₇ : (i:ZMod p) ≠ z ∧ -(i:ZMod p) ≠ z := by
    rcases hz' with rfl|⟨rfl,_⟩
    · exact ⟨cast_opp (by omega) (by omega),fun he => by
        have := cast_eq (show i < p by omega) (show l < p by omega) (neg_injective he); omega⟩
    exact ⟨fun he => by
      have := cast_eq (show i < p by omega) (show b' < p by omega) he; omega,
      fun he => cast_opp (by omega) (by omega) he.symm⟩
  have nh : ¬ Band l b' (i:ZMod p) := fun hx => by
    have := hx.index ho hhh (by omega);omega
  refine gap _ hi₁ hi₂ (fun he => h₇.2 (neg_eq_iff_eq_neg.mpr he))
    (fun he => h₇.1 (neg_injective he)) ?_
  rintro (hx|hx)
  · exact nh ((h.inside _ hx).resolve_left h₇.1)
  exact nh (by simpa only [neg_neg] using ((h.inside _ hx).resolve_left h₇.2).neg)

end

section

variable {u t w F : A → ℤ} {f g : Net A}
variable {c : ℕ → A} {P : ℕ → A → Prop}
variable [Fact p.Prime] {s r z α β : ZMod p} {m₀ : ℕ}
variable {L : ZMod p → ℤ} {V W : ZMod p →+ A} {π : A →+ ZMod p}
variable {U : ℕ → ZMod p} {lo hi l b' : ℕ}

set_option maxHeartbeats 960000 in
lemma zigzag (ho : p % 2=1) (hh : hi ≤ p/2+1) (hr : Rim lo hi r)
    (hs : ∀ i ∈ J, 0 < i ∧ i < hi-lo) :
    ∃ U, Zig J U lo hi r := by
  induction J using Finset.strongInductionOn generalizing lo hi r with
  | _ J ih =>
    by_cases h₀ : J.Nonempty
    · let d := J.max' h₀
      have hd : d ∈ J := max'_mem _ _
      obtain ⟨hd₁,hd₂⟩ := hs d hd
      have small (i) (hi : i ∈ J.erase d) : 0 < i ∧ i < d :=
        ⟨(hs i (mem_erase.mp hi).2).1,
          lt_of_le_of_ne (le_max' J i (mem_erase.mp hi).2) (mem_erase.mp hi).1⟩
      rw [← insert_erase hd]
      rcases hr with rfl|⟨rfl,hh'⟩
      · let k := lo+d
        have hk : lo < k ∧ k < hi := by unfold k;omega
        have he : Rim lo k (k:ZMod p) := Or.inr ⟨rfl,by omega⟩
        obtain ⟨U,hU⟩ := ih (J.erase d) (erase_ssubset hd) (by omega) he (by rw [show k-lo=d by omega];exact small)
        have hz : Band lo hi (k:ZMod p) := ⟨k,hk.1,hk.2,Or.inl rfl⟩
        have ht : -(k:ZMod p) + d = -(lo:ZMod p) := by rw [show k=lo+d from rfl,Nat.cast_add];abel
        exact ⟨_,hU.extend ho hh (Or.inl rfl) hz he hk.1 le_rfl hk.2.le
          (notMem_erase d J) ht (strip_right hk.1 hk.2)⟩
      let k := hi-d
      have hk : lo < k ∧ k < hi := by unfold k;omega
      have he : Rim k hi (-(k:ZMod p)) := Or.inl rfl
      obtain ⟨U,hU⟩ := ih (J.erase d) (erase_ssubset hd) hh he (by rw [show hi-k=d by omega];exact small)
      have hz : Band lo hi (-(k:ZMod p)) := ⟨k,hk.1,hk.2,Or.inr rfl⟩
      have ht : -(-(k:ZMod p)) + d = (hi:ZMod p) := by
        rw [neg_neg,← Nat.cast_add,show k+d=hi by omega]
      exact ⟨_,hU.extend ho hh (Or.inr ⟨rfl,hh'⟩) hz he hk.2 hk.1.le le_rfl
        (notMem_erase d J) ht (strip_left hk.1 hk.2)⟩
    rw [not_nonempty_iff_eq_empty.mp h₀]
    exact ⟨_,Zig.none _ _ _⟩

lemma zig (ho : p % 2=1) (hs : Short p J) :
    ∃ U, Zig J U 0 (p/2+1) (0:ZMod p) := by
  apply zigzag ho le_rfl (Or.inl (by simp))
  intro i hi
  have := hs _ hi
  omega

end

section

variable {u t w F : A → ℤ} {f g : Net A}
variable {c : ℕ → A} {P : ℕ → A → Prop}
variable [Fact p.Prime] {s r z α β : ZMod p} {m₀ : ℕ}
variable {L : ZMod p → ℤ} {V W : ZMod p →+ A} {π : A →+ ZMod p}
variable {U : ℕ → ZMod p} {lo hi l b' : ℕ}

abbrev PathPair (J : Finset ℕ) (U : ℕ → ZMod p) := Zig J U 0 (p/2+1) 0

set_option maxHeartbeats 960000 in
lemma boundary (ho : p % 2=1) (hh : PathPair J U)
    (hm : Joins J U L) (hn : Joins J U (fun x => L (1-x)))
    (ht : ∀ x, ¬ Both J U x → L x = L (x+1)) :
    ∀ z, L z = L 0 := by
  let n := p/2+1
  have he : (1:ZMod p) - n = n := by
    have he' : n+n = p+1 := by unfold n;omega
    rw [sub_eq_iff_eq_add,← Nat.cast_add,he',Nat.cast_add,ZMod.natCast_self,zero_add,Nat.cast_one]
  have ha (i : ℕ) (hi : 0 < i) (hi' : i ≤ n) : L i = L n :=
    hh.front L hm hn (fun _ _ _ h => ht _ h) i hi hi'
  have hb (i : ℕ) (hi : 0 < i) (hi' : i ≤ n) : L (1-i) = L n := by
    let G := fun z => L (1-z)
    have hn' : Joins J U (fun x => G (1-x)) := by simpa [G] using hm
    have ht' (k : ℕ) (_ : 0 < k) (_ : k < p/2+1) (hk : ¬ Both J U (k:ZMod p)) :
        G k = G ((k:ZMod p)+1) := by
      unfold G
      rw [show (1:ZMod p)-(k+1) = -(k:ZMod p) by abel,
        show (1:ZMod p)-k = -(k:ZMod p)+1 by abel]
      exact (ht _ (mt both_neg.mp hk)).symm
    rw [← he] -- reduce at the right endpoint
    exact hh.front G hn hn' ht' i hi hi'
  have hl (z : ZMod p) : L z = L n := by
    by_cases hz : (-z).val ≤ p/2
    · have ht := hb ((-z).val+1) (by omega) (Nat.succ_le_succ hz)
      rw [Nat.cast_succ,ZMod.natCast_zmod_val,show 1-(-z+1)=z by abel] at ht
      exact ht
    have hz' := (halves ho z).resolve_right hz
    have h₁ : 0 < z.val := by
      by_contra! h
      have hh : z = 0 := by simpa using Nat.eq_zero_of_le_zero h
      simp [hh] at hz
    simpa using ha z.val h₁ (Nat.le_succ_of_le hz')
  exact fun z => (hl z).trans (hl 0).symm

end

section

variable {u t w F : A → ℤ} {f g : Net A}
variable {c : ℕ → A} {P : ℕ → A → Prop}
variable [Fact p.Prime] {s r z α β : ZMod p} {m₀ : ℕ}
variable {L : ZMod p → ℤ} {V W : ZMod p →+ A} {π : A →+ ZMod p}
variable {U : ℕ → ZMod p} {lo hi l b' : ℕ}

/- The cyclic case as columns, with a shift at the final seam. -/
def col (h : A) (V : ZMod p →+ A) (i : ℕ) (z : ZMod p) := i • h + V z

structure Board (h : A) (V : ZMod p →+ A) : Prop where
  end_eq : p • h = V 1
  all : ∀ x, ∃ i < p, ∃ z, col h V i z = x
  uniq : ∀ ⦃i j⦄, i < p → j < p → ∀ ⦃z w⦄, col h V i z = col h V j w → i = j ∧ z=w

def pivot (U : ℕ → ZMod p) (i j : ℕ) := if i % 2=0 then U j else -(U j+j)
def zigmark (h : A) (V : ZMod p →+ A) (U : ℕ → ZMod p) (j : ℕ) (x : A) :=
  ∃ i : ℕ, i+1 < p ∧ x = col h V i (pivot U i j)

lemma col_succ (h : A) (V : ZMod p →+ A) (i : ℕ) (z : ZMod p) :
    col h V i z + h = col h V (i+1) z := by
  simp only [col,add_smul,one_smul];abel

lemma col_move (h : A) (V : ZMod p →+ A) (i : ℕ) (z : ZMod p) (j : ℕ) :
    col h V i z + height V j = col h V i (z+j) := by
  simp [col,height,add_assoc]

lemma pivot_ne (hz : PathPair J U) (hj : j ∈ J) (i : ℕ) :
    pivot U (i+1) j ≠ pivot U i j := by
  have h₁ := hz.distinct j hj
  unfold pivot
  split_ifs <;> first | exact h₁ | exact h₁.symm | omega

lemma Board.marked (g : Board h V) (hi : i < p) :
    zigmark h V U j (col h V i z) ↔ i+1 < p ∧ z=pivot U i j := by
  constructor
  · rintro ⟨k,hk,he⟩
    obtain ⟨rfl,rfl⟩ := g.uniq hi (Nat.lt_of_succ_lt hk) he
    exact ⟨hk,rfl⟩
  rintro ⟨h,rfl⟩
  exact ⟨i,h,rfl⟩

lemma Board.prev (g : Board h V) (hi : i < p)
    (hm : zigmark h V U j (col h V i z - h)) :
    ∃ k, i=k+1 ∧ z=pivot U k j := by
  obtain ⟨k,hk,he⟩ := hm
  rw [sub_eq_iff_eq_add,col_succ] at he
  exact ⟨k,g.uniq hi hk he⟩

def mirror (i : ℕ) (z : ZMod p) := if i % 2=0 then z else -z

lemma Board.hit (g : Board h V) (hi : i < p) :
    Hit (height V) (zigmark h V U) j (col h V i z) ↔
      i+1 < p ∧ Touch U j (mirror i z) := by
  have ht : col h V i z - height V j = col h V i (z-j) := by
    rw [sub_eq_iff_eq_add,col_move,sub_add_cancel]
  rw [Hit,ht,g.marked hi,g.marked hi,sub_eq_iff_eq_add,← and_or_left,Touch,mirror,pivot]
  split
  · rfl
  rw [neg_eq_iff_eq_neg,neg_eq_iff_eq_neg (a:=z),show -(U j+(j:ZMod p))+j = -U j by abel,or_comm]

set_option maxHeartbeats 960000 in
lemma Board.switch (g : Board h V) (hz : PathPair J U) (hs : Short p J) :
    Switch J (height V) h (zigmark h V U) := by
  constructor
  · intro j hj x hx hx'
    obtain ⟨i,hi,z,rfl⟩ := g.all x
    obtain ⟨k,rfl,he⟩ := g.prev hi hx'
    exact pivot_ne hz hj k (((g.marked hi).mp hx).2.symm.trans he)
  intro x
  obtain ⟨i,hi,z,rfl⟩ := g.all x
  rw [unique_hit]
  · exact bit_le _
  · intro j hj ha hb
    have ht : col h V i z - height V j = col h V i (z-j) := by
      rw [sub_eq_iff_eq_add,col_move,sub_add_cancel]
    rw [ht,g.marked hi] at hb
    have he := hb.2.trans ((g.marked hi).mp ha).2.symm
    exact hs.nz hj (sub_eq_self.mp he)
  intro j hj k hk ha hb
  exact hz.separate j hj k hk _ ((g.hit hi).mp ha).2 ((g.hit hi).mp hb).2

end

section

variable {u t w F : A → ℤ} {f g : Net A}
variable {c : ℕ → A} {P : ℕ → A → Prop}
variable [Fact p.Prime] {s r z α β : ZMod p} {m₀ : ℕ}
variable {L : ZMod p → ℤ} {V W : ZMod p →+ A} {π : A →+ ZMod p}
variable {U : ℕ → ZMod p} {lo hi l b' : ℕ}

set_option maxHeartbeats 960000 in
lemma Board.rise (g : Board h V) (hj : (j:ZMod p) ≠ 0) (U : ℕ → ZMod p) (F : A → ℤ)
    (hf : UpLaw h (height V j) (zigmark h V U j) F) (x y : A) : F x = F y := by
  let L (i : ℕ) (z : ZMod p) := F (col h V i z)
  have hl (i : ℕ) (hi : i < p) (z : ZMod p) (hne : z ≠ pivot U i j)
      (ha : ¬ zigmark h V U j (col h V i z - h)) : L i z = L i (z+j) := by
    unfold L
    rw [← col_move]
    exact hf.1 _ (fun ht => hne ((g.marked hi).mp ht).2) ha
  have hlink (i : ℕ) (hi : i+1 < p) :
      L i (pivot U i j) = L (i+1) (pivot U i j) ∧
      L i (pivot U i j+j) = L (i+1) (pivot U i j+j) := by
    have ht := hf.2 _ ((g.marked (Nat.lt_of_succ_lt hi)).mpr
      (show i+1 < p ∧ pivot U i j = pivot U i j from ⟨hi,rfl⟩))
    rwa [col_succ,col_move,col_succ] at ht
  have hc (i : ℕ) (hi : i < p) (z) : L i z = L 0 0 := by
    induction i generalizing z with
    | zero =>
      apply one_gap (L:=L 0) hj (pivot U 0 j) _ z 0
      intro w hw
      exact hl 0 hi w hw fun hu => by obtain ⟨k,hk,_⟩ := g.prev hi hu;omega
    | succ i ih =>
      obtain ⟨h₁,h₂⟩ := hlink i hi
      have ih' := ih (Nat.lt_of_succ_lt hi)
      refine (one_gap (L:=L (i+1)) hj (pivot U (i+1) j) ?_ z
        (pivot U i j)).trans (h₁.symm.trans (ih' _))
      intro w hw
      by_cases h' : zigmark h V U j (col h V (i+1) w - h)
      · obtain ⟨k,hk,he⟩ := g.prev hi h'
        have he' := Nat.succ.inj hk
        subst k w
        exact h₁.symm.trans ((ih' _).trans ((ih' _).symm.trans h₂))
      exact hl _ hi w hw h'
  obtain ⟨i,hi,z,rfl⟩ := g.all x
  obtain ⟨k,hk,t,rfl⟩ := g.all y
  exact (hc i hi z).trans (hc k hk t).symm

end

section

variable {u t w F : A → ℤ} {f g : Net A}
variable {c : ℕ → A} {P : ℕ → A → Prop}
variable [Fact p.Prime] {s r z α β : ZMod p} {m₀ : ℕ}
variable {L : ZMod p → ℤ} {V W : ZMod p →+ A} {π : A →+ ZMod p}
variable {U : ℕ → ZMod p} {lo hi l b' : ℕ}

lemma mirror_neg (U : ℕ → ZMod p) (i j : ℕ) (L : ZMod p → ℤ)
    (h : L (pivot U i j) = L (pivot U i j+j)) :
    L (mirror i (U j)) = L (mirror i (U j+j)) := by
  unfold mirror
  unfold pivot at h
  split
  · rename_i ht
    rwa [if_pos ht] at h
  rename_i ht
  rw [ite_eq_right ht,show -(U j+(j:ZMod p))+j = -U j by abel] at h
  exact h.symm

lemma Board.rail (g : Board h V) (hf : SideLaw J (height V) h (zigmark h V U) F)
    (hi : i+1 < p) (hk : k=i ∨ k=i+1) :
    Joins J U (fun z => F (col h V k (mirror i z))) := by
  intro j hj
  apply mirror_neg U i j (fun w => F (col h V k w))
  have ht := hf.2 j hj (col h V i (pivot U i j)) ⟨i,hi,rfl⟩
  rw [col_move,col_succ,col_move] at ht
  rcases hk with rfl|rfl
  · exact ht.1
  exact ht.2

lemma Board.pass (g : Board h V) (hf : SideLaw J (height V) h (zigmark h V U) F)
    (hi : i < p) (z : ZMod p) (ht : i+1 < p → ¬ Used J U (mirror i z)) :
    F (col h V i z) = F (col h V (i+1) z) := by
  rw [← col_succ]
  apply hf.1
  apply no_hit
  intro j hj hx
  obtain ⟨h₁,h₂⟩ := (g.hit hi).mp hx
  exact ht h₁ ⟨j,hj,h₂⟩

lemma Board.whole (g : Board h V) (hf : SideLaw J (height V) h (zigmark h V U) F)
    (hi : i ≤ p) (hn : ¬ Both J U z) : F (col h V i z) = F (col h V 0 z) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    refine (g.pass hf hi z (fun _ => ?_)).symm.trans (ih (by omega))
    unfold mirror
    split
    · exact (not_or.mp hn).1
    exact (not_or.mp hn).2

set_option maxHeartbeats 960000 in
lemma Board.first (g : Board h V) (hf : SideLaw J (height V) h (zigmark h V U) F)
    (hz : PathPair J U) (hp : 2 < p) (ho : p % 2=1) (z : ZMod p) :
    F (col h V 0 z) = F (col h V 0 0) := by
  have hlast (x : ZMod p) : F (col h V (p-1) x) = F (col h V 0 (x+1)) := by
    have ht := g.pass hf (show p-1 < p by omega) x (fun _ => by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at ht
    rw [ht]
    simp [col,g.end_eq,add_comm]
  apply boundary (L:=fun w => F (col h V 0 w)) ho hz _ _ _ z
  · simpa only [mirror,Nat.zero_mod,ite_true] using
      g.rail hf (show 0+1 < p by omega) (Or.inl (rfl : 0=0))
  · have ht := g.rail hf (show p-2+1 < p by omega) (k:=p-1) (Or.inr (by omega))
    have hn : (p-2) % 2 ≠ 0 := by omega
    simpa only [mirror,ite_eq_right hn,hlast,neg_add_eq_sub] using ht
  intro x hx
  have he := g.whole hf (show p-1 ≤ p by omega) hx
  exact he.symm.trans (hlast x)

end

section

variable {u t w F : A → ℤ} {f g : Net A}
variable {c : ℕ → A} {P : ℕ → A → Prop}
variable [Fact p.Prime] {s r z α β : ZMod p} {m₀ : ℕ}
variable {L : ZMod p → ℤ} {V W : ZMod p →+ A} {π : A →+ ZMod p}
variable {U : ℕ → ZMod p} {lo hi l b' : ℕ}

lemma Board.middle (g : Board h V) (hf : SideLaw J (height V) h (zigmark h V U) F)
    (hz : PathPair J U) (hi : i+2 < p) (hm : Both J U z) :
    F (col h V (i+1) z) = F (col h V (i+1) 0) := by
  have h₁ := g.rail hf (show i+1 < p by omega) (k:=i+1) (Or.inr rfl)
  have h₂ := g.rail hf hi (k:=i+1) (Or.inl rfl)
  apply hz.join (fun w => F (col h V (i+1) w)) (by simp) _ _ z hm
  · by_cases he : i % 2=0
    · simpa only [mirror,ite_eq_left he] using h₁
    simpa only [mirror,ite_eq_left (by omega : (i+1) % 2=0)] using h₂
  by_cases he : i % 2=0
  · simpa only [mirror,ite_eq_right (by omega : (i+1) % 2≠0)] using h₂
  simpa only [mirror,ite_eq_right he] using h₁

set_option maxHeartbeats 960000 in
lemma Board.side (g : Board h V) (hz : PathPair J U) (hp : 2 < p) (ho : p % 2=1)
    (hj : J.Nonempty) (F : A → ℤ) (hf : SideLaw J (height V) h (zigmark h V U) F)
    (x y : A) : F x = F y := by
  have he := g.first hf hz hp ho
  obtain ⟨a,_,ha,ha'⟩ := hz.spare hj
  have hc (i : ℕ) (hi : i < p) (z) : F (col h V i z) = F (col h V 0 0) := by
    induction i generalizing z with
    | zero => exact he _
    | succ i ih =>
      by_cases hl : i+2 < p
      · by_cases hm : Both J U z
        · let w := mirror i a
          have h₁ : Both J U w := by unfold w mirror;split;exact ha;exact both_neg.mpr ha
          have h₂ : ¬ Used J U (mirror i w) := by
            unfold w mirror
            split <;> simpa using ha'
          exact (g.middle hf hz hl hm).trans ((g.middle hf hz hl h₁).symm.trans
            ((g.pass hf (by omega : i < p) w (fun _ => h₂)).symm.trans (ih (by omega) w)))
        exact (g.whole hf hi.le hm).trans (he _)
      have ht := g.pass hf hi z (fun _ => by omega)
      rw [show i+1+1 = p by omega] at ht
      rw [ht,show col h V p z = col h V 0 (z+1) by simp [col,g.end_eq,add_comm]]
      exact he _
  obtain ⟨i,hi,z,rfl⟩ := g.all x
  obtain ⟨k,hk,t,rfl⟩ := g.all y
  exact (hc i hi z).trans (hc k hk t).symm

lemma Board.block (g : Board h V) (hp : 2 < p) (ho : p % 2=1)
    (hs : Short p J) (hj : J.Nonempty) :
    Packed (strand h + ∑ j ∈ J, strand (height V j)) := by
  obtain ⟨U,hz⟩ := zig ho hs
  exact (g.switch hz hs).combine (fun _ hi => g.rise (hs.nz hi) U) (g.side hz hp ho hj)

end

section

variable {u t w F : A → ℤ} {f g : Net A}
variable {c : ℕ → A} {P : ℕ → A → Prop}
variable [Fact p.Prime] {s r z α β : ZMod p} {m₀ : ℕ}
variable {L : ZMod p → ℤ} {V W : ZMod p →+ A} {π : A →+ ZMod p}
open AddSubgroup

/- Elementary group and coset facts. -/
lemma lift_axis {n : ℕ} (h : n • a = 0) : ∃ V : ZMod n →+ A, V 1 = a := by
  let q : { f : ℤ →+ A // f n = 0 } :=
    ⟨zmultiplesHom A a,by simpa [zmultiplesHom_apply] using h⟩
  exact ⟨ZMod.lift n q,by simpa [q,zmultiplesHom_apply] using ZMod.lift_coe n q 1⟩

lemma axis_val (V : ZMod p →+ A) (z : ZMod p) : V z = z.val • V 1 := by
  rw [← map_nsmul,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]

lemma axis_nat {n : ℕ} (V : ZMod n →+ A) (j : ℕ) : V j = j • V 1 := by
  rw [← map_nsmul,nsmul_eq_mul,mul_one]

lemma axis_prod (V : ZMod p →+ A) (x y : ZMod p) : V (x*y) = x.val • V y := by
  rw [← map_nsmul,nsmul_eq_mul,ZMod.natCast_zmod_val]

lemma axis_inj (h : V 1 ≠ 0) : Injective V := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  by_contra hn
  exact h (by rw [← inv_mul_cancel₀ hn,axis_prod,hz,smul_zero])

lemma axis_in (V : ZMod p →+ A) (z : ZMod p) : V z ∈ zmultiples (V 1) := by
  rw [axis_val V z]
  exact nsmul_mem (mem_zmultiples _) _

lemma on_axis (V : ZMod p →+ A) (h : x ∈ zmultiples (V 1)) : ∃ z, V z = x := by
  obtain ⟨i,rfl⟩ := mem_zmultiples_iff.mp h
  exact ⟨(i:ZMod p),by rw [← map_zsmul,zsmul_eq_mul,mul_one]⟩

lemma axis_same (V : ZMod p →+ A) (hz : z ≠ 0) :
    zmultiples (V z) = zmultiples (V 1) := by
  refine le_antisymm (zmultiples_le.mpr (axis_in V z)) (zmultiples_le.mpr ?_)
  rw [← inv_mul_cancel₀ hz,axis_prod]
  exact nsmul_mem (mem_zmultiples _) _

lemma short_line (hx : p • x = 0) (hy : y ≠ 0) (h : y ∈ zmultiples x) :
    zmultiples y = zmultiples x := by
  obtain ⟨V,hv⟩ := lift_axis hx
  rw [← hv] at h
  obtain ⟨z,rfl⟩ := on_axis V h
  rw [← hv]
  exact axis_same V (fun he => hy (by rw [he,map_zero]))

lemma short_symm (hx : p • x = 0) (hy : y ≠ 0) (h : x ∉ zmultiples y) :
    y ∉ zmultiples x := by
  intro hh
  apply h
  rw [short_line hx hy hh]
  exact mem_zmultiples _

end

section

variable {u t w F : A → ℤ} {f g : Net A}
variable {c : ℕ → A} {P : ℕ → A → Prop}
variable [Fact p.Prime] {s r z α β : ZMod p} {m₀ : ℕ}
variable {L : ZMod p → ℤ} {V W : ZMod p →+ A} {π : A →+ ZMod p}
open AddSubgroup

lemma order_sq (ha : Fintype.card A = p^2) (h₀ : p • h ≠ 0) : addOrderOf h = p^2 := by
  have hd : addOrderOf h ∣ p^2 := ha ▸ (addOrderOf_dvd_card (x:=h))
  obtain ⟨i,hi,he⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp hd
  have hn : ¬ addOrderOf h ∣ p := mt addOrderOf_dvd_iff_nsmul_eq_zero.mp h₀
  interval_cases i
  · simp [he] at hn
  · simp [he] at hn
  exact he

set_option maxHeartbeats 960000 in
lemma cyclic_all (ha : Fintype.card A = p^2) (h₀ : p • h ≠ 0) (x : A) :
    ∃ i : ℕ, i • h = x := by
  have hd := order_sq ha h₀
  obtain ⟨T,ht⟩ := lift_axis (show p^2 • h = 0 from
    addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq hd))
  have hin : Injective T := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    have he := axis_nat T z.val
    rw [ZMod.natCast_zmod_val,hz,ht] at he
    have ht' := addOrderOf_dvd_iff_nsmul_eq_zero.mpr he.symm
    rw [hd] at ht'
    exact (ZMod.natCast_zmod_val z).symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr ht')
  have hbij := (Fintype.bijective_iff_injective_and_card T).mpr
    ⟨hin,by rw [ZMod.card,ha]⟩
  obtain ⟨z,rfl⟩ := hbij.surjective x
  exact ⟨z.val,by rw [← ht,← axis_nat,ZMod.natCast_zmod_val]⟩

lemma small_in (ha : Fintype.card A = p^2) (h₀ : p • h ≠ 0) (hx : p • x = 0) :
    x ∈ zmultiples (p • h) := by
  obtain ⟨n,rfl⟩ := cyclic_all ha h₀ x
  rw [← mul_smul] at hx
  have he := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hx
  rw [order_sq ha h₀,pow_two,Nat.mul_dvd_mul_iff_left (Fact.out : p.Prime).pos] at he
  obtain ⟨i,rfl⟩ := he
  rw [mul_comm,mul_smul]
  exact nsmul_mem (mem_zmultiples _) _

set_option maxHeartbeats 960000 in
lemma long_cycle (ha : Fintype.card A = p^2) (h₀ : p • h ≠ 0) : Packed (strand h) := by
  have hw (x : A) : 0 ≤ (1 : A → ℤ) x := zero_le_one
  apply Round.pack
  refine ⟨step_nn _ hw,step_sym _ _,?_,?_⟩
  · intro x
    rw [strand,row_step,bump,Pi.one_apply,Pi.one_apply];decide
  intro F hf x y
  have he (i : ℕ) : F 0 = F (i • h) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [succ_nsmul]
      exact ih.trans (hf (step_pos _ hw (x:=i • h) zero_lt_one))
  obtain ⟨i,rfl⟩ := cyclic_all ha h₀ x
  obtain ⟨j,rfl⟩ := cyclic_all ha h₀ y
  exact (he i).symm.trans (he j)

end

section

variable {u t w F : A → ℤ} {f g : Net A}
variable {c : ℕ → A} {P : ℕ → A → Prop}
variable [Fact p.Prime] {s r z α β : ZMod p} {m₀ : ℕ}
variable {L : ZMod p → ℤ} {V W : ZMod p →+ A} {π : A →+ ZMod p}
open AddSubgroup

set_option maxHeartbeats 960000 in
lemma board_of_long (ha : Fintype.card A = p^2) (h₀ : p • h ≠ 0) :
    ∃ V : ZMod p →+ A, Board h V := by
  have ht : p • (p • h) = 0 := by
    rw [← mul_smul,← pow_two,← addOrderOf_dvd_iff_nsmul_eq_zero,order_sq ha h₀]
  obtain ⟨V,hV⟩ := lift_axis ht
  have hall (x : A) : ∃ i < p, ∃ z, col h V i z = x := by
    obtain ⟨n,rfl⟩ := cyclic_all ha h₀ x
    refine ⟨n % p,Nat.mod_lt n (Fact.out : p.Prime).pos,((n/p:ℕ):ZMod p),?_⟩
    rw [col,axis_nat,hV,← mul_smul,mul_comm (n/p),← add_smul,Nat.mod_add_div]
  let f : Fin p × ZMod p → A := fun u => col h V u.1.val u.2
  have hbij : Bijective f := by
    apply (Fintype.bijective_iff_surjective_and_card _).mpr
    refine ⟨?_,by rw [Fintype.card_prod,Fintype.card_fin,ZMod.card,ha,pow_two]⟩
    intro x
    obtain ⟨i,hi,z,hz⟩ := hall x
    exact ⟨(⟨i,hi⟩,z),hz⟩
  refine ⟨V,hV.symm,hall,?_⟩
  intro i j hi hj z w he
  have h₁ := hbij.injective (a₁:=(⟨i,hi⟩,z)) (a₂:=(⟨j,hj⟩,w)) he
  exact ⟨congrArg (fun u => u.1.val) h₁,congrArg Prod.snd h₁⟩

set_option maxHeartbeats 960000 in
lemma independent (ha : Fintype.card A = p^2) (hv : V 1 ≠ 0) (hw : W 1 ∉ zmultiples (V 1)) :
    ∀ x, ∃ i z, node W V i z = x := by
  have hin : Injective (W.coprod V) := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨i,z⟩ he
    change W i + V z = 0 at he
    have hi : i = 0 := by
      by_contra hn
      have hu : W i ∈ zmultiples (V 1) := by
        rw [eq_neg_of_add_eq_zero_left he]
        exact neg_mem (axis_in V z)
      have hs := zmultiples_le.mpr hu
      rw [axis_same W hn] at hs
      exact hw (hs (mem_zmultiples _))
    subst i
    rw [map_zero,zero_add] at he
    exact Prod.ext rfl (axis_inj hv (he.trans (map_zero V).symm))
  have hbij := (Fintype.bijective_iff_injective_and_card (W.coprod V)).mpr
    ⟨hin,by rw [Fintype.card_prod,ZMod.card,ha,pow_two]⟩
  intro x
  obtain ⟨⟨i,z⟩,he⟩ := hbij.surjective x
  exact ⟨i,z,he⟩

lemma tilted (ha : Fintype.card A = p^2) (hv : V 1 ≠ 0) (hw : W 1 ∉ zmultiples (V 1)) :
    ∃ π, Plane (W - V) V π := by
  apply make_plane _ ha
  intro x
  obtain ⟨i,z,rfl⟩ := independent ha hv hw x
  exact ⟨i,i+z,by simp only [node,AddMonoidHom.sub_apply,map_add];abel⟩

end

section

variable {u t w F : A → ℤ} {f g : Net A}
variable {c : ℕ → A} {P : ℕ → A → Prop}
variable [Fact p.Prime] {s r z α β : ZMod p} {m₀ : ℕ}
variable {L : ZMod p → ℤ} {V W : ZMod p →+ A} {π : A →+ ZMod p}
open AddSubgroup

def Oriented (S : Finset A) : Prop := ∀ a ∈ S, -a ∉ S
def Small (p : ℕ) (S : Finset A) : Prop := ∀ a ∈ S, p • a = 0
def fabric (S : Finset A) := ∑ a ∈ S, strand a

lemma Oriented.nz (h : Oriented S) (ha : a ∈ S) : a ≠ 0 := by
  intro ht
  subst a
  exact h _ ha (by simpa using ha)

lemma Oriented.sub (h : Oriented S) (he : T ⊆ S) : Oriented T :=
  fun _ ha hh => h _ (he ha) (he hh)

lemma Small.sub (h : Small p S) (he : T ⊆ S) : Small p T := fun _ ha => h _ (he ha)

lemma fabric_split (ha : a ∈ S) : fabric S = strand a + fabric (S.erase a) := by
  rw [fabric,fabric,add_sum_erase _ _ ha]

lemma signed_height (ho : p % 2=1) (ha : a ≠ 0) (hh : a ∈ zmultiples (V 1)) :
    ∃ j : ℕ, (0 < j ∧ 2*j < p) ∧ (height V j = a ∨ height V j = -a) := by
  obtain ⟨z,rfl⟩ := on_axis V hh
  obtain ⟨j,hj⟩ := choose_short ho (show z ≠ 0 from fun he => ha (by rw [he,map_zero]))
  rcases hj with ⟨hj,he⟩|⟨hj,he⟩
  · exact ⟨j,hj,Or.inl (congrArg V he)⟩
  exact ⟨j,hj,Or.inr ((congrArg V he).trans (map_neg _ _))⟩

lemma signed_strand (ha : x = a ∨ x = -a) : strand x = strand a := by
  rcases ha with rfl|rfl
  · rfl
  exact strand_neg _

set_option maxHeartbeats 960000 in
lemma as_heights (ho : p % 2=1) (hs : Oriented S) (he : S.Nonempty)
    (hV : ∀ x ∈ S, x ∈ zmultiples (V 1)) :
    ∃ J, Short p J ∧ J.Nonempty ∧ fabric S = ∑ j ∈ J, strand (height V j) := by
  have hu (a) (ha : a ∈ S) := signed_height ho (hs.nz ha) (hV a ha)
  choose! f hf heq using hu
  have hi : Set.InjOn f ↑S := by
    intro x hx y hy hh
    have ht := heq x hx
    rw [hh] at ht
    rcases ht with h₁|h₁ <;> rcases heq y hy with h₂|h₂
    · exact h₁.symm.trans h₂
    · exact (hs _ hy ((h₁.symm.trans h₂) ▸ hx)).elim
    · exact (hs _ hx ((h₂.symm.trans h₁) ▸ hy)).elim
    exact neg_injective (h₁.symm.trans h₂)
  refine ⟨S.image f,?_,he.image _,?_⟩
  · intro j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    exact hf _ hx
  rw [sum_image hi,fabric]
  exact sum_congr rfl fun a ha => (signed_strand (heq a ha)).symm

end

section

variable {u t w F : A → ℤ} {f g : Net A}
variable {c : ℕ → A} {P : ℕ → A → Prop}
variable [Fact p.Prime] {s r z α β : ZMod p} {m₀ : ℕ}
variable {L : ZMod p → ℤ} {V W : ZMod p →+ A} {π : A →+ ZMod p}
open AddSubgroup

lemma along (ha : Fintype.card A = p^2) (hp : 2 < p) (ho : p % 2=1)
    (hs : Oriented S) (he : S.Nonempty) (hh : p • h = 0) (hd : p • d = 0)
    (hd' : d ≠ 0) (hind : h ∉ zmultiples d) (hl : ∀ x ∈ S, x ∈ zmultiples d) :
    Packed (strand h + fabric S) := by
  obtain ⟨V,hv⟩ := lift_axis hd
  obtain ⟨W,hw⟩ := lift_axis hh
  have hm : W 1 ∉ zmultiples (V 1) := by rwa [hw,hv]
  have hv' : V 1 ≠ 0 := hv ▸ hd'
  obtain ⟨π,g⟩ := tilted ha hv' hm
  obtain ⟨J,hj,hj',he⟩ := as_heights (V:=V) ho hs he (by rwa [hv])
  have he' : node (W-V) V 1 1 = h := by rw [node,AddMonoidHom.sub_apply,sub_add_cancel,hw]
  rw [he,← he']
  exact g.block hp ho hj hj'

set_option maxHeartbeats 960000 in
lemma cyclic_pack (ha : Fintype.card A = p^2) (hp : 2 < p) (ho : p % 2=1)
    (hs : Oriented S) (hh : h ∈ S) (hl : p • h ≠ 0) :
    Packed (fabric S) := by
  let T := S.erase h
  let D := T.filter (fun x => p • x = 0)
  have hd : Packed (strand h + fabric D) := by
    by_cases h₀ : D.Nonempty
    · obtain ⟨V,hV⟩ := board_of_long ha hl
      have hin : D ⊆ S := (filter_subset _ _).trans (erase_subset _ _)
      have hm (x) (hx : x ∈ D) : x ∈ zmultiples (V 1) := by
        rw [← hV.end_eq]
        exact small_in ha hl (mem_filter.mp hx).2
      obtain ⟨J,hj,hj',he⟩ := as_heights ho (hs.sub hin) h₀ hm
      rw [he]
      exact hV.block hp ho hj hj'
    rw [not_nonempty_iff_eq_empty.mp h₀,fabric,sum_empty,add_zero]
    exact long_cycle ha hl
  have he : fabric T = fabric D + ∑ x ∈ T.filter (fun x => p • x ≠ 0), strand x :=
    (sum_filter_add_sum_filter_not T (fun x => p • x = 0) strand).symm
  rw [fabric_split hh,he,← add_assoc]
  exact hd.add (pack_sum fun _ hx => long_cycle ha (mem_filter.mp hx).2)

end

section

variable {u t w F : A → ℤ} {f g : Net A}
variable {c : ℕ → A} {P : ℕ → A → Prop}
variable [Fact p.Prime] {s r z α β : ZMod p} {m₀ : ℕ}
variable {L : ZMod p → ℤ} {V W : ZMod p →+ A} {π : A →+ ZMod p}
open AddSubgroup

def resize (V : ZMod p →+ A) (u : ZMod p) : ZMod p →+ A where
  toFun z := V (z*u)
  map_zero' := by simp
  map_add' := by simp [add_mul]

set_option maxHeartbeats 960000 in
lemma Plane.adjust_axes (ha : Fintype.card A = p^2) (hp : 2 < p) (ho : p % 2=1)
    (hv : V 1 ≠ 0) (hw : W 1 ∉ zmultiples (V 1))
    (hα : α ≠ 0) (hα' : α ≠ 1) (hβ : β ≠ 0) :
    Packed (strand (node W V α β) + (strand (W 1) + strand (V 1))) := by
  let u := β/(1-α)
  have hn : 1-α ≠ 0 := sub_ne_zero.mpr hα'.symm
  have hu : u ≠ 0 := div_ne_zero hβ hn
  let D := resize V u
  have hd : D 1 = V u := by simp [D,resize]
  have hd' : D 1 ≠ 0 := by
    rw [hd]
    exact fun he => hu (axis_inj hv (he.trans (map_zero V).symm))
  have hs : zmultiples (D 1) = zmultiples (V 1) := by rw [hd,axis_same V hu]
  obtain ⟨π,g⟩ := tilted (V:=D) (W:=W) ha hd' (by rwa [hs])
  have h₁ : node (W-D) D 1 1 = W 1 := by simp [node]
  have h₂ : node (W-D) D α 1 = node W V α β := by
    have hm : β = u - α*u := by rw [← one_sub_mul];exact (mul_div_cancel₀ β hn).symm
    rw [node,node,AddMonoidHom.sub_apply,hd]
    change W α - V (α*u) + V u = _
    rw [hm,map_sub]
    abel
  obtain ⟨j,hj,he⟩ := signed_height (V:=D) ho hv (by rw [hs];exact mem_zmultiples _)
  have hshort : Short p {j} := fun i hi => (mem_singleton.mp hi).symm ▸ hj
  simpa only [h₁,h₂,signed_strand he] using g.three hp ho hshort hα hα'

set_option maxHeartbeats 960000 in
lemma triple (ha : Fintype.card A = p^2) (hp : 2 < p) (ho : p % 2=1)
    (hb : p • b = 0) (hd : p • d = 0) (hd' : d ≠ 0)
    (h₁ : b ∉ zmultiples d) (h₂ : a ∉ zmultiples d) (h₃ : a ∉ zmultiples b) :
    Packed (strand a + (strand b + strand d)) := by
  obtain ⟨W,hw⟩ := lift_axis hb
  obtain ⟨V,hv⟩ := lift_axis hd
  subst b d
  obtain ⟨i,z,rfl⟩ := independent ha hd' h₁ a
  have hi : i ≠ 0 := by
    rintro rfl
    apply h₂
    rw [node,map_zero,zero_add]
    exact axis_in _ _
  have hz : z ≠ 0 := by
    rintro rfl
    apply h₃
    rw [node,map_zero,add_zero]
    exact axis_in _ _
  by_cases h : i = 1
  · subst i
    have hn : (-1:ZMod p) ≠ 1 := by
      intro hh
      exact two_ne hp (by calc
        (2:ZMod p) = 1+1 := by norm_num
        _ = -1+1 := congrArg (· + 1) hh.symm
        _ = 0 := neg_add_cancel 1)
    have he : node W V (-1) (-z) = -node W V 1 z := by simp only [node,map_neg];abel
    simpa only [he,strand_neg] using Plane.adjust_axes ha hp ho hd' h₁
      (neg_ne_zero.mpr one_ne_zero) hn (neg_ne_zero.mpr hz)
  exact Plane.adjust_axes ha hp ho hd' h₁ hi h hz

end

section

variable {u t w F : A → ℤ} {f g : Net A}
variable {c : ℕ → A} {P : ℕ → A → Prop}
variable [Fact p.Prime] {s r z α β : ZMod p} {m₀ : ℕ}
variable {L : ZMod p → ℤ} {V W : ZMod p →+ A} {π : A →+ ZMod p}
open AddSubgroup

def Wide (S : Finset A) : Prop := ∃ a ∈ S, ∃ b ∈ S, a ∉ zmultiples b

lemma two_spokes (ha : Fintype.card A = p^2) (hp : 2 < p) (ho : p % 2=1)
    (hs : Oriented S) (ht : Small p S) (ha' : a ∈ S) (hb : b ∈ S) (hab : a ∉ zmultiples b) :
    Packed (strand a + strand b) := by
  have he : Oriented {b} := hs.sub (singleton_subset_iff.mpr hb)
  simpa only [fabric,sum_singleton] using along ha hp ho he (singleton_nonempty b)
    (ht a ha') (ht b hb) (hs.nz hb) hab (by simp [mem_zmultiples])

set_option maxHeartbeats 960000 in
lemma plane_pack (ha : Fintype.card A = p^2) (hp : 2 < p) (ho : p % 2=1)
    (hs : Oriented S) (ht : Small p S) (hw : Wide S) : Packed (fabric S) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨a,ha',b,hb,hab⟩ := hw
    have hne : a ≠ b := fun he => hab (he.symm ▸ mem_zmultiples b)
    have hb' := mem_erase_of_ne_of_mem hne.symm hb
    have peel (d : A) (hd : d ∈ S.erase a) (had : a ∉ zmultiples d)
        (hw : Wide ((S.erase a).erase d)) : Packed (fabric S) := by
      have hu := (erase_subset d (S.erase a)).trans (erase_subset _ _)
      have hv := ih _ ((erase_ssubset hd).trans (erase_ssubset ha')) (hs.sub hu) (ht.sub hu) hw
      rw [fabric_split ha',fabric_split hd,← add_assoc]
      exact (two_spokes ha hp ho hs ht ha' (mem_erase.mp hd).2 had).add hv
    let D := (S.erase a).erase b
    by_cases hwide : Wide D
    · exact peel b hb' hab hwide
    by_cases hline : ∀ x ∈ S.erase a, x ∈ zmultiples b
    · rw [fabric_split ha']
      exact along ha hp ho (hs.sub (erase_subset _ _)) ⟨_,hb'⟩
        (ht _ ha') (ht _ hb) (hs.nz hb) hab hline
    push Not at hline
    obtain ⟨d,hd,hdb⟩ := hline
    have hdb' : d ≠ b := fun he => hdb (he.symm ▸ mem_zmultiples b)
    have hd' : d ∈ D := mem_erase_of_ne_of_mem hdb' hd
    have hd₀ := (mem_erase.mp hd).2
    have hd₁ := hs.nz hd₀
    have hbd := short_symm (ht _ hd₀) (hs.nz hb) hdb
    have hall (x : A) (hx : x ∈ D) : x ∈ zmultiples d :=
      by_contra fun hn => hwide ⟨x,hx,d,hd',hn⟩
    by_cases had : a ∈ zmultiples d
    · rw [fabric_split hb]
      refine along ha hp ho (hs.sub (erase_subset _ _)) ⟨_,mem_erase_of_ne_of_mem hne ha'⟩
        (ht _ hb) (ht _ hd₀) hd₁ hbd ?_
      intro y hy
      by_cases he : y = a
      · rwa [he]
      exact hall y (mem_erase_of_ne_of_mem (mem_erase.mp hy).1
        (mem_erase_of_ne_of_mem he (mem_erase.mp hy).2))
    by_cases he : D = {d}
    · change (S.erase a).erase b = {d} at he
      rw [fabric_split ha',fabric_split hb',he,fabric,sum_singleton]
      exact triple ha hp ho (ht _ hb) (ht _ hd₀) hd₁ hbd had hab
    have hex : ∃ x ∈ D, x ≠ d := by
      by_contra! hn
      exact he (eq_singleton_iff_unique_mem.mpr ⟨hd',hn⟩)
    obtain ⟨x,hx,hxd⟩ := hex
    have hx' := (mem_erase.mp hx).2
    have hx₀ := hs.nz (mem_erase.mp hx').2
    apply peel d hd had
    exact ⟨b,mem_erase_of_ne_of_mem hdb'.symm hb',x,mem_erase_of_ne_of_mem hxd hx',
      by rw [short_line (ht _ hd₀) hx₀ (hall _ hx)];exact hbd⟩

end

section

variable {u t w F : A → ℤ} {f g : Net A}
variable {c : ℕ → A} {P : ℕ → A → Prop}
variable [Fact p.Prime] {s r z α β : ZMod p} {m₀ : ℕ}
variable {L : ZMod p → ℤ} {V W : ZMod p →+ A} {π : A →+ ZMod p}
open AddSubgroup

structure Valid (S : Finset A) (k : ℕ) : Prop where
  pos : 1 ≤ k
  nz : (0:A) ∉ S
  symm : ∀ x ∈ S, -x ∈ S
  size : S.card = 2*k
  generates : AddSubgroup.closure (S:Set A) = ⊤

def cay (S : Finset A) := SimpleGraph.addCayley (S : Set A)

lemma Valid.adj (hs : Valid S k) (x y : A) : (cay S).Adj x y ↔ y-x ∈ S := by
  rw [cay,SimpleGraph.addCayley_adj]
  simp only [mem_coe,← sub_eq_neg_add]
  constructor
  · rintro ⟨_,h|h⟩
    · exact h
    simpa using hs.symm _ h
  exact fun h => ⟨fun he => hs.nz (by simpa [he] using h),Or.inl h⟩

lemma Valid.rows (hs : Valid S k) (x : A) : row (adjNet (cay S)) x = 2*(k:ℤ) := by
  have he : (cay S).neighborSet x = (fun a => a+x) '' (S:Set A) := by
    ext y
    rw [mem_neighborSet,hs.adj,Set.mem_image]
    constructor
    · exact fun h => ⟨_,h,sub_add_cancel y x⟩
    rintro ⟨a,ha,rfl⟩
    rwa [add_sub_cancel_right]
  rw [row_card,he,Set.ncard_image_of_injective _ (fun _ _ he => add_right_cancel he),
    Set.ncard_coe_finset,hs.size,Nat.cast_mul,Nat.cast_ofNat]

set_option maxHeartbeats 960000 in
lemma Valid.one (hs : Valid S k) (hk : k = 1) : Packed (adjNet (cay S)) := by
  apply Round.pack
  refine ⟨fun _ _ => bit_nn _,fun x y => congrArg bit (propext (adj_comm _ _ _)),?_,?_⟩
  · intro x
    simp [hs.rows,hk]
  intro F hf x y
  have he (a : A) (ha : a ∈ AddSubgroup.closure (S:Set A)) : ∀ w, F w = F (w+a) := by
    induction ha using AddSubgroup.closure_induction with
    | mem a ha =>
      intro w
      exact hf (bit_pos.mpr ((hs.adj _ _).mpr (by simpa using ha)))
    | zero => simp
    | add a b _ _ ha hb =>
      intro w
      rw [← add_assoc]
      exact (ha w).trans (hb _)
    | neg a _ ha =>
      intro w
      simpa using (ha (w + -a)).symm
  simpa using he (y-x) (by rw [hs.generates]; exact mem_top _) x

lemma no_involution (ha : Fintype.card A = p^2) (ho : p % 2=1) (hx : x ≠ 0) : x ≠ -x := by
  intro he
  have hd : addOrderOf x ∣ 2 := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero,two_smul]
    exact add_eq_zero_iff_eq_neg.mpr he
  have ht : addOrderOf x ∣ p^2 := ha ▸ (addOrderOf_dvd_card (x:=x))
  have hc := (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr ho)).pow_right 2
  have h₁ := Nat.dvd_gcd hd ht
  rw [hc.gcd_eq_one,addOrderOf_dvd_iff_nsmul_eq_zero,one_smul] at h₁
  exact hx h₁

set_option maxHeartbeats 960000 in
lemma Valid.select (hs : Valid S k) (ha : Fintype.card A = p^2) (ho : p % 2=1) :
    ∃ T ⊆ S, Oriented T ∧ (∀ x ∈ S, x ∈ T ∨ -x ∈ T) := by
  let e := Fintype.equivFin A
  let T := S.filter fun x => e x < e (-x)
  refine ⟨T,filter_subset _ _,?_,?_⟩
  · intro x hx hh
    have h₁ := (mem_filter.mp hx).2
    have h₂ := (mem_filter.mp hh).2
    rw [neg_neg] at h₂
    exact (not_lt_of_ge h₁.le) h₂
  intro x hx
  have hn : x ≠ 0 := ne_of_mem_of_not_mem hx hs.nz
  rcases lt_or_gt_of_ne (e.injective.ne (no_involution ha ho hn)) with h|h
  · exact Or.inl (mem_filter.mpr ⟨hx,h⟩)
  exact Or.inr (mem_filter.mpr ⟨hs.symm _ hx,by rwa [neg_neg]⟩)

end

section

variable {u t w F : A → ℤ} {f g : Net A}
variable {c : ℕ → A} {P : ℕ → A → Prop}
variable [Fact p.Prime] {s r z α β : ZMod p} {m₀ : ℕ}
variable {L : ZMod p → ℤ} {V W : ZMod p →+ A} {π : A →+ ZMod p}
open AddSubgroup

set_option maxHeartbeats 960000 in
lemma Valid.directions (hs : Valid S k) (hT : T ⊆ S) (ht : Oriented T)
    (he : ∀ x ∈ S, x ∈ T ∨ -x ∈ T) : adjNet (cay S) = fabric T := by
  have hc (a : A) : bit (a ∈ S) = bit (a ∈ T) + bit (-a ∈ T) := by
    by_cases ha : a ∈ S
    · rw [bit_yes ha]
      rcases he _ ha with hu|hu
      · rw [bit_yes hu,bit_no (ht _ hu),add_zero]
      rw [bit_no (fun hm => ht a hm hu),bit_yes hu,zero_add]
    have hn : -a ∉ T := fun h => ha (by simpa using hs.symm _ (hT h))
    rw [bit_no ha,bit_no (mt (fun h => hT h) ha),bit_no hn,add_zero]
  funext x y
  rw [adjNet,hs.adj,hc,neg_sub,fabric,net_apply]
  have hsub (x y a : A) : x+a=y ↔ a=y-x := eq_sub_iff_add_eq'.symm
  simp only [strand,step,Pi.one_apply,sum_add_distrib,hsub,
    sum_ite_eq',bit]
  split_ifs <;> rfl

set_option maxHeartbeats 960000 in
lemma Valid.wide (hs : Valid S k) (ha : Fintype.card A = p^2) (ht : Small p T)
    (he : ∀ x ∈ S, x ∈ T ∨ -x ∈ T) : Wide T := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by rw [hs.size]; have := hs.pos;omega)
  obtain ⟨b,hb⟩ : T.Nonempty := (he _ hx).elim (fun h => ⟨x,h⟩) (fun h => ⟨-x,h⟩)
  by_contra hn
  have ht' (a) (h : a ∈ T) : a ∈ zmultiples b :=
    by_contra fun h' => hn ⟨a,h,b,hb,h'⟩
  have hl : AddSubgroup.closure (S : Set A) ≤ zmultiples b := by
    apply (AddSubgroup.closure_le _).mpr
    intro a ha
    rcases he a ha with i|i
    · exact ht' _ i
    exact ((zmultiples b).neg_mem_iff).mp (ht' _ i)
  rw [hs.generates] at hl
  obtain ⟨V,hv⟩ := lift_axis (ht b hb)
  have hsur : Surjective V := fun y => on_axis V (by rw [hv];exact hl (mem_top y))
  have := Fintype.card_le_of_surjective _ hsur
  rw [ha,ZMod.card,pow_two] at this
  have := (Fact.out : p.Prime).two_le
  nlinarith

set_option maxHeartbeats 960000 in
theorem solve [DecidableEq A] (hs : Valid S k) (hp : p.Prime) (ha : Fintype.card A = p^2) :
    Tours (cay S) k := by
  letI : Fact p.Prime := ⟨hp⟩
  apply tours _ _ hs.rows
  rcases hp.eq_two_or_odd with h|ho
  · apply hs.one
    have hlt := card_lt_univ_of_notMem hs.nz
    rw [hs.size,ha,h] at hlt
    have := hs.pos
    omega
  have hp' : 2 < p := by have := hp.two_le;omega
  obtain ⟨T,hT,ht,he⟩ := hs.select ha ho
  rw [hs.directions hT ht he]
  by_cases h : Small p T
  · exact plane_pack ha hp' ho ht h (hs.wide ha h he)
  unfold Small at h
  push Not at h
  obtain ⟨a,h₁,h₂⟩ := h
  exact cyclic_pack ha hp' ho ht h₁ h₂

end

end
end CaySq

theorem Conjectures.AbelianCayleyHamilton.PrimeSquaredOrder : (by
  let HasHamiltonDecomp : ∀ {V : Type} [DecidableEq V], (SimpleGraph V → ℕ → Prop) :=
    fun {V} _ G k =>
      ∃ (u : Fin k → V) (c : ∀ i, G.Walk (u i) (u i)),
        (∀ i, (c i).IsHamiltonianCycle) ∧
        (∀ i j, (i ≠ j → ∀ e ∈ (c i).edges, e ∉ (c j).edges)) ∧
        (∀ e ∈ G.edgeSet, ∃ i, e ∈ (c i).edges)
  let IsValidCayleyGen : ∀ {A : Type} [AddCommGroup A], (Finset A → ℕ → Prop) :=
    fun {A} _ S k =>
      1 ≤ k ∧ (0 : A) ∉ S ∧ (∀ s ∈ S, -s ∈ S) ∧ S.card = 2 * k ∧
      AddSubgroup.closure (S : Set A) = ⊤
  exact ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : Finset A) (k : ℕ),
    (∃ p : ℕ, Nat.Prime p ∧ Fintype.card A = p ^ 2) →
    IsValidCayleyGen S k →
    HasHamiltonDecomp (SimpleGraph.addCayley (S : Set A)) k) := by
  intro HasHamiltonDecomp IsValidCayleyGen A _ _ _ S k ha hs
  obtain ⟨p,hp,he⟩ := ha
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hs
  exact CaySq.solve (S:=S) (k:=k) ⟨h₁,h₂,h₃,h₄,h₅⟩ hp he
