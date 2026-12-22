import Mathlib

open Finset

/-!
A geometric obstruction to erasure-robust phaseless measurements.
We first use two perturbation lemmas and a balancing lemma. A minimal
subdomain then gives a connected incidence graph. Two extreme sides
at a point lead to an obstruction by counting, and a final crossing
argument rules out an internal edge in that graph.
-/
namespace TwoFamilies

abbrev Block := Finset ℕ
abbrev Family := Finset Block
abbrev Signal := ℕ → ℝ

def read (D U : Block) (w : Signal) := ∑ x ∈ D, if x ∈ U then -w x else w x

def Good (D : Block) (w : Signal) :=
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card

def Robust (D : Block) (H : Family) :=
  ∀ E ∈ H, ∀ w v : Signal, Good D w → Good D v →
    (∀ U ∈ H.erase E, read D U w ^ 2 = read D U v ^ 2) → ∀ i ∈ D, w i = v i

structure Part (D : Block) (P : Family) : Prop where
  many : 3 ≤ P.card
  cells : ∅ ∉ P
  unique : ∀ x ∈ D, ∃! U, U ∈ P ∧ x ∈ U

structure Setup (D : Block) (H P Q : Family) : Prop where
  big : 16 < D.card
  budget : H.card ≤ D.card + 4
  dom : H ⊆ D.powerset
  safe : Robust D H
  left : P ⊆ H
  right : Q ⊆ H
  sep : Disjoint P Q
  p : Part D P
  q : Part D Q

variable {D U V : Block} {H P Q : Family} {x y z : ℕ}

lemma Part.eq (a : Part D P) (hx : x ∈ D) (hu : U ∈ P) (hv : V ∈ P)
    (u : x ∈ U) (v : x ∈ V) : U = V :=
  (a.unique x hx).unique ⟨hu,u⟩ ⟨hv,v⟩

lemma Part.witness (a : Part D P) (hu : U ∈ P) : U.Nonempty := by
  apply nonempty_iff_ne_empty.mpr
  rintro rfl
  exact a.cells hu

lemma read_add (D U : Block) (w v : Signal) :
    read D U (w+v) = read D U w + read D U v := by
  unfold read
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Pi.add_apply]
  split <;> ring

lemma read_sub (D U : Block) (w v : Signal) :
    read D U (w-v) = read D U w - read D U v := by
  unfold read
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Pi.sub_apply]
  split <;> ring

def unitAt (i : ℕ) (t : ℝ) : Signal := fun j => if j = i then t else 0

lemma pulse (hx : x ∈ D) (U : Block) (c : ℝ) :
    read D U (unitAt x c) = if x ∈ U then -c else c := by
  unfold read
  rw [sum_eq_single_of_mem x hx]
  · simp [unitAt]
  · intro j _ ne
    simp [unitAt,ne]

lemma lift3 (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Good D (unitAt x a + unitAt y b + unitAt z c) := by
  have pos (i : ℕ) (t : ℝ) (ht : 0 < t) (j : ℕ) : 0 ≤ unitAt i t j :=
    ite_nonneg ht.le le_rfl
  refine ⟨fun j _ => add_nonneg (add_nonneg (pos x a ha j) (pos y b hb j)) (pos z c hc j),?_⟩
  have sub : ({x,y,z} : Block) ⊆ D.filter (fun j => 0 < (unitAt x a + unitAt y b + unitAt z c) j) := by
    intro i hi
    rw [mem_filter]
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;>
      simp [unitAt,hx,hy,hz,xy,xz,yz,Ne.symm xy,Ne.symm xz,Ne.symm yz,ha,hb,hc]
  simpa [xy,xz,yz] using card_le_card sub

def iso (x y z : ℕ) (U : Block) : Prop :=
  (x ∈ U ∧ y ∉ U ∧ z ∉ U) ∨ (x ∉ U ∧ y ∈ U ∧ z ∈ U)

lemma isolate (h : Robust D H) (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (E : Block) (he : E ∈ H) :
    ∃ U ∈ H, U ≠ E ∧ iso x y z U := by
  by_contra! fail
  have hw := lift3 hx hy hz xy xz yz 3 3 2 (by norm_num) (by norm_num) (by norm_num)
  have hv := lift3 hx hy hz xy xz yz 1 5 2 (by norm_num) (by norm_num) (by norm_num)
  suffices (unitAt x 3 + unitAt y 3 + unitAt z 2) x =
      (unitAt x 1 + unitAt y 5 + unitAt z 2) x by
    norm_num [unitAt,xy,xz] at this
  refine h E he _ _ hw hv ?_ x hx
  intro U hU
  obtain ⟨ne,hu⟩ := mem_erase.mp hU
  have f := fail U hu ne
  by_cases a : x ∈ U <;> by_cases b : y ∈ U <;> by_cases c : z ∈ U <;>
    first | solve | simp [iso,a,b,c] at f | norm_num [a,b,c,read_add,pulse hx,pulse hy,pulse hz]

end TwoFamilies

open Finset
namespace TwoFamilies
variable {D U V A B C T : Block} {H P Q R F G : Family} {x y z : ℕ}

-- Balancing and perturbing can be separated. A positive midpoint is chosen
-- after the kernel vector, so there is no need to normalize that vector.
def Balance (D : Block) (G : Family) : Prop :=
  ∀ h : Signal, ∃ w : Signal, (∀ i ∈ D, |h i| < w i) ∧ ∀ U ∈ G, read D U w = 0

lemma pos_good (n : 3 ≤ D.card) (w : Signal) (h : ∀ i ∈ D, 0 < w i) : Good D w := by
  refine ⟨fun i hi => (h i hi).le,?_⟩
  rw [filter_true_of_mem h]
  exact n

lemma silent (g : Setup D H P Q) (m : Balance D G) (e : A ∈ H)
    (h : Signal) (nz : ∃ i ∈ D, h i ≠ 0)
    (van : ∀ U ∈ H, U ≠ A → U ∉ G → read D U h = 0) : False := by
  obtain ⟨w,hw,bal⟩ := m h
  have big := g.big
  have p : Good D (w+h) := pos_good (by omega) _ (fun i hi => by
    rw [Pi.add_apply]
    linarith [(abs_lt.mp (hw i hi)).1])
  have q : Good D (w-h) := pos_good (by omega) _ (fun i hi => by
    rw [Pi.sub_apply]
    exact sub_pos.mpr (abs_lt.mp (hw i hi)).2)
  obtain ⟨i,hi,hn⟩ := nz
  apply hn
  have eq := g.safe A e _ _ p q (by
    intro U hu
    obtain ⟨hne,hh⟩ := mem_erase.mp hu
    rw [read_add,read_sub]
    by_cases hU : U ∈ G
    · rw [bal U hU]; ring
    · rw [van U hh hne hU]; ring) i hi
  simp only [Pi.add_apply,Pi.sub_apply] at eq
  linarith

lemma null (I : Block) (F : Family) (a : Block → ℕ → ℝ) (h : F.card < I.card) :
    ∃ v : Signal, (∃ i ∈ I, v i ≠ 0) ∧ (∀ i, i ∉ I → v i = 0) ∧
      ∀ U ∈ F, ∑ i ∈ I, a U i * v i = 0 := by
  let M : Matrix (↥F) (↥I) ℝ := Matrix.of fun U i => a U.val i.val
  have l : Module.finrank ℝ (↥F → ℝ) < Module.finrank ℝ (↥I → ℝ) := by
    simpa only [Module.finrank_pi,Fintype.card_coe] using h
  obtain ⟨w,hw,wn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := M.mulVecLin) l)
  let v : Signal := fun i => if hi : i ∈ I then w ⟨i,hi⟩ else 0
  refine ⟨v,?_,fun i hi => dif_neg hi,?_⟩
  · by_contra! z
    exact wn (funext fun i => by simpa [v,i.property] using z i.val i.property)
  · intro U hu
    have h0 := congrFun (LinearMap.mem_ker.mp hw) ⟨U,hu⟩
    rw [← sum_coe_sort I (fun i => a U i * v i)]
    simpa [v,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,M] using h0

lemma null_read (h : F.card < D.card) :
    ∃ v : Signal, (∃ i ∈ D, v i ≠ 0) ∧ ∀ U ∈ F, read D U v = 0 := by
  obtain ⟨v,hv,_,h0⟩ := null D F (fun U i => if i ∈ U then -1 else 1) h
  refine ⟨v,hv,fun U hu => ?_⟩
  simpa [read,ite_mul] using h0 U hu

lemma read_eq (D U : Block) (v : Signal) :
    read D U v = (∑ i ∈ D, v i) - 2 * ∑ i ∈ D, if i ∈ U then v i else 0 := by
  unfold read
  rw [mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  split <;> ring

def LiesIn (D : Block) (P : Family) : Prop :=
  ∀ i ∈ D, ∃! U, U ∈ P ∧ i ∈ U

lemma one_cover (p : LiesIn D P) (v : Signal) :
    (∑ U ∈ P, ∑ i ∈ D, if i ∈ U then v i else 0) = ∑ i ∈ D, v i := by
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨U,⟨hu,hiu⟩,uniq⟩ := p i hi
  rw [sum_eq_single_of_mem U hu]
  · simp [hiu]
  intro V hv ne
  exact if_neg fun h => ne (uniq V ⟨hv,h⟩)

lemma total (p : Part D P) (v : Signal) :
    (∑ U ∈ P, read D U v) = ((P.card:ℝ)-2) * ∑ i ∈ D, v i := by
  simp_rw [read_eq]
  rw [sum_sub_distrib,← mul_sum,one_cover p.unique, sum_const,nsmul_eq_mul]
  ring

end TwoFamilies

open Finset
namespace TwoFamilies
variable {D U V A B C T : Block} {H P Q R F G : Family} {x y z : ℕ}

def rest (H P Q : Family) := H \ (P ∪ Q)
lemma outside : U ∈ rest H P Q ↔ U ∈ H ∧ U ∉ P ∧ U ∉ Q := by
  simp [rest,not_or]
lemma Setup.swap (g : Setup D H P Q) : Setup D H Q P :=
  ⟨g.big,g.budget,g.dom,g.safe,g.right,g.left,g.sep.symm,g.q,g.p⟩
lemma Setup.member (g : Setup D H P Q) (u : U ∈ H) : U ⊆ D := mem_powerset.mp (g.dom u)
lemma Setup.row (g : Setup D H P Q) (U : Block) (hu : U ∈ P) : U ⊆ D :=
  g.member (g.left hu)

lemma no_four (g : Setup D H P Q) (sub : F ⊆ H) (card : F.card = 4)
    (bal : Balance D F) (ex : ∃ E ∈ H, E ∉ F) : False := by
  obtain ⟨E,he,hf⟩ := ex
  have hsub : insert E F ⊆ H := insert_subset he sub
  have hlt : (H \ insert E F).card < D.card := by
    have b := card_sdiff_add_card_eq_card hsub
    rw [card_insert_of_notMem hf,card] at b
    have := g.budget
    omega
  obtain ⟨v,nz,hv⟩ := null_read hlt
  exact silent g bal he v nz fun U hu une un =>
    hv U (mem_sdiff.mpr ⟨hu, by simp [une,un]⟩)

-- Two disjoint partitions give a relation that survives deleting any rows
-- outside them. A third balanced row there would cost one dimension too many.
lemma no_three (g : Setup D H P Q) (sub : F ⊆ rest H P Q) (card : F.card = 3)
    (bal : Balance D F) (more : 3 < (rest H P Q).card) : False := by
  obtain ⟨E,he,hf⟩ := exists_mem_notMem_of_card_lt_card (show F.card < (rest H P Q).card by omega)
  have inR : insert E F ⊆ rest H P Q := insert_subset he sub
  have out (T : Block) (h : T ∈ P ∨ T ∈ Q) : T ∉ insert E F := by
    intro ht
    obtain ⟨-,a,b⟩ := outside.mp (inR ht)
    exact h.elim a b
  obtain ⟨U,hu⟩ := card_pos.mp (show 0 < P.card by have := g.p.many; omega)
  have hsub : insert U (insert E F) ⊆ H :=
    insert_subset (g.left hu) (inR.trans sdiff_subset)
  let L := H \ insert U (insert E F)
  have hlt : L.card < D.card := by
    have b := card_sdiff_add_card_eq_card hsub
    rw [card_insert_of_notMem (out U (Or.inl hu)),card_insert_of_notMem hf,card] at b
    have := g.budget
    unfold L
    omega
  obtain ⟨v,nz,hv⟩ := null_read hlt
  have qzero : ∑ T ∈ Q, read D T v = 0 := by
    refine sum_eq_zero fun T ht => hv _ (mem_sdiff.mpr ⟨g.right ht,?_⟩)
    have ne : T ≠ U := by rintro rfl;exact disjoint_left.mp g.sep hu ht
    exact mt mem_insert.mp (not_or.mpr ⟨ne,out T (Or.inr ht)⟩)
  rw [total g.q] at qzero
  have q3 : (3:ℝ) ≤ Q.card := by exact_mod_cast g.q.many
  have vz := (mul_eq_zero.mp qzero).resolve_left (by linarith)
  have pzero := total g.p v
  rw [vz,mul_zero,← add_sum_erase _ _ hu] at pzero
  have p0 : ∑ T ∈ P.erase U, read D T v = 0 := by
    refine sum_eq_zero fun T ht => ?_
    obtain ⟨ne,ht⟩ := mem_erase.mp ht
    exact hv _ (mem_sdiff.mpr ⟨g.left ht,mt mem_insert.mp (not_or.mpr ⟨ne,out T (Or.inl ht)⟩)⟩)
  rw [p0,add_zero] at pzero
  refine silent g bal (outside.mp he).1 v nz ?_
  intro T ht ne nf
  by_cases h : T = U
  · exact h.symm ▸ pzero
  exact hv T (mem_sdiff.mpr ⟨ht,by simp [h,ne,nf]⟩)

end TwoFamilies

open Finset
namespace TwoFamilies
variable {D I U V A B C T : Block} {H P Q F G : Family} {x y z w : ℕ}

-- A four-point perturbation gives a separation outside the second pair's cut.
set_option maxHeartbeats 500000 in
lemma pairs (h : Robust D H) (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (hw : w ∈ D)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (xw : x ≠ w) (yw : y ≠ w) (zw : z ≠ w)
    (he : A ∈ H) : ∃ U ∈ H, ¬ (x ∈ U ↔ y ∈ U) ∧ (z ∈ U ↔ w ∈ U) := by
  have add (v : Signal) (hv : Good D v) : Good D (v + unitAt w 2) := by
    have l (i : ℕ) : 0 ≤ unitAt w 2 i := ite_nonneg (by norm_num) le_rfl
    refine ⟨fun i hi => add_nonneg (hv.1 i hi) (l i),hv.2.trans (card_le_card ?_)⟩
    intro i hi
    obtain ⟨hi,ip⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,add_pos_of_pos_of_nonneg ip (l i)⟩
  have a := add _ (lift3 hx hy hz xy xz yz 3 1 2 (by norm_num) (by norm_num) (by norm_num))
  have b := add _ (lift3 hx hy hz xy xz yz 1 3 2 (by norm_num) (by norm_num) (by norm_num))
  by_contra no
  have heq := h A he _ _ a b (by
    intro U hu
    have ff : (¬(x ∈ U ↔ y ∈ U)) → ¬ (z ∈ U ↔ w ∈ U) :=
      fun u v => no ⟨U,(mem_erase.mp hu).2,u,v⟩
    by_cases a₁ : x ∈ U <;> by_cases b₁ : y ∈ U <;>
      by_cases c₁ : z ∈ U <;> by_cases d₁ : w ∈ U <;>
        first | solve | simp [a₁,b₁,c₁,d₁] at ff |
          norm_num [a₁,b₁,c₁,d₁,read_add,pulse hx,pulse hy,pulse hz,pulse hw]) x hx
  norm_num [unitAt,xy,xz,xw] at heq

structure Net where
  D : Block
  H : Family
  P : Family
  Q : Family
  p : ℕ → Block
  q : ℕ → Block
  h : Setup D H P Q
  large : 40 ≤ D.card
  lp : ∀ x ∈ D, p x ∈ P ∧ x ∈ p x
  lq : ∀ x ∈ D, q x ∈ Q ∧ x ∈ q x

def Net.R (g : Net) : Family := rest g.H g.P g.Q

def Net.flip (g : Net) : Net := ⟨g.D,g.H,g.Q,g.P,g.q,g.p,g.h.swap,g.large,g.lq,g.lp⟩

lemma flip_R (g : Net) : g.flip.R = g.R := by simp [Net.flip,Net.R,rest,union_comm]

lemma prefer (g : Net) (hx : x ∈ g.D) (hu : U ∈ g.P) : x ∈ U ↔ g.p x = U :=
  ⟨g.h.p.eq hx (g.lp x hx).1 hu (g.lp x hx).2,fun e => e ▸ (g.lp x hx).2⟩

lemma second (g : Net) (hx : x ∈ g.D) (hu : U ∈ g.Q) : x ∈ U ↔ g.q x = U :=
  prefer g.flip hx hu

lemma different {α : Type} [DecidableEq α] (F : Finset α) (h : 3 ≤ F.card) (u v : α) :
    ∃ s ∈ F, u ≠ s ∧ v ≠ s := by
  have l : ({u,v} : Finset α).card < F.card :=
    lt_of_le_of_lt (card_insert_le u {v}) (by rw [card_singleton];omega)
  obtain ⟨s,hs,ne⟩ := exists_mem_notMem_of_card_lt_card l
  exact ⟨s,hs,by simp at ne;exact ⟨Ne.symm ne.1,Ne.symm ne.2⟩⟩

lemma remote (g : Net) (x y : ℕ) : ∃ z ∈ g.D, g.q x ≠ g.q z ∧ g.q y ≠ g.q z := by
  obtain ⟨U,hu,xu,yu⟩ := different _ g.h.q.many (g.q x) (g.q y)
  obtain ⟨z,hz⟩ := g.h.q.witness hu
  have hd := g.h.swap.row _ hu hz
  exact ⟨z,hd,by rw [(second g hd hu).mp hz];exact ⟨xu,yu⟩⟩

def splitOff (R : Family) (x y z : ℕ) := ∃ U ∈ R, iso x y z U

lemma cross_hit (g : Net) (hx : x ∈ g.D) (hy : y ∈ g.D) (hz : z ∈ g.D)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (py : g.p x = g.p y) (qz : g.q x = g.q z) (e : U ∈ g.H) :
    ∃ V ∈ g.R, V ≠ U ∧ iso x y z V := by
  obtain ⟨V,hv,ne,iv⟩ := isolate g.h.safe hx hy hz xy xz yz U e
  refine ⟨V,outside.mpr ⟨hv,?_,?_⟩,ne,iv⟩
  · intro hp
    simp only [iso,prefer g hx hp,prefer g hy hp,py] at iv
    tauto
  · intro hq
    simp only [iso,second g hx hq,second g hz hq,qz] at iv
    tauto

lemma far_hit (g : Net) (hx : x ∈ g.D) (hy : y ∈ g.D) (hz : z ∈ g.D)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (py : g.p x = g.p y) (off : g.q y ≠ g.q z ∨ g.q x = g.q y) : splitOff g.R x y z := by
  obtain ⟨V,hv,ne,iv⟩ := isolate g.h.safe hx hy hz xy xz yz (g.q x) (g.h.right (g.lq x hx).1)
  refine ⟨V,outside.mpr ⟨hv,?_,?_⟩,iv⟩
  · intro hp
    simp only [iso,prefer g hx hp,prefer g hy hp,py] at iv
    tauto
  · intro hq
    simp only [iso,second g hx hq,second g hy hq,second g hz hq] at iv
    grind

lemma adjacent_hit (g : Net) (hx : x ∈ g.D) (hy : y ∈ g.D)
    (xy : x ≠ y) (py : g.p x = g.p y) : splitOff g.R x y y := by
  obtain ⟨u,hu,xu,yu⟩ := remote g x y
  obtain ⟨V,hv,iv⟩ := far_hit g hx hy hu xy (by grind) (by grind) py (Or.inl yu)
  exact ⟨V,hv,by unfold iso at *;tauto⟩

end TwoFamilies

open Finset
namespace TwoFamilies
variable {D I U V A B C T : Block} {H P Q R F G : Family} {x y z w : ℕ}
variable {g : Net}

lemma apart_of_share (g : Net) (hx : x ∈ g.D) (hy : y ∈ g.D)
    (xy : x ≠ y) (py : g.p x = g.p y) (hz : z ∈ g.D) (xz : x ≠ z)
    (miss : ¬splitOff g.R x y z) : g.q y = g.q z ∧ g.q x ≠ g.q y ∧ y ≠ z := by
  have yz : y ≠ z := by
    rintro rfl
    exact miss (adjacent_hit g hx hy xy py)
  exact ⟨Classical.byContradiction fun v => miss (far_hit g hx hy hz xy xz yz py (Or.inl v)),
    fun v => miss (far_hit g hx hy hz xy xz yz py (Or.inr v)),yz⟩

def clean (I : Block) (R : Family) (x y : ℕ) : Prop :=
  ∀ z ∈ I, x ≠ z → splitOff R x y z

lemma clean_other (g : Net) (sub : I ⊆ g.D) (hx : x ∈ I) (hy : y ∈ I)
    (xy : x ≠ y) (py : g.p x = g.p y) (hz : z ∈ I) (xz : x ≠ z)
    (miss : ¬splitOff g.R x y z) : clean I g.R y x := by
  have dx := sub hx
  have dy := sub hy
  have dz := sub hz
  obtain ⟨yz,qn,yn⟩ := apart_of_share g dx dy xy py dz xz miss
  intro w hw yw
  by_contra bad
  have dw := sub hw
  obtain ⟨xw,_,xn⟩ := apart_of_share g dy dx xy.symm py.symm dw yw bad
  obtain ⟨U,hu,sep,same⟩ := pairs g.h.safe dx dy dz dw xy xz yn xn yw (by grind)
    (g.h.left (g.lp x dx).1)
  by_cases p : U ∈ g.P
  · exact sep (by rw [prefer g dx p,prefer g dy p,py])
  by_cases q : U ∈ g.Q
  · exact sep (by rw [second g dx q,second g dy q,xw,yz,← second g dw q,← second g dz q]
                  exact same.symm)
  have u : U ∈ g.R := outside.mpr ⟨hu,p,q⟩
  have a : ¬ iso x y z U := fun v => miss ⟨U,u,v⟩
  have b : ¬ iso y x w U := fun v => bad ⟨U,u,v⟩
  unfold iso at a b
  tauto

lemma clean_pair (g : Net) (sub : I ⊆ g.D) (hx : x ∈ I) (hy : y ∈ I)
    (xy : x ≠ y) (py : g.p x = g.p y) : clean I g.R x y ∨ clean I g.R y x := by
  by_cases a : clean I g.R x y
  · exact Or.inl a
  unfold clean at a
  push Not at a
  obtain ⟨z,hz,xz,no⟩ := a
  exact Or.inr (clean_other g sub hx hy xy py hz xz no)

def code (R : Family) (x : ℕ) := R.filter fun U => x ∈ U

lemma same_code (h : code R x = code R y) (hu : U ∈ R) : x ∈ U ↔ y ∈ U := by
  have e : U ∈ code R x ↔ U ∈ code R y := by rw [h]
  simpa [code,hu] using e

lemma no_split (h : code R x = code R y) (z : ℕ) : ¬ splitOff R x z y := by
  rintro ⟨U,hu,c⟩
  have := same_code h hu
  unfold iso at c
  tauto

lemma code_ne (g : Net) (hx : x ∈ g.D) (hy : y ∈ g.D)
    (xy : x ≠ y) (eq : code g.R x = code g.R y) : g.p x ≠ g.p y :=
  fun v => no_split eq y (adjacent_hit g hx hy xy v)

lemma class_two (g : Net) (hx : x ∈ g.D) (hy : y ∈ g.D) (hz : z ∈ g.D)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (ey : code g.R x = code g.R y) (ez : code g.R x = code g.R z) : False := by
  have h (g : Net) (hx : x ∈ g.D) (hy : y ∈ g.D) (hz : z ∈ g.D)
      (ey : code g.R x = code g.R y) (ez : code g.R x = code g.R z) :
      g.p x ⊆ {x} := by
    intro u hu
    have hd := g.h.row _ (g.lp x hx).1 hu
    have pe := ((prefer g hd (g.lp x hx).1).mp hu).symm
    rw [mem_singleton]
    by_contra ne
    have a := (apart_of_share g hx hd (Ne.symm ne) pe hy xy (no_split ey u)).1
    have b := (apart_of_share g hx hd (Ne.symm ne) pe hz xz (no_split ez u)).1
    exact code_ne g.flip hy hz yz (by rw [flip_R];exact ey.symm.trans ez) (a.symm.trans b)
  have p := h g hx hy hz ey ez
  have q : g.q x ⊆ {x} := h g.flip hx hy hz (by rw [flip_R];exact ey) (by rw [flip_R];exact ez)
  have e : g.p x = g.q x := Subset.antisymm (p.trans (singleton_subset_iff.mpr (g.lq x hx).2))
    (q.trans (singleton_subset_iff.mpr (g.lp x hx).2))
  exact disjoint_left.mp g.h.sep (g.lp x hx).1 (e.symm ▸ (g.lq x hx).1)

lemma many_rows (g : Net) : 3 < g.R.card := by
  have b : g.D.card ≤ ∑ a ∈ g.R.powerset, (g.D.filter fun i => code g.R i = a).card := by
    have s : g.D ⊆ g.R.powerset.biUnion (fun a => g.D.filter (fun i => code g.R i = a)) :=
      fun i hi => mem_biUnion.mpr ⟨code g.R i,mem_powerset.mpr (filter_subset _ _),
        mem_filter.mpr ⟨hi,rfl⟩⟩
    exact (card_le_card s).trans card_biUnion_le
  have l : g.D.card ≤ ∑ _a ∈ g.R.powerset, 2 := by
    apply b.trans
    refine sum_le_sum fun a _ => ?_
    by_contra! bad
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < (g.D.filter fun i => code g.R i = a).card)
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < ((g.D.filter fun i => code g.R i = a).erase x).card by
      rw [card_erase_of_mem hx];omega)
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (((g.D.filter fun i => code g.R i = a).erase x).erase y).card by
      rw [card_erase_of_mem hy,card_erase_of_mem hx];omega)
    simp only [mem_erase,mem_filter] at hx hy hz
    exact class_two g hx.1 hy.2.1 hz.2.2.1 hy.1.symm hz.2.1.symm hz.1.symm
      (hx.2.trans hy.2.2.symm) (hx.2.trans hz.2.2.2.symm)
  simp only [sum_const,card_powerset,smul_eq_mul] at l
  by_contra! h
  have a := Nat.pow_le_pow_right (by decide : 0 < 2) h
  have := g.large
  norm_num at a
  omega

end TwoFamilies

open Finset
namespace TwoFamilies
variable {D I U V A B C T : Block} {H P Q R F G : Family} {x y z w : ℕ}
variable {g : Net}

-- Each coordinate of three mutually crossing cuts can be adjusted in
-- isolation. Inside either slice the other two bits both vary.
def Cross (I A B : Block) : Prop :=
  ∀ a b : Prop, ∃ i ∈ I, (i ∈ A ↔ a) ∧ (i ∈ B ↔ b)

lemma Cross.symm (c : Cross I A B) : Cross I B A := by
  intro a b
  obtain ⟨i,h,u,v⟩ := c b a
  exact ⟨i,h,v,u⟩

lemma Cross.ne (c : Cross I A B) : A ≠ B := by
  obtain ⟨i,_,u,v⟩ := c True False
  rintro rfl
  exact (v.mp (u.mpr trivial))

lemma Cross.big (c : Cross I A B) (s : I ⊆ D) : Cross D A B := by
  intro a b
  obtain ⟨i,h,u,v⟩ := c a b
  exact ⟨i,s h,u,v⟩

lemma absurd_iff {A B C : Prop} (h : A ↔ C) (l : B ↔ ¬C) : ¬(A ↔ B) :=
  fun e => iff_not_self (h.symm.trans (e.trans l))

lemma opposite (u : Cross D A B) (v : Cross D A C) (a : Prop) :
    ∃ i ∈ D, ∃ j ∈ D, (i ∈ A ↔ a) ∧ (j ∈ A ↔ a) ∧
      ¬(i ∈ B ↔ j ∈ B) ∧ ¬(i ∈ C ↔ j ∈ C) := by
  obtain ⟨i,hi,ui,bi⟩ := u a True
  obtain ⟨j,hj,uj,bj⟩ := u a False
  by_cases e : i ∈ C ↔ j ∈ C
  · obtain ⟨k,hk,uk,ck⟩ := v a (i ∉ C)
    by_cases b : k ∈ B
    · exact ⟨j,hj,k,hk,uj,uk,fun h => bj.mp (h.mpr b),absurd_iff e.symm ck⟩
    exact ⟨i,hi,k,hk,ui,uk,fun h => b (h.mp (bi.mpr trivial)),absurd_iff Iff.rfl ck⟩
  exact ⟨i,hi,j,hj,ui,uj,fun h => bj.mp (h.mp (bi.mpr trivial)),e⟩

lemma unit_nn (i : ℕ) {t : ℝ} (h : 0 ≤ t) : 0 ≤ unitAt i t :=
  fun _ => ite_nonneg h le_rfl

lemma adjust (u : Cross D A B) (v : Cross D A C) (w : Signal) :
    ∃ z : Signal, w ≤ z ∧ read D A z = 0 ∧ read D B z = read D B w ∧
      read D C z = read D C w := by
  obtain ⟨i,hi,j,hj,ui,uj,bi,ci⟩ := opposite u v (0 ≤ read D A w)
  let t := |read D A w| / 2
  have nn : 0 ≤ t := by unfold t; positivity
  refine ⟨w + unitAt i t + unitAt j t,
    (le_add_of_nonneg_right (unit_nn i nn)).trans (le_add_of_nonneg_right (unit_nn j nn)),?_,?_,?_⟩
  · simp only [read_add,pulse hi,pulse hj,ui,uj,t]
    split
    next h => rw [abs_of_nonneg h];ring
    next h => rw [abs_of_neg (lt_of_not_ge h)];ring
  · simp only [read_add,pulse hi,pulse hj]
    split_ifs <;> first | ring1 | grind only
  · simp only [read_add,pulse hi,pulse hj]
    split_ifs <;> first | ring1 | grind only

end TwoFamilies

open Finset
namespace TwoFamilies
variable {D I U V A B C T : Block} {H P Q R F G : Family} {x y z w : ℕ}
variable {g : Net}

lemma Cross.two (c : Cross D A B) : Balance D {A,B} := by
  intro h
  let w : Signal := fun i => |h i| + 1
  obtain ⟨u,wu,au,bu,_⟩ := adjust c c w
  obtain ⟨v,uv,bv,av,_⟩ := adjust c.symm c.symm u
  refine ⟨v,fun i _ => (lt_add_one _).trans_le ((wu.trans uv) i),?_⟩
  intro T hT
  simp only [mem_insert,mem_singleton] at hT
  rcases hT with rfl|rfl
  · exact av.trans au
  · exact bv

lemma triple_bal (ab : Cross D A B) (ac : Cross D A C) (bc : Cross D B C) :
    Balance D {A,B,C} := by
  intro h
  let w : Signal := fun i => |h i| + 1
  obtain ⟨u,wu,au,_,_⟩ := adjust ab ac w
  obtain ⟨v,uv,bv,av,_⟩ := adjust ab.symm bc u
  obtain ⟨t,vt,ct,at',bt⟩ := adjust ac.symm bc.symm v
  refine ⟨t,fun i _ => (lt_add_one _).trans_le (((wu.trans uv).trans vt) i),?_⟩
  intro T hT
  simp only [mem_insert,mem_singleton] at hT
  rcases hT with rfl|rfl|rfl
  · exact at'.trans (av.trans au)
  · exact bt.trans bv
  · exact ct

lemma triangle (g : Net) (a : A ∈ g.R) (b : B ∈ g.R) (c : C ∈ g.R)
    (ab : Cross g.D A B) (ac : Cross g.D A C) (bc : Cross g.D B C) : False := by
  apply no_three g.h _ _ (triple_bal ab ac bc) (many_rows g)
  · exact insert_subset a (insert_subset b (singleton_subset_iff.mpr c))
  · simp [ab.ne,ac.ne,bc.ne]

lemma quad (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I) (hw : w ∈ I)
    (ax : x ∈ A) (bx : x ∈ B) (ay : y ∈ A) (by' : y ∉ B)
    (az : z ∉ A) (bz : z ∈ B) (aw : w ∉ A) (bw : w ∉ B) : Cross I A B := by
  intro a b
  by_cases ha : a <;> by_cases hb : b
  · exact ⟨x,hx,by simp [ax,ha],by simp [bx,hb]⟩
  · exact ⟨y,hy,by simp [ay,ha],by simp [by',hb]⟩
  · exact ⟨z,hz,by simp [az,ha],by simp [bz,hb]⟩
  · exact ⟨w,hw,by simp [aw,ha],by simp [bw,hb]⟩

end TwoFamilies

open Finset
namespace TwoFamilies
variable {D I U V A B C T : Block} {H P Q R F G : Family} {x y z w : ℕ}
variable {g : Net}

-- Sides are traces of either orientation of a row. They may be used
-- without remembering an arbitrary choice of orientation.
def Twin (I A U : Block) :=
  (∀ i ∈ I, i ∈ A ↔ i ∈ U) ∨ (∀ i ∈ I, i ∈ A ↔ i ∉ U)

structure Side (I : Block) (R : Family) (A : Block) : Prop where
  sub : A ⊆ I
  row : ∃ U ∈ R, Twin I A U

lemma Twin.agree (t : Twin I A U) (hx : x ∈ I) (hy : y ∈ I) :
    (x ∈ A ↔ y ∈ A) ↔ (x ∈ U ↔ y ∈ U) := by
  rcases t with h|h <;> simp [h x hx,h y hy,not_iff_not]

lemma Twin.iso (t : Twin I A U) (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I)
    (a : x ∈ A) (b : y ∉ A) (c : z ∉ A) : TwoFamilies.iso x y z U := by
  rcases t with h|h
  · exact .inl ⟨(h _ hx).mp a,mt (h _ hy).mpr b,mt (h _ hz).mpr c⟩
  · exact .inr ⟨(h _ hx).mp a,not_not.mp (mt (h _ hy).mpr b),not_not.mp (mt (h _ hz).mpr c)⟩

lemma Twin.cross (t : Twin I A U) (c : Cross I A B) : Cross I U B := by
  intro a b
  rcases t with h|h
  · obtain ⟨i,hi,u,v⟩ := c a b
    exact ⟨i,hi,(h i hi).symm.trans u,v⟩
  · obtain ⟨i,hi,u,v⟩ := c (¬a) b
    exact ⟨i,hi,not_iff_not.mp ((h i hi).symm.trans u),v⟩

lemma no_triangle (g : Net) (s : I ⊆ g.D) (a : Side I g.R A) (b : Side I g.R B)
    (c : Side I g.R C) (ab : Cross I A B) (ac : Cross I A C) (bc : Cross I B C) : False := by
  obtain ⟨U,hu,u⟩ := a.row
  obtain ⟨V,hv,v⟩ := b.row
  obtain ⟨T,ht,t⟩ := c.row
  exact triangle g hu hv ht ((v.cross (u.cross ab).symm).symm.big s)
    ((t.cross (u.cross ac).symm).symm.big s) ((t.cross (v.cross bc).symm).symm.big s)

lemma Side.flip (a : Side I g.R A) : Side I g.flip.R A := by rw [flip_R]; exact a

lemma Side.miss (a : Side I R A) (hx : x ∈ A) (hy : y ∈ I) (hz : z ∈ I)
    (no : ¬splitOff R x y z) (e : y ∉ A) : z ∈ A := by
  obtain ⟨U,hu,t⟩ := a.row
  exact Classical.byContradiction fun c => no ⟨U,hu,t.iso (a.sub hx) hy hz hx e c⟩

lemma Side.compl (a : Side I R A) : Side I R (I \ A) := by
  obtain ⟨U,hu,t⟩ := a.row
  refine ⟨sdiff_subset,U,hu,?_⟩
  rcases t with h|h
  · exact Or.inr fun i hi => by simp [hi,h i hi]
  · exact Or.inl fun i hi => by simp [hi,h i hi]

lemma side_of_iso {R : Family} (hx : x ∈ I) (u : splitOff R x y z) :
    ∃ A, Side I R A ∧ x ∈ A ∧ y ∉ A ∧ z ∉ A := by
  obtain ⟨U,hu,h|h⟩ := u
  · refine ⟨I ∩ U,⟨inter_subset_left,U,hu,Or.inl fun i hi => by simp [hi]⟩,
      mem_inter.mpr ⟨hx,h.1⟩,?_,?_⟩
    · exact fun t => h.2.1 (mem_inter.mp t).2
    · exact fun t => h.2.2 (mem_inter.mp t).2
  · refine ⟨I \ U,⟨sdiff_subset,U,hu,Or.inr fun i hi => by simp [hi]⟩,
      mem_sdiff.mpr ⟨hx,h.1⟩,?_,?_⟩
    · exact fun t => (mem_sdiff.mp t).2 h.2.1
    · exact fun t => (mem_sdiff.mp t).2 h.2.2

end TwoFamilies

open Finset
namespace TwoFamilies
variable {D I U V A B C T : Block} {H P Q R F G : Family} {x y z w : ℕ}
variable {g : Net}

variable {t : ℕ}
-- A four-row configuration with an all-in point and four private points.
-- Independent positive corrections at those five positions suffice.
set_option maxHeartbeats 800000 in
lemma star (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (hw : w ∈ D) (ht : t ∈ D)
    (ax : x ∈ A) (bx : x ∈ B) (cx : x ∈ C) (vx : x ∈ V)
    (ay : y ∈ A) (by' : y ∉ B) (cy : y ∉ C) (vy : y ∉ V)
    (az : z ∉ A) (bz : z ∈ B) (cz : z ∉ C) (vz : z ∉ V)
    (aw : w ∉ A) (bw : w ∉ B) (cw : w ∈ C) (vw : w ∉ V)
    (at' : t ∉ A) (bt : t ∉ B) (ct : t ∉ C) (vt : t ∈ V) :
    Balance D {A,B,C,V} := by
  intro h
  let f : Signal := fun i => |h i| + 1
  let a := read D A f
  let b := read D B f
  let c := read D C f
  let d := read D V f
  let L := |a|+|b|+|c|+|d|
  have la : 0 ≤ a + L := by unfold L; linarith [neg_le_abs a,abs_nonneg b,abs_nonneg c,abs_nonneg d]
  have lb : 0 ≤ b + L := by unfold L; linarith [neg_le_abs b,abs_nonneg a,abs_nonneg c,abs_nonneg d]
  have lc : 0 ≤ c + L := by unfold L; linarith [neg_le_abs c,abs_nonneg a,abs_nonneg b,abs_nonneg d]
  have ld : 0 ≤ d + L := by unfold L; linarith [neg_le_abs d,abs_nonneg a,abs_nonneg b,abs_nonneg c]
  have ll : 0 ≤ L := by unfold L; positivity
  let m := (a+b+c+d)/2 + 2*L
  have nn : 0 ≤ m := by unfold m; linarith
  refine ⟨f+unitAt x m+unitAt y (a/2+L)+unitAt z (b/2+L)+unitAt w (c/2+L)+unitAt t (d/2+L),?_,?_⟩
  · intro i _
    simp only [Pi.add_apply]
    have e : |h i| < f i := lt_add_one _
    exact lt_add_of_lt_of_nonneg (lt_add_of_lt_of_nonneg (lt_add_of_lt_of_nonneg
      (lt_add_of_lt_of_nonneg (lt_add_of_lt_of_nonneg e (unit_nn x nn i))
        (unit_nn y (by linarith) i)) (unit_nn z (by linarith) i))
      (unit_nn w (by linarith) i)) (unit_nn t (by linarith) i)
  intro U hu
  simp only [mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl|rfl|rfl <;>
    simp only [read_add,pulse hx,pulse hy,pulse hz,pulse hw,pulse ht,
      ax,bx,cx,vx,ay,by',cy,vy,az,bz,cz,vz,aw,bw,cw,vw,at',bt,ct,vt,ite_true,ite_false] <;>
    dsimp only [m,a,b,c,d] <;> ring

end TwoFamilies

open Finset
namespace TwoFamilies
variable {D I U V A B C T : Block} {H P Q R F G : Family} {x y z w : ℕ}
variable {g : Net}

lemma Twin.extend (s : I ⊆ D) (h : Twin I A U) :
    ∃ E : Block, (∀ i ∈ I, i ∈ E ↔ i ∈ A) ∧
      ∀ w, read D E w = 0 → read D U w = 0 := by
  rcases h with h|h
  · exact ⟨U,fun i hi => (h i hi).symm,fun _ v => v⟩
  refine ⟨D \ U,fun i hi => by simp [s hi,h i hi],fun w e => ?_⟩
  have k : read D (D \ U) w = -read D U w := by
    unfold read
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    by_cases u : i ∈ U <;> simp [hi,u]
  exact neg_eq_zero.mp (k.symm.trans e)

lemma no_star {t : ℕ} (g : Net) (s : I ⊆ g.D)
    (a : A ∈ g.P) (b : B ∈ g.Q) (c : Side I g.R C) (v : Side I g.R V)
    (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I) (hw : w ∈ I) (ht : t ∈ I)
    (ax : x ∈ A) (bx : x ∈ B) (cx : x ∈ C) (vx : x ∈ V)
    (ay : y ∈ A) (by' : y ∉ B) (cy : y ∉ C) (vy : y ∉ V)
    (az : z ∉ A) (bz : z ∈ B) (cz : z ∉ C) (vz : z ∉ V)
    (aw : w ∉ A) (bw : w ∉ B) (cw : w ∈ C) (vw : w ∉ V)
    (at' : t ∉ A) (bt : t ∉ B) (ct : t ∉ C) (vt : t ∈ V) : False := by
  obtain ⟨U,hu,tu⟩ := c.row
  obtain ⟨T,ht',tt⟩ := v.row
  have ne : U ≠ T := by
    rintro rfl
    have h := (tu.agree hx hw).trans (tt.agree hx hw).symm
    exact vw ((h.mp (iff_of_true cx cw)).mp vx)
  obtain ⟨uh,up,uq⟩ := outside.mp hu
  obtain ⟨th,tp,tq⟩ := outside.mp ht'
  have ab : A ≠ B := by rintro rfl;exact by' ay
  have au : A ≠ U := by rintro rfl;exact up a
  have atn : A ≠ T := by rintro rfl;exact tp a
  have bu : B ≠ U := by rintro rfl;exact uq b
  have btn : B ≠ T := by rintro rfl;exact tq b
  have card : ({A,B,U,T} : Family).card = 4 := by simp [ab,au,atn,bu,btn,ne]
  have ex : ∃ E ∈ g.H, E ∉ ({A,B,U,T} : Family) := by
    apply exists_mem_notMem_of_card_lt_card
    have h := (card_le_card (union_subset g.h.left g.h.right))
    rw [card_union_of_disjoint g.h.sep] at h
    have := g.h.p.many
    have := g.h.q.many
    omega
  apply no_four g.h _ card _ ex
  · exact insert_subset (g.h.left a) (insert_subset (g.h.right b)
      (insert_subset uh (singleton_subset_iff.mpr th)))
  obtain ⟨E,e,en⟩ := tu.extend s
  obtain ⟨J,j,jn⟩ := tt.extend s
  have m := star (s hx) (s hy) (s hz) (s hw) (s ht)
    ax bx ((e x hx).mpr cx) ((j x hx).mpr vx)
    ay by' (mt (e y hy).mp cy) (mt (j y hy).mp vy)
    az bz (mt (e z hz).mp cz) (mt (j z hz).mp vz)
    aw bw ((e w hw).mpr cw) (mt (j w hw).mp vw)
    at' bt (mt (e t ht).mp ct) ((j t ht).mpr vt)
  intro r
  obtain ⟨f,hf,k⟩ := m r
  refine ⟨f,hf,?_⟩
  intro M hm
  simp only [mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl
  · exact k _ (by simp)
  · exact k _ (by simp)
  · exact en _ (k E (by simp))
  · exact jn _ (k J (by simp))

end TwoFamilies

open Finset
namespace TwoFamilies
variable {D I U V A B C T : Block} {H P Q R F G : Family} {x y z w : ℕ}
variable {g : Net}

open scoped Classical
def Flat (I U : Block) := ∀ x ∈ I, ∀ y ∈ I, (x ∈ U ↔ y ∈ U)
noncomputable def live (I : Block) (R : Family) := R.filter fun U => ¬Flat I U

lemma moving : U ∈ live I R ↔ U ∈ R ∧ ¬Flat I U := mem_filter
lemma live_le (s : I ⊆ D) : live I R ⊆ live D R := by
  intro U hu
  obtain ⟨h,n⟩ := moving.mp hu
  exact moving.mpr ⟨h,fun f => n fun x hx y hy => f x (s hx) y (s hy)⟩

lemma spread (u : U ∈ R) (hx : x ∈ I) (hy : y ∈ I)
    (e : ¬(x ∈ U ↔ y ∈ U)) : U ∈ live I R :=
  moving.mpr ⟨u,fun f => e (f x hx y hy)⟩

lemma Net.count (g : Net) : g.R.card + (g.P.card + g.Q.card) ≤ g.D.card + 4 := by
  have l := card_sdiff_add_card_eq_card (union_subset g.h.left g.h.right)
  rw [card_union_of_disjoint g.h.sep] at l
  exact l.trans_le g.h.budget

def Economical (g : Net) (I : Block) :=
  (live I g.R).card + (g.P.card + g.Q.card) ≤ I.card + 4

structure Frame (g : Net) (I : Block) : Prop where
  sub : I ⊆ g.D
  cost : Economical g I
  min : ∀ J ⊂ I, ¬Economical g J

lemma frame (g : Net) : ∃ I, Frame g I := by
  have l : Economical g g.D := le_trans (Nat.add_le_add_right
    (card_le_card (filter_subset _ _)) _) g.count
  obtain ⟨I,hI,m⟩ := exists_min_image (g.D.powerset.filter (Economical g)) card
    ⟨g.D,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),l⟩⟩
  obtain ⟨s,c⟩ := mem_filter.mp hI
  have sub := mem_powerset.mp s
  exact ⟨I,sub,c,fun J hJ e => (card_lt_card hJ).not_ge
    (m J (mem_filter.mpr ⟨mem_powerset.mpr (hJ.1.trans sub),e⟩))⟩

lemma Frame.flip (f : Frame g I) : Frame g.flip I := by
  have e (J : Block) : Economical g.flip J ↔ Economical g J := by
    rw [Economical,flip_R,Economical,add_comm g.P.card]
    rfl
  exact ⟨f.sub,(e I).mpr f.cost,fun J h t => f.min J h ((e J).mp t)⟩

lemma Frame.big (f : Frame g I) : 2 ≤ I.card := by
  have p := g.h.p.many
  have q := g.h.q.many
  have c := f.cost
  unfold Economical at c
  omega

lemma Frame.thin (f : Frame g I) (s : A ⊆ I) (ne : A.Nonempty) :
    (live I g.R \ live (I \ A) g.R).card < A.card := by
  have b := f.min _ (sdiff_ssubset s ne)
  have c := f.cost
  unfold Economical at b c
  have d := card_sdiff_add_card_eq_card s
  have l := card_sdiff_add_card_eq_card (live_le (R := g.R) (I := I \ A) sdiff_subset)
  omega

end TwoFamilies

open Finset
namespace TwoFamilies
variable {D I U V A B C T : Block} {H P Q R F G : Family} {x y z w : ℕ}
variable {g : Net}

lemma frozen (r : U ∈ R) (t : Twin I A U) (a : A ⊆ V)
    (x1 : x ∈ A) (ix : x ∈ I) (iz : z ∈ I) (z0 : z ∉ V) :
    U ∈ live I R \ live (I \ V) R := by
  refine mem_sdiff.mpr ⟨spread r ix iz (fun h =>
    z0 (a (((t.agree ix iz).mpr h).mp x1))),fun bad => (moving.mp bad).2 ?_⟩
  intro u hu v hv
  obtain ⟨iu,u0⟩ := mem_sdiff.mp hu
  obtain ⟨iv,v0⟩ := mem_sdiff.mp hv
  exact (t.agree iu iv).mp (iff_of_false (fun i => u0 (a i)) (fun i => v0 (a i)))

lemma Frame.pin (f : Frame g I) (a : Side I g.R A) (x1 : x ∈ A) :
    ∃ z ∈ A, x ≠ z := by
  have ix := a.sub x1
  obtain ⟨y,iy,b⟩ := exists_mem_notMem_of_card_lt_card (show ({x} : Block).card < I.card by
    rw [card_singleton]; have := f.big; omega)
  by_contra! h
  have l : A ⊆ {x} := fun z hz => mem_singleton.mpr (h z hz).symm
  obtain ⟨U,hu,t⟩ := a.row
  have c := f.thin (singleton_subset_iff.mpr ix) (singleton_nonempty _)
  rw [card_singleton] at c
  have p := card_pos.mpr ⟨U,frozen hu t l x1 ix iy b⟩
  omega

lemma Cross.active (c : Cross I A B) (a : A ∈ R) : A ∈ live I R := by
  obtain ⟨i,hi,ai,_⟩ := c True True
  obtain ⟨j,hj,aj,_⟩ := c False True
  exact spread a hi hj fun h => aj.mp (h.mp (ai.mpr trivial))

lemma live_same (ix : x ∈ I) (iy : y ∈ I) (e : code (live I R) x = code (live I R) y) :
    code R x = code R y := by
  ext U
  by_cases hu : U ∈ R
  · have u : x ∈ U ↔ y ∈ U := Classical.byContradiction fun h => h (same_code e (spread hu ix iy h))
    simp [code,hu,u]
  · simp [code,hu]

end TwoFamilies

open Finset
namespace TwoFamilies
variable {D I U V A B C T : Block} {H P Q R F G : Family} {x y z w : ℕ}
variable {g : Net}

open scoped Classical
-- A cut in the incidence graph gives two independent dependencies of
-- unsigned cell sums, even for a vector supported only on I.
def mass (I U : Block) (v : Signal) := ∑ i ∈ I, if i ∈ U then v i else 0
def Tied (g : Net) (I : Block) := ∀ f : Block → Prop,
  (∀ i ∈ I, f (g.p i) ↔ f (g.q i)) →
  ∀ U ∈ g.P ∪ g.Q, ∀ V ∈ g.P ∪ g.Q, f U ↔ f V

lemma partial_total (g : Net) (s : I ⊆ g.D) (v : Signal) (f : Block → Prop) :
    ∑ U ∈ g.P, (if f U then mass I U v else 0) =
    ∑ i ∈ I, if f (g.p i) then v i else 0 := by
  unfold mass
  simp_rw [ite_sum_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  obtain ⟨h,p⟩ := g.lp _ (s hi)
  rw [sum_eq_single_of_mem _ h]
  · simp [p]
  intro U hu ne
  have e : i ∉ U := fun u => ne ((prefer g (s hi) hu).mp u).symm
  simp [e]

lemma conservation (g : Net) (s : I ⊆ g.D) (v : Signal) (f : Block → Prop)
    (e : ∀ i ∈ I, f (g.p i) ↔ f (g.q i)) :
    ∑ U ∈ g.P ∪ g.Q, (if f U then (if U ∈ g.P then mass I U v else -mass I U v) else 0) = 0 := by
  rw [sum_union g.h.sep]
  have t : ∑ U ∈ g.P, (if f U then (if U ∈ g.P then mass I U v else -mass I U v) else 0) =
      ∑ i ∈ I, if f (g.p i) then v i else 0 := by
    rw [← partial_total g s v f]
    exact sum_congr rfl fun i hi => by rw [if_pos hi]
  have u : ∑ U ∈ g.Q, (if f U then (if U ∈ g.P then mass I U v else -mass I U v) else 0) =
      - ∑ i ∈ I, if f (g.flip.p i) then v i else 0 := by
    rw [← partial_total g.flip s v f,← sum_neg_distrib]
    apply sum_congr rfl
    intro U hu
    have n : U ∉ g.P := fun h => disjoint_left.mp g.h.sep h hu
    by_cases a : f U <;> simp [a,n]
  rw [t,u,← sub_eq_add_neg,sub_eq_zero]
  exact sum_congr rfl fun i hi => by rw [e i hi]; rfl

lemma recovered (g : Net) (s : I ⊆ g.D) (v : Signal) (f : Block → Prop)
    (e : ∀ i ∈ I, f (g.p i) ↔ f (g.q i)) (hu : U ∈ g.P ∪ g.Q) (a : f U)
    (z : ∀ T ∈ g.P ∪ g.Q, T ≠ U → f T → mass I T v = 0) : mass I U v = 0 := by
  have k := conservation g s v f e
  rw [sum_eq_single_of_mem U hu,if_pos a] at k
  · split at k
    · exact k
    · exact neg_eq_zero.mp k
  intro T hT ne
  by_cases t : f T
  · simp [z T hT ne t]
  · simp [t]

end TwoFamilies

open Finset
namespace TwoFamilies
variable {D I U V A B C T : Block} {H P Q R F G : Family} {x y z w : ℕ}
variable {g : Net}

lemma supported_mass (g : Net) (s : I ⊆ g.D) (v : Signal)
    (h0 : ∀ i, i ∉ I → v i = 0) (cells : ∀ T ∈ g.P, mass I T v = 0)
    (m : mass I U v = 0 ∨ Flat I U) : read g.D U v = 0 := by
  have p : LiesIn I g.P := fun i hi => g.h.p.unique i (s hi)
  have z : ∑ i ∈ I, v i = 0 := (one_cover p v).symm.trans (sum_eq_zero cells)
  have u : mass I U v = 0 := by
    rcases m with a|a
    · exact a
    by_cases b : ∃ i ∈ I, i ∈ U
    · obtain ⟨i,hi,h⟩ := b
      exact Eq.trans (sum_congr rfl fun j hj => if_pos ((a i hi j hj).mp h)) z
    push Not at b
    exact sum_eq_zero fun j hj => if_neg (b j hj)
  have e : read g.D U v = read I U v := by
    unfold read
    exact (sum_subset s fun i _ n => by simp [h0 i n]).symm
  rw [e,read_eq,z,show (∑ i ∈ I, if i ∈ U then v i else 0) = 0 from u]
  ring

lemma flow_null (g : Net) (s : I ⊆ g.D) (f : Block → Prop)
    (e : ∀ i ∈ I, f (g.p i) ↔ f (g.q i)) (hu : U ∈ g.P ∪ g.Q) (hv : V ∈ g.P ∪ g.Q)
    (n : ¬(f U ↔ f V)) (v : Signal)
    (z : ∀ T ∈ g.P ∪ g.Q, T ≠ U → T ≠ V → mass I T v = 0) :
    ∀ T ∈ g.P ∪ g.Q, mass I T v = 0 := by
  have r {A B : Block} (a : A ∈ g.P ∪ g.Q) (b : ¬(f A ↔ f B))
      (z' : ∀ T ∈ g.P ∪ g.Q, T ≠ A → T ≠ B → mass I T v = 0) : mass I A v = 0 := by
    refine recovered g s v (fun x => f A ↔ f x) (fun i hi => by rw [e _ hi]) a Iff.rfl ?_
    exact fun T ht ne t => z' _ ht ne (fun eq => b (eq ▸ t))
  intro T hT
  by_cases tu : T = U
  · exact tu.symm ▸ r hu n z
  by_cases tv : T = V
  · exact tv.symm ▸ r hv (fun h => n h.symm) (fun X h a b => z X h b a)
  exact z T hT tu tv

end TwoFamilies

open Finset
namespace TwoFamilies
variable {D I U V A B C T : Block} {H P Q R F G : Family} {x y z w : ℕ}
variable {g : Net}

open scoped Classical
lemma drop_bound (g : Net) (c : R.card + (g.P.card + g.Q.card) ≤ I.card + 4)
    (hu : U ∈ g.P ∪ g.Q) (hv : V ∈ g.P ∪ g.Q) (ne : U ≠ V)
    (ha : A ∈ R) (hb : B ∈ R) (ab : A ≠ B)
    (he : C ∈ R) (ea : C ≠ A) (eb : C ≠ B) :
    (((g.P ∪ g.Q) \ {U,V}) ∪ (R \ {C,A,B})).card < I.card := by
  have p := card_sdiff_add_card_eq_card (show ({U,V} : Family) ⊆ g.P ∪ g.Q from
    insert_subset hu (singleton_subset_iff.mpr hv))
  have q := card_sdiff_add_card_eq_card (show ({C,A,B} : Family) ⊆ R from
    insert_subset he (insert_subset ha (singleton_subset_iff.mpr hb)))
  rw [card_union_of_disjoint g.h.sep] at p
  simp only [card_insert_of_notMem (show U ∉ ({V} : Family) by simp [ne]),card_singleton] at p
  rw [card_insert_of_notMem (by simp [ea,eb]),card_insert_of_notMem (by simp [ab]),card_singleton] at q
  exact lt_of_le_of_lt (card_union_le _ _) (by omega)

lemma connected (g : Net) (s : I ⊆ g.D) (l : live I g.R ⊆ R) (r : R ⊆ g.R)
    (c : R.card + (g.P.card + g.Q.card) ≤ I.card + 4) (m : 3 ≤ R.card)
    (ha : A ∈ R) (hb : B ∈ R) (ab : Cross I A B) : Tied g I := by
  intro f e U hu V hv
  by_contra n
  have ne : U ≠ V := by rintro rfl;exact n Iff.rfl
  obtain ⟨C,hc,a,b⟩ := different _ m A B
  have small := drop_bound g (I := I) c hu hv ne ha hb ab.ne hc a.symm b.symm
  obtain ⟨v,⟨i,hi,hni⟩,h0,h⟩ := null I _ (fun T j => if j ∈ T then 1 else 0) small
  simp only [ite_mul,one_mul,zero_mul] at h
  have allc := flow_null g s f e hu hv n v (fun T ht u w =>
    h T (mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨ht,by simp [u,w]⟩))))
  refine silent g.h (ab.big s).two (outside.mp (r hc)).1 v ⟨i,s hi,hni⟩ ?_
  intro T ht tc no
  refine supported_mass g s v h0 (fun T hp => allc T (mem_union_left _ hp)) ?_
  by_cases a : T ∈ g.P ∪ g.Q
  · exact Or.inl (allc _ a)
  by_cases b : Flat I T
  · exact Or.inr b
  have inr : T ∈ R := l (moving.mpr ⟨mem_sdiff.mpr ⟨ht,a⟩,b⟩)
  exact Or.inl (h T (mem_union.mpr (Or.inr (mem_sdiff.mpr
    ⟨inr,fun h' => (mem_insert.mp h').elim tc no⟩))))

lemma all_tied (g : Net) (ha : A ∈ g.R) (hb : B ∈ g.R) (ab : Cross g.D A B) : Tied g g.D :=
  connected g (Subset.refl _) (filter_subset _ _) (Subset.refl _) g.count
    (le_of_lt (many_rows g)) ha hb ab

lemma frame_tied (f : Frame g I) (k : 3 ≤ (live I g.R).card)
    (a : Side I g.R A) (b : Side I g.R B) (c : Cross I A B) : Tied g I := by
  obtain ⟨U,hu,u⟩ := a.row
  obtain ⟨V,hv,v⟩ := b.row
  have d := (v.cross (u.cross c).symm).symm
  exact connected g f.sub (Subset.refl _) (filter_subset _ _) f.cost k
    (d.active hu) (d.symm.active hv) d

end TwoFamilies

open Finset
namespace TwoFamilies
variable {D I U V A B C T : Block} {H P Q R F G : Family} {x y z w : ℕ}
variable {g : Net}

lemma Tied.flip (l : Tied g I) : Tied g.flip I := by
  intro f e U hu V hv
  change U ∈ g.Q ∪ g.P at hu
  change V ∈ g.Q ∪ g.P at hv
  rw [union_comm] at hu hv
  exact l f (fun i hi => (e i hi).symm) U hu V hv

lemma Tied.block (l : Tied g I) (p q : Block → Prop)
    (e : ∀ i ∈ I, p (g.p i) ↔ q (g.q i)) (s : I ⊆ g.D)
    (a : A ∈ g.P) (b : B ∈ g.P) (u : p A) (v : ¬p B) : False := by
  let f := fun U => if U ∈ g.P then p U else q U
  have j : ∀ i ∈ I, f (g.p i) ↔ f (g.q i) := by
    intro i hi
    have n : g.q i ∉ g.P := fun h => disjoint_left.mp g.h.sep h (g.lq _ (s hi)).1
    simpa only [f,if_pos (g.lp _ (s hi)).1,if_neg n] using e i hi
  have z := l f j _ (mem_union_left _ a) _ (mem_union_left _ b)
  simp only [f,if_pos a,if_pos b] at z
  exact v (z.mp u)

lemma Tied.two (l : Tied g I) (s : I ⊆ g.D) (hx : x ∈ I) (y : ℕ) (q : Block → Prop)
    (e : ∀ i ∈ I, (g.p i = g.p x ∨ g.p i = g.p y) ↔ q (g.q i)) : False := by
  obtain ⟨T,hT,tx,ty⟩ := different _ g.h.p.many (g.p x) (g.p y)
  exact l.block (fun U => U = g.p x ∨ U = g.p y) q e s (g.lp _ (s hx)).1 hT (.inl rfl)
    (fun h => h.elim tx.symm ty.symm)

lemma Tied.covers (l : Tied g I) (s : I ⊆ g.D) (a : A ∈ g.P) : ∃ i ∈ I, g.p i = A := by
  by_contra! bad
  obtain ⟨B,hB,ne,_⟩ := different _ g.h.p.many A A
  exact l.block (fun U => U = A) (fun _ => False)
    (fun i hi => iff_false_intro (bad i hi)) s a hB rfl ne.symm

lemma Tied.third (l : Tied g I) (s : I ⊆ g.D) (x y : ℕ) :
    ∃ z ∈ I, g.p z ≠ g.p x ∧ g.p z ≠ g.p y := by
  obtain ⟨T,hT,tx,ty⟩ := different _ g.h.p.many (g.p x) (g.p y)
  obtain ⟨i,hi,rfl⟩ := l.covers s hT
  exact ⟨i,hi,tx.symm,ty.symm⟩

lemma entailed (g : Net) (hx : x ∈ g.D) (hy : y ∈ g.D) (xy : x ≠ y)
    (a : code g.R x = code g.R y) (hi : z ∈ g.D) (p : g.p z = g.p x) :
    g.q z = g.q x ∨ g.q z = g.q y := by
  by_cases xz : x = z
  · exact .inl (congrArg _ xz.symm)
  exact .inr (apart_of_share g hx hi xz p.symm hy xy (no_split a _)).1

lemma unique_code (l : Tied g g.D) (hx : x ∈ g.D) (hy : y ∈ g.D)
    (a : code g.R x = code g.R y) : x = y := by
  by_contra xy
  have b : code g.flip.R x = code g.flip.R y := by rw [flip_R]; exact a
  refine l.two (Subset.refl _) hx y (fun T => T = g.q x ∨ T = g.q y) ?_
  intro i hi
  exact ⟨fun h => h.elim (entailed g hx hy xy a hi)
    (fun p => (entailed g hy hx (Ne.symm xy) a.symm hi p).symm),
    fun h => h.elim (entailed g.flip hx hy xy b hi)
    (fun p => (entailed g.flip hy hx (Ne.symm xy) b.symm hi p).symm)⟩

end TwoFamilies

open Finset
namespace TwoFamilies
variable {D I U V A B C T : Block} {H P Q R F G : Family} {x y z w : ℕ}
variable {g : Net}

structure Tip (I : Block) (R : Family) (x y : ℕ) (A : Block) : Prop extends Side I R A where
  atx : x ∈ A
  off : y ∉ A
  small : ∀ B, Side I R B → x ∈ B → y ∉ B → B ⊆ A → A ⊆ B

lemma tip (hx : x ∈ I) (h : splitOff R x y z) : ∃ A, Tip I R x y A ∧ z ∉ A := by
  classical
  obtain ⟨B,b,bx,by',bz⟩ := side_of_iso hx h
  obtain ⟨A,ha,min⟩ := exists_min_image (B.powerset.filter fun A =>
    Side I R A ∧ x ∈ A ∧ y ∉ A) card ⟨B,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),b,bx,by'⟩⟩
  obtain ⟨s,a,u,v⟩ := mem_filter.mp ha
  have k := mem_powerset.mp s
  refine ⟨A,⟨a,u,v,?_⟩,fun hz => bz (k hz)⟩
  intro C c cx cy ca
  have l := min C (mem_filter.mpr ⟨mem_powerset.mpr (ca.trans k),c,cx,cy⟩)
  exact (eq_of_subset_of_card_le ca l).symm.subset

lemma Tip.over (a : Tip I R x y A) (b : Side I R B) (bx : x ∈ B)
    (h : z ∈ A) (e : z ∉ B) : ∃ i ∈ B, i ∉ A := by
  by_contra! n
  have s : B ⊆ A := fun i hi => n i hi
  exact e (a.small B b bx (fun v => a.off (s v)) s h)

lemma Tip.cross (a : Tip I R x y A) (b : Tip I R x y B)
    (hy : y ∈ I) (n : A ≠ B) : Cross I A B := by
  have k : ∃ i ∈ A, i ∉ B := by
    by_contra! h
    have s : A ⊆ B := fun i hi => h i hi
    exact n (Subset.antisymm s (b.small A a.toSide a.atx a.off s))
  obtain ⟨i,hi,ib⟩ := k
  obtain ⟨j,hj,ja⟩ := a.over b.toSide b.atx hi ib
  exact quad (a.sub a.atx) (a.sub hi) (b.sub hj) hy a.atx b.atx hi ib ja hj a.off b.off

lemma full_tie (g : Net) (s : I ⊆ g.D) (a : Side I g.R A) (b : Side I g.R B)
    (c : Cross I A B) : Tied g g.D := by
  obtain ⟨U,hu,u⟩ := a.row
  obtain ⟨V,hv,v⟩ := b.row
  exact all_tied g hu hv ((v.cross (u.cross c).symm).symm.big s)

lemma Side.enlarge (s : R ⊆ F) (a : Side I R A) : Side I F A := by
  obtain ⟨U,hu,u⟩ := a.row
  exact ⟨a.sub,U,s hu,u⟩

end TwoFamilies

open Finset
namespace TwoFamilies
variable {D I U V A B C T : Block} {H P Q R F G : Family} {x y z w : ℕ}
variable {g : Net}

-- At a clean end there are exactly two inclusion-minimal sides through
-- the point and away from its partner. They meet only at the center.
structure Fork (I : Block) (R : Family) (x y : ℕ) (A B : Block) : Prop where
  a : Side I R A
  b : Side I R B
  ax : x ∈ A
  bx : x ∈ B
  ay : y ∉ A
  by' : y ∉ B
  meet : ∀ i ∈ A, i ∈ B → x = i
  joint : ∀ i ∈ A, x ≠ i → ∀ j ∈ B, x ≠ j → ¬splitOff R x i j

lemma Fork.swap (h : Fork I R x y A B) : Fork I R x y B A := by
  refine ⟨h.b,h.a,h.bx,h.ax,h.by',h.ay,fun i b a => h.meet i a b,?_⟩
  rintro i hi ni j hj nj ⟨U,hu,u⟩
  exact h.joint j hj nj i hi ni ⟨U,hu,by unfold iso at *; grind only⟩

lemma Fork.flip (h : Fork I g.R x y A B) : Fork I g.flip.R x y A B := by
  rw [flip_R]
  exact h

lemma Fork.cross (f : Frame g I) (h : Fork I g.R x y A B) (iy : y ∈ I) : Cross I A B := by
  obtain ⟨i,ai,ni⟩ := f.pin h.a h.ax
  obtain ⟨j,bj,nj⟩ := f.pin h.b h.bx
  exact quad (h.a.sub h.ax) (h.a.sub ai) (h.b.sub bj) iy h.ax h.bx ai
    (fun bi => ni (h.meet i ai bi)) (fun aj => nj (h.meet j aj bj)) bj h.ay h.by'

lemma unjoint (iy : y ∈ I) (a : Tip I g.R x y A) (b : Tip I g.R x y B)
    (sub : I ⊆ g.D) (h : A ≠ B) (ai : z ∈ A) (bi : z ∉ B) (bj : w ∈ B)
    (aj : w ∉ A) : ¬splitOff g.R x z w := by
  intro u
  obtain ⟨C,c,cx,ci,cj⟩ := side_of_iso (a.sub a.atx) u
  obtain ⟨i,hi,ia⟩ := a.over c cx ai ci
  obtain ⟨j,hj,jb⟩ := b.over c cx bj cj
  exact no_triangle g sub a.toSide b.toSide c (a.cross b iy h)
    (quad (a.sub a.atx) (a.sub ai) (c.sub hi) (b.sub bj) a.atx cx ai ci ia hi aj cj)
    (quad (b.sub b.atx) (b.sub bj) (c.sub hj) (a.sub ai) b.atx cx bj cj jb hj bi ci)

lemma branches (f : Frame g I) (hx : x ∈ I) (hy : y ∈ I) (n : x ≠ y)
    (cl : clean I g.R x y) : ∃ A B, Fork I g.R x y A B := by
  obtain ⟨A,a,_⟩ := tip hx (cl y hy n)
  obtain ⟨i,hi,ni⟩ := f.pin a.toSide a.atx
  obtain ⟨B,b,b0⟩ := tip hx (cl i (a.sub hi) ni)
  have ne : A ≠ B := fun e => b0 (e ▸ hi)
  have meet : ∀ j ∈ A, j ∈ B → x = j := by
    intro j aj bj
    by_contra nj
    obtain ⟨C,c,no⟩ := tip hx (cl j (a.sub aj) nj)
    exact no_triangle g f.sub a.toSide b.toSide c.toSide (a.cross b hy ne)
      (a.cross c hy (fun h => no (h ▸ aj))) (b.cross c hy (fun h => no (h ▸ bj)))
  exact ⟨A,B,a.toSide,b.toSide,a.atx,b.atx,a.off,b.off,meet,
    fun u au nu v bv nv => unjoint hy a b f.sub ne au (fun t => nu (meet _ au t)) bv
      (fun t => nv (meet _ t bv))⟩

end TwoFamilies

open Finset
namespace TwoFamilies
variable {D I U V A B C T : Block} {H P Q R F G : Family} {x y z w : ℕ}
variable {g : Net}

open scoped Classical
def Parallel (g : Net) (x y : ℕ) := g.p x = g.p y ∧ g.q x = g.q y
def Next (g : Net) (x y : ℕ) := g.p x = g.p y ∨ g.q x = g.q y
def Solo (g : Net) (x : ℕ) := ∀ y ∈ g.D, Parallel g x y → x = y

lemma clean_erase (g : Net) (dx : x ∈ g.D) (dy : y ∈ g.D) (n : x ≠ y)
    (h : Parallel g x y) (u : U ∈ g.H) : clean g.D (g.R.erase U) x y := by
  have a (z : ℕ) (dz : z ∈ g.D) (xz : x ≠ z) (yz : y ≠ z) :
      splitOff (g.R.erase U) x y z := by
    obtain ⟨V,hv,ne,k⟩ := isolate g.h.safe dx dy dz n xz yz U u
    refine ⟨V,mem_erase.mpr ⟨ne,outside.mpr ⟨hv,?_,?_⟩⟩,k⟩
    · intro p
      simp only [iso,prefer g dx p,prefer g dy p,h.1] at k
      grind only
    · intro q
      simp only [iso,second g dx q,second g dy q,h.2] at k
      grind only
  intro z dz xz
  by_cases yz : y = z
  · subst z
    obtain ⟨v,hv,xv,yv⟩ := remote g x y
    obtain ⟨T,ht,t⟩ := a v hv (fun e => xv (congrArg _ e)) (fun e => yv (congrArg _ e))
    exact ⟨T,ht,by unfold iso at *;grind only⟩
  exact a z dz xz yz

lemma solitary_pin (h : ¬Tied g g.D) (dx : x ∈ g.D) (dy : y ∈ g.D)
    (n : x ≠ y) (p : Parallel g x y) (u : U ∈ g.H) :
    ∃ T ∈ g.R, T ≠ U ∧ Twin g.D {x} T := by
  have cl := clean_erase g dx dy n p u
  obtain ⟨A,a,_⟩ := tip dx (cl y dy n)
  have eq : A = {x} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr a.atx)
    intro i hi
    rw [mem_singleton]
    by_contra ne
    obtain ⟨B,b,t⟩ := tip dx (cl i (a.sub hi) (Ne.symm ne))
    exact h (full_tie g (Subset.refl _) (a.toSide.enlarge (erase_subset _ _))
      (b.toSide.enlarge (erase_subset _ _)) (a.cross b dy (fun e => t (e ▸ hi))))
  obtain ⟨T,ht,v⟩ := a.row
  exact ⟨T,(mem_erase.mp ht).2,(mem_erase.mp ht).1,eq ▸ v⟩

lemma solo_count (g : Net) : (g.D.filter (Solo g)).card ≤ g.P.card * g.Q.card := by
  rw [← card_product]
  refine card_le_card_of_injOn (fun i => (g.p i,g.q i)) ?_ ?_
  · intro i hi
    have di := (mem_filter.mp hi).1
    exact mem_product.mpr ⟨(g.lp _ di).1,(g.lq _ di).1⟩
  · intro i hi j hj e
    exact (mem_filter.mp hi).2 j (mem_filter.mp hj).1 (Prod.mk.inj e)

end TwoFamilies

open Finset
namespace TwoFamilies
variable {D I U V A B C T : Block} {H P Q R F G : Family} {x y z w : ℕ}
variable {g : Net}

open scoped Classical
lemma pins_total (g : Net) : ∑ x ∈ g.D, (g.R.filter (Twin g.D {x})).card ≤ g.R.card := by
  have count (x : ℕ) : (g.R.filter (Twin g.D {x})).card =
      ∑ U ∈ g.R, if Twin g.D {x} U then (1:ℕ) else 0 := by
    rw [← sum_filter];simp
  simp_rw [count]
  rw [sum_comm]
  calc
    _ ≤ ∑ _U ∈ g.R, 1 := by
      refine sum_le_sum fun U _ => ?_
      rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨dx,tx⟩ := mem_filter.mp hx
      obtain ⟨dy,ty⟩ := mem_filter.mp hy
      obtain ⟨z,dz,nx,ny⟩ := different g.D (by have := g.large; omega) x y
      have e := (tx.agree dx dz).trans (ty.agree dx dz).symm
      by_contra ne
      simp [ne,Ne.symm nx,Ne.symm ny] at e
    _ = _ := by simp

lemma few_cells (g : Net) (p : g.P.card ≤ 4) (q : g.Q.card ≤ 4) : Tied g g.D := by
  by_contra h
  have c : ∑ _x ∈ g.D, 2 ≤ ∑ x ∈ g.D, ((g.R.filter (Twin g.D {x})).card +
      (if Solo g x then 2 else 0)) := by
    refine sum_le_sum fun x dx => ?_
    by_cases so : Solo g x
    · rw [if_pos so];omega
    unfold Solo at so
    push Not at so
    obtain ⟨y,dy,par,n⟩ := so
    obtain ⟨A,ha,_,a⟩ := solitary_pin h dx dy n par (g.h.left (g.lp _ dx).1)
    obtain ⟨B,hb,ne,b⟩ := solitary_pin h dx dy n par (outside.mp ha).1
    have s : ({B,A} : Family) ⊆ g.R.filter (Twin g.D {x}) :=
      insert_subset (mem_filter.mpr ⟨hb,b⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨ha,a⟩))
    have l := card_le_card s
    rw [card_insert_of_notMem (by simp [ne]),card_singleton] at l
    omega
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at c
  have a := (solo_count g).trans (Nat.mul_le_mul p q)
  have u : (g.D.filter (fun i => Solo g i)).card ≤ 16 := a
  have b := pins_total g
  have d := g.count
  have e := g.large
  omega

lemma code_limit (s : I ⊆ g.D) (l : Tied g g.D) : I.card ≤ 2^(live I g.R).card := by
  rw [← card_powerset]
  exact card_le_card_of_injOn (code (live I g.R)) (fun _ _ => mem_powerset.mpr (filter_subset _ _))
    fun _ hx _ hy e => unique_code l (s hx) (s hy) (live_same hx hy e)

lemma some_edge (f : Frame g I) : ∃ x ∈ I, ∃ y ∈ I, x ≠ y ∧ Next g x y := by
  by_contra! no
  have p : I.card ≤ g.P.card := card_le_card_of_injOn g.p
    (fun i hi => (g.lp i (f.sub hi)).1)
    (fun i hi j hj e => Classical.byContradiction fun n => no i hi j hj n (Or.inl e))
  have q : I.card ≤ g.Q.card := card_le_card_of_injOn g.q
    (fun i hi => (g.lq i (f.sub hi)).1)
    (fun i hi j hj e => Classical.byContradiction fun n => no i hi j hj n (Or.inr e))
  have a := g.h.p.many
  have b := g.h.q.many
  have c := f.cost
  unfold Economical at c
  have l := code_limit f.sub (few_cells g (by omega) (by omega))
  have k : (live I g.R).card ≤ 1 := by omega
  interval_cases h : (live I g.R).card <;> norm_num [h] at l <;> omega

end TwoFamilies

open Finset
namespace TwoFamilies
variable {D I U V A B C T : Block} {H P Q R F G : Family} {x y z w : ℕ}
variable {g : Net}

lemma iso.liveRow (a : U ∈ R) (ix : x ∈ I) (iy : y ∈ I) (b : iso x y z U) :
    U ∈ live I R := spread a ix iy (by unfold iso at b; grind only)

lemma eq_pair (a : A ∈ R) (b : B ∈ R) (n : A ≠ B) (c : R.card ≤ 2) : R = {A,B} := by
  have s : ({A,B} : Family) ⊆ R := insert_subset a (singleton_subset_iff.mpr b)
  exact (eq_of_subset_of_card_le s (by rw [card_insert_of_notMem (by simp [n]),card_singleton];exact c)).symm

lemma not_parallel (f : Frame g I) (k : (live I g.R).card ≤ 2)
    (ix : x ∈ I) (iy : y ∈ I) (xy : x ≠ y) (p : g.p x = g.p y) : g.q x ≠ g.q y := by
  intro q
  have dx := f.sub ix
  have dy := f.sub iy
  obtain ⟨i,di,xi,yi⟩ := different _ (show 3 ≤ g.D.card by have := g.large;omega) x y
  obtain ⟨U,hu,u⟩ := far_hit g dy dx di xy.symm yi xi p.symm (.inr q.symm)
  obtain ⟨V,hv,v⟩ := clean_erase g dx dy xy ⟨p,q⟩ (outside.mp hu).1 i di xi
  obtain ⟨ne,hv⟩ := mem_erase.mp hv
  obtain ⟨T,ht,t⟩ := clean_erase g dx dy xy ⟨p,q⟩ (outside.mp hv).1 i di xi
  obtain ⟨nt,ht⟩ := mem_erase.mp ht
  have l := iso.liveRow ht ix iy t
  rw [eq_pair (iso.liveRow hv ix iy v) (iso.liveRow hu iy ix u) ne k] at l
  have e := mem_singleton.mp ((mem_insert.mp l).resolve_left nt)
  subst T
  unfold iso at u t
  grind only

lemma paired_codes (f : Frame g I) (k : (live I g.R).card ≤ 2)
    (ix : x ∈ I) (iy : y ∈ I) (xy : x ≠ y) (p : g.p x = g.p y)
    (dz : z ∈ g.D) (q : g.q z = g.q x) :
    z = x ∨ code (live I g.R) z = code (live I g.R) y := by
  by_cases zx : z = x
  · exact Or.inl zx
  have yz : y ≠ z := fun e => not_parallel f k ix iy xy p (q.symm.trans (congrArg _ e.symm))
  have get {W : Block} (e : W ∈ g.H) := cross_hit g (f.sub ix) (f.sub iy) dz xy (Ne.symm zx) yz p q.symm e
  obtain ⟨U,hu,_,u⟩ := get (g.h.left (g.lp _ (f.sub ix)).1)
  obtain ⟨V,hv,ne,v⟩ := get (outside.mp hu).1
  right
  ext T
  by_cases a : T ∈ live I g.R
  · have e : z ∈ T ↔ y ∈ T := by
      rw [eq_pair (iso.liveRow hv ix iy v) (iso.liveRow hu ix iy u) ne k] at a
      simp only [mem_insert,mem_singleton] at a
      rcases a with rfl|rfl <;> unfold iso at u v <;> grind only
    simp [code,a,e]
  · simp [code,a]

lemma code_forces (f : Frame g I) (ix : x ∈ I) (iy : y ∈ I) (xy : x ≠ y)
    (p : g.p x = g.p y) (dz : z ∈ g.D) (c : code (live I g.R) z = code (live I g.R) x) :
    g.q z = g.q x ∨ g.q z = g.q y := by
  by_cases zx : z = x
  · exact .inl (congrArg _ zx)
  have n : ¬splitOff g.R x y z := by
    rintro ⟨U,hu,h⟩
    have := same_code c (iso.liveRow hu ix iy h)
    unfold iso at h
    grind only
  exact .inr (apart_of_share g (f.sub ix) (f.sub iy) xy p dz (Ne.symm zx) n).1.symm

end TwoFamilies

open Finset
namespace TwoFamilies
variable {D I U V A B C T : Block} {H P Q R F G : Family} {x y z w : ℕ}
variable {g : Net}

lemma q_equiv (f : Frame g I) (k : (live I g.R).card ≤ 2)
    (ix : x ∈ I) (iy : y ∈ I) (xy : x ≠ y) (p : g.p x = g.p y) (dz : z ∈ g.D) :
    (g.q z = g.q x ∨ g.q z = g.q y) ↔
    (code (live I g.R) z = code (live I g.R) x ∨ code (live I g.R) z = code (live I g.R) y) := by
  constructor
  · rintro (q|q)
    · exact (paired_codes f k ix iy xy p dz q).imp_left (congrArg _)
    · exact ((paired_codes f k iy ix xy.symm p.symm dz q).imp_left (congrArg _)).symm
  · exact fun c => c.elim (code_forces f ix iy xy p dz)
      (fun e => (code_forces f iy ix xy.symm p.symm dz e).symm)

lemma shared_p (f : Frame g I) (b : g.P.card < I.card) :
    ∃ x ∈ I, ∃ y ∈ I, x ≠ y ∧ g.p x = g.p y := by
  by_contra! h
  exact b.not_ge (card_le_card_of_injOn g.p (fun i hi => (g.lp _ (f.sub hi)).1)
    fun i hi j hj e => Classical.byContradiction fun n => h i hi j hj n e)

lemma square_cover {α : Type} [DecidableEq α] (F : Finset α) (h : F.card ≤ 4)
    {a b c d i : α} (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F) (hd : d ∈ F)
    (ab : a ≠ b) (cd : c ≠ d) (ac : c ≠ a) (bc : c ≠ b) (ad : d ≠ a) (bd : d ≠ b)
    (hi : i ∈ F) : (i = c ∨ i = d) ↔ ¬(i = a ∨ i = b) := by
  have s : ({c,d,a,b} : Finset α) ⊆ F :=
    insert_subset hc (insert_subset hd (insert_subset ha (singleton_subset_iff.mpr hb)))
  have e := eq_of_subset_of_card_le s (by simpa [ab,cd,ac,bc,ad,bd] using h)
  rw [← e] at hi
  simp only [mem_insert,mem_singleton] at hi
  grind only

lemma real_cross (f : Frame g I) (l : Tied g g.D) : 3 ≤ (live I g.R).card := by
  by_contra! low
  have k : (live I g.R).card ≤ 2 := by omega
  have a := g.h.p.many
  have b := g.h.q.many
  have c := f.cost
  unfold Economical at c
  have u := code_limit f.sub l
  have h : I.card = 4 := by
    interval_cases e : (live I g.R).card <;> norm_num [e] at u <;> omega
  have k2 : (live I g.R).card = 2 := by
    interval_cases e : (live I g.R).card <;> norm_num [e] at u <;> omega
  obtain ⟨x,ix,y,iy,xy,p⟩ := shared_p f (by omega)
  obtain ⟨z,iz,w,iw,zw,q⟩ := shared_p f.flip (show g.Q.card < I.card by omega)
  have k' : (live I g.flip.R).card ≤ 2 := by rw [flip_R];exact k
  have pw : g.p z ≠ g.p w := not_parallel f.flip k' iz iw zw q
  let r := code (live I g.R)
  have inj : Set.InjOn r ↑I := fun _ hx _ hy e =>
    unique_code l (f.sub hx) (f.sub hy) (live_same hx hy e)
  have dis (j : ℕ) (hj : j ∈ I) (e : g.q j = g.q z) :
      ¬(r j = r x ∨ r j = r y) := by
    intro jj
    have qj := (q_equiv f k ix iy xy p (f.sub hj)).mpr jj
    rw [e] at qj
    have t (i : ℕ) (hi : i ∈ I) (qi : g.q i = g.q z) : g.p i = g.p y := by
      have t := (q_equiv f k ix iy xy p (f.sub hi)).mp (by rw [qi];exact qj)
      exact t.elim (fun v => (congrArg g.p (inj hi ix v)).trans p)
        (fun v => congrArg _ (inj hi iy v))
    exact pw ((t z iz rfl).trans (t w iw (Eq.symm q)).symm)
  have nz := not_or.mp (dis z iz rfl)
  have nw := not_or.mp (dis w iw (Eq.symm q))
  refine l.two (Subset.refl _) (f.sub iz) w (fun U => ¬(U = g.q x ∨ U = g.q y)) ?_
  intro i di
  have r' : ∀ j, r j ∈ (live I g.R).powerset := fun j => mem_powerset.mpr (filter_subset _ _)
  have g1 := q_equiv f.flip k' iz iw zw q (show i ∈ g.flip.D from di)
  rw [flip_R] at g1
  exact g1.trans ((square_cover _ (by rw [card_powerset]; exact Nat.pow_le_pow_right (by decide) k)
    (r' x) (r' y) (r' z) (r' w) (fun e => xy (inj ix iy e)) (fun e => zw (inj iz iw e))
    nz.1 nz.2 nw.1 nw.2 (r' i)).trans (not_congr (q_equiv f k ix iy xy p di).symm))

end TwoFamilies

open Finset
namespace TwoFamilies
variable {D I U V A B C T : Block} {H P Q R F G : Family} {x y z w : ℕ}
variable {g : Net}

lemma clean_next (f : Frame g I) (ix : x ∈ I) (iy : y ∈ I) (xy : x ≠ y) (n : Next g x y) :
    clean I g.R x y ∨ clean I g.R y x := by
  rcases n with p|q
  · exact clean_pair g f.sub ix iy xy p
  simpa only [flip_R] using clean_pair g.flip f.flip.sub ix iy xy q

lemma Next.symm (n : Next g x y) : Next g y x := n.imp Eq.symm Eq.symm

lemma frame_connected (f : Frame g I) : Tied g I := by
  obtain ⟨x,ix,y,iy,xy,n⟩ := some_edge f
  have a {u v : ℕ} (iu : u ∈ I) (iv : v ∈ I) (uv : u ≠ v) (h : clean I g.R u v) :
      Tied g I := by
    obtain ⟨A,B,b⟩ := branches f iu iv uv h
    have c := b.cross f iv
    exact frame_tied f (real_cross f (full_tie g f.sub b.a b.b c)) b.a b.b c
  exact (clean_next f ix iy xy n).elim (a ix iy xy) (a iy ix xy.symm)

def Spoke (g : Net) (x y z : ℕ) :=
  g.p x = g.p y ∧ g.q x ≠ g.q y ∧ g.q x = g.q z ∧ g.p x ≠ g.p z

def Close (g : Net) (x : ℕ) (A : Block) := ∀ i ∈ A, Next g x i

lemma need_close {t : ℕ} (f : Frame g I) (k : Fork I g.R x t A B) (iy : y ∈ I)
    (iz : z ∈ I) (sp : Spoke g x y z) (ay : y ∉ A) (by' : y ∉ B)
    (az : z ∉ A) (bz : z ∉ B) : Close g x A ∨ Close g x B := by
  by_contra! no
  obtain ⟨na,nb⟩ := no
  unfold Close at na nb
  push Not at na nb
  obtain ⟨w,aw,nw⟩ := na
  obtain ⟨v,bv,nv⟩ := nb
  have ix := k.a.sub k.ax
  have iw := k.a.sub aw
  have iv := k.b.sub bv
  obtain ⟨p,px⟩ := g.lp _ (f.sub ix)
  obtain ⟨q,qx⟩ := g.lq _ (f.sub ix)
  have bw : w ∉ B := fun h => nw (Or.inl (congrArg _ (k.meet _ aw h)))
  have av : v ∉ A := fun h => nv (Or.inl (congrArg _ (k.meet _ h bv)))
  rcases sp with ⟨py,qy,qz,pz⟩
  exact no_star g f.sub p q k.a k.b ix iy iz iw iv px qx k.ax k.bx
    ((prefer g (f.sub iy) p).mpr py.symm) (fun h => qy ((second g (f.sub iy) q).mp h).symm) ay by'
    (fun h => pz ((prefer g (f.sub iz) p).mp h).symm) ((second g (f.sub iz) q).mpr qz.symm) az bz
    (fun h => nw (.inl ((prefer g (f.sub iw) p).mp h).symm))
    (fun h => nw (.inr ((second g (f.sub iw) q).mp h).symm)) aw bw
    (fun h => nv (.inl ((prefer g (f.sub iv) p).mp h).symm))
    (fun h => nv (.inr ((second g (f.sub iv) q).mp h).symm)) av bv

end TwoFamilies

open Finset
namespace TwoFamilies
variable {D I U V A B C T : Block} {H P Q R F G : Family} {x y z w : ℕ}
variable {g : Net}

variable {c d : ℕ}

lemma Fork.nonparallel (f : Frame g I) (k : Fork I g.R x y A B) (ad : d ∈ A)
    (xd : x ≠ d) : ¬Parallel g x d := by
  obtain ⟨c,bc,xc⟩ := f.pin k.b k.bx
  exact fun h => (apart_of_share g (f.sub (k.a.sub k.ax)) (f.sub (k.a.sub ad))
    xd h.1 (f.sub (k.b.sub bc)) xc (k.joint d ad xd c bc xc)).2.1 h.2

lemma received (ix : x ∈ I) (id' : d ∈ I) (ic : c ∈ I) (miss : ¬splitOff R x d c)
    (a : Side I R A) (ad : d ∈ A) (ax : x ∉ A) : c ∉ A :=
  (mem_sdiff.mp (a.compl.miss (mem_sdiff.mpr ⟨ix,ax⟩) id' ic miss
    (fun h => (mem_sdiff.mp h).2 ad))).2

lemma receive (f : Frame g I) (ix : x ∈ I) (id' : d ∈ I) (ic : c ∈ I)
    (xd : x ≠ d) (xc : x ≠ c) (n : Next g x d) (miss : ¬splitOff g.R x d c) :
    ∃ C T, Fork I g.R d x C T ∧ c ∉ C ∧ c ∉ T := by
  have cl := (clean_next f ix id' xd n).resolve_left (fun h => miss (h c ic xc))
  obtain ⟨C,T,k⟩ := branches f id' ix xd.symm cl
  exact ⟨C,T,k,received ix id' ic miss k.a k.ax k.ay,
    received ix id' ic miss k.b k.bx k.by'⟩

lemma descend (f : Frame g I) (k : Fork I g.R x y A B) (ad : d ∈ A)
    (xd : x ≠ d) (n : Next g x d) (bc : c ∈ B) (xc : x ≠ c) :
    ∃ C T, Fork I g.R d x C T ∧ c ∉ C ∧ c ∉ T ∧ C ⊆ A := by
  have ix := k.a.sub k.ax
  have id' := k.a.sub ad
  have ic := k.b.sub bc
  obtain ⟨C,T,m,hc,ht⟩ := receive f ix id' ic xd xc n (k.joint d ad xd c bc xc)
  have ac : c ∉ A := fun a => xc (k.meet c a bc)
  have cross {J : Block} (s : Side I g.R J) (j : d ∈ J) (u : x ∉ J) (v : c ∉ J)
      (no : ¬ J ⊆ A) : Cross I A J := by
    obtain ⟨w,jw,aw⟩ := Finset.not_subset.mp no
    exact quad id' ix (s.sub jw) ic ad j k.ax u aw jw ac v
  by_cases b : C ⊆ A
  · exact ⟨C,T,m,hc,ht,b⟩
  by_cases a : T ⊆ A
  · exact ⟨T,C,m.swap,ht,hc,a⟩
  exact (no_triangle g f.sub k.a m.a m.b (cross m.a m.ax m.ay hc b)
    (cross m.b m.bx m.by' ht a) (m.cross f ix)).elim

end TwoFamilies

open Finset
namespace TwoFamilies
variable {D I U V A B C T : Block} {H P Q R F G : Family} {x y z w : ℕ}
variable {g : Net}

variable {c d : ℕ}

def InCorner (g : Net) (x d c : ℕ) :=
  (g.p x = g.p d ∧ g.q x ≠ g.q d ∧ g.q d = g.q c) ∨
  (g.q x = g.q d ∧ g.p x ≠ g.p d ∧ g.p d = g.p c)

lemma corner (f : Frame g I) (ix : x ∈ I) (id' : d ∈ I) (ic : c ∈ I)
    (xd : x ≠ d) (xc : x ≠ c) (n : Next g x d) (miss : ¬splitOff g.R x d c) :
    InCorner g x d c := by
  rcases n with p|q
  · obtain ⟨a,b,_⟩ := apart_of_share g (f.sub ix) (f.sub id') xd p (f.sub ic) xc miss
    exact .inl ⟨p,b,a⟩
  rw [← flip_R] at miss
  obtain ⟨a,b,_⟩ := apart_of_share g.flip (f.sub ix) (f.sub id') xd q (f.sub ic) xc miss
  exact .inr ⟨q,b,a⟩

lemma corner_spoke (h : InCorner g x d c) (n : ¬Parallel g d c) :
    Spoke g d x c ∨ Spoke g d c x := by
  unfold InCorner at h
  unfold Parallel at n
  unfold Spoke
  grind only

lemma opposite_types (h : InCorner g x d c) (l : InCorner g x z c) (n : ¬Parallel g d z) :
    ¬Next g d z ∧ ¬Parallel g d c := by
  unfold InCorner at h l
  unfold Parallel at n
  unfold Next Parallel
  grind only

lemma Fork.types (f : Frame g I) (k : Fork I g.R x y A B) (a : Close g x A)
    (ad : d ∈ A) (xd : x ≠ d) (bc : c ∈ B) (xc : x ≠ c) :
    InCorner g x d c :=
  corner f (k.a.sub k.ax) (k.a.sub ad) (k.b.sub bc) xd xc (a _ ad) (k.joint d ad xd c bc xc)

lemma Fork.labels (f : Frame g I) (k : Fork I g.R x y A B) (a : Close g x A)
    (bc : c ∈ B) (xc : x ≠ c) : ∀ d ∈ A, g.p d = g.p x ∨ g.p d = g.p c := by
  intro d ad
  by_cases xd : x = d
  · exact Or.inl (congrArg _ xd.symm)
  exact (k.types f a ad xd bc xc).elim (fun h => Or.inl h.1.symm) (fun h => Or.inr h.2.2)

lemma close_of_miss (f : Frame g I) (m : Fork I g.R d x C T) (ix : x ∈ I) (ic : c ∈ I)
    (hc : c ∉ C) (ht : c ∉ T) (h : InCorner g x d c) (n : ¬Parallel g d c) :
    Close g d C ∨ Close g d T := by
  rcases corner_spoke h n with a|a
  · exact need_close f m ix ic a m.ay m.by' hc ht
  · exact need_close f m ic ix a hc ht m.ay m.by'

end TwoFamilies

open Finset
namespace TwoFamilies
variable {D I U V A B C T : Block} {H P Q R F G : Family} {x y z w : ℕ}
variable {g : Net}

variable {c d : ℕ}

-- Follow a side all of whose points are adjacent to its center. The
-- next centered side uses only two first-partition labels of the old side.
lemma successor (f : Frame g I) (k : Fork I g.R x y A B) (a : Close g x A)
    (ad : d ∈ A) (xd : x ≠ d) :
    ∃ z ∈ A, ¬Next g d z ∧ ∃ T C, Fork I g.R d x T C ∧ Close g d T ∧
      ∀ i ∈ T, g.p i = g.p d ∨ g.p i = g.p z := by
  obtain ⟨c,bc,xc⟩ := f.pin k.b k.bx
  obtain ⟨C,T,m,hc,ht,s⟩ := descend f k ad xd (a _ ad) bc xc
  obtain ⟨z,cz,dz⟩ := f.pin m.a m.ax
  have xz : x ≠ z := fun e => m.ay (e.symm ▸ cz)
  have h := k.types f a ad xd bc xc
  have q := k.types f a (s cz) xz bc xc
  obtain ⟨ndz,ndc⟩ := opposite_types h q (m.nonparallel f cz dz)
  have t := (close_of_miss f m (k.a.sub k.ax) (k.b.sub bc) hc ht h ndc).resolve_left
    (fun l => ndz (l _ cz))
  exact ⟨z,s cz,ndz,T,C,m.swap,t,m.swap.labels f t cz dz⟩

def Avoid (g : Net) (I : Block) (w x : ℕ) := ∃ y A B,
  Fork I g.R x y A B ∧ Close g x A ∧ ∀ i ∈ A, g.p i ≠ g.p w

lemma center_row (f : Frame g I) (a : Avoid g I w x) :
    ∃ U ∈ g.R, ∃ A, Twin I A U ∧ A ⊆ I ∧ x ∈ A ∧ w ∉ A ∧ Close g x A ∧
      (∀ d ∈ A, Close g d A → x = d) ∧ ∀ d ∈ A, Avoid g I w d := by
  obtain ⟨y,A,B,k,t,h⟩ := a
  obtain ⟨U,hu,u⟩ := k.a.row
  refine ⟨U,hu,A,u,k.a.sub,k.ax,fun v => h w v rfl,t,?_,?_⟩
  · intro d ad cd
    by_contra xd
    obtain ⟨z,az,nz,_⟩ := successor f k t ad xd
    exact nz (cd z az)
  intro d ad
  by_cases xd : x = d
  · subst d; exact ⟨y,A,B,k,t,h⟩
  obtain ⟨z,az,_,T,C,m,ct,r⟩ := successor f k t ad xd
  exact ⟨x,T,C,m,ct,fun i hi eq => (r i hi).elim
    (fun v => h d ad (v.symm.trans eq)) (fun v => h z az (v.symm.trans eq))⟩

lemma orient_eq (a : A ⊆ I) (b : B ⊆ I) (aw : w ∉ A) (bw : w ∉ B)
    (iw : w ∈ I) (u : Twin I A U) (v : Twin I B U) : A = B := by
  ext i
  by_cases hi : i ∈ I
  · have e := (u.agree hi iw).trans (v.agree hi iw).symm
    simpa [aw,bw,not_iff_not] using e
  exact iff_of_false (fun h => hi (a h)) (fun h => hi (b h))

end TwoFamilies

open Finset
namespace TwoFamilies
variable {D I U V A B C T : Block} {H P Q R F G : Family} {x y z w : ℕ}
variable {g : Net}

lemma closed_impossible (f : Frame g I) (iw : w ∈ I) (ix : x ∈ I)
    (hx : Avoid g I w x) : False := by
  classical
  let W := I.filter (Avoid g I w)
  have s : W ⊆ I := filter_subset _ _
  have wx : x ∈ W := mem_filter.mpr ⟨ix,hx⟩
  have aw : w ∉ W := by
    intro hw
    obtain ⟨y,A,B,k,_,h⟩ := (mem_filter.mp hw).2
    exact h w k.ax rfl
  have pick (i : ℕ) (hi : i ∈ W) :
      ∃ U, U ∈ g.R ∧ ∃ A, Twin I A U ∧ A ⊆ I ∧ i ∈ A ∧ w ∉ A ∧ Close g i A ∧
      (∀ d ∈ A, Close g d A → i = d) ∧ A ⊆ W := by
    obtain ⟨U,hu,A,u,a,t,v,c,m,b⟩ := center_row f (mem_filter.mp hi).2
    exact ⟨U,hu,A,u,a,t,v,c,m,fun j hj => mem_filter.mpr ⟨a hj,b j hj⟩⟩
  choose! r hr using pick
  apply (f.thin s ⟨x,wx⟩).not_ge
  refine card_le_card_of_injOn r ?_ ?_
  · intro i hi
    obtain ⟨hu,A,u,_,a,_,_,_,b⟩ := hr i hi
    exact frozen hu u b a (s hi) iw aw
  intro i hi j hj e
  obtain ⟨_,A,u,a,_,aw,_,m,_⟩ := hr i hi
  obtain ⟨_,B,v,b,bj,bw,c,_⟩ := hr j hj
  rw [e] at u
  have t := orient_eq a b aw bw iw u v
  subst B
  exact m j bj c

lemma no_close (f : Frame g I) (k : Fork I g.R x y A B) : ¬Close g x A := by
  intro t
  obtain ⟨c,bc,xc⟩ := f.pin k.b k.bx
  obtain ⟨w,iw,wx,wc⟩ := (frame_connected f).third f.sub x c
  refine closed_impossible f iw (k.a.sub k.ax) ⟨y,A,B,k,t,?_⟩
  intro i ai e
  exact (k.labels f t bc xc i ai).elim (fun a => wx (e.symm.trans a)) (fun b => wc (e.symm.trans b))

lemma blind (f : Frame g I) (ix : x ∈ I) (iy : y ∈ I) (iz : z ∈ I)
    (xy : x ≠ y) (xz : x ≠ z) (n : Next g x y) (bad : ¬splitOff g.R x y z) :
    Parallel g y z := by
  by_contra p
  obtain ⟨C,T,m,hc,ht⟩ := receive f ix iy iz xy xz n bad
  exact (close_of_miss f m ix iz hc ht (corner f ix iy iz xy xz n bad) p).elim
    (no_close f m) (no_close f m.swap)

lemma no_next (f : Frame g I) (k : Fork I g.R x y A B) (az : z ∈ A)
    (xz : x ≠ z) : ¬Next g x z := by
  intro h
  apply no_close f k.swap
  intro i bi
  by_cases xi : x = i
  · exact Or.inl (congrArg _ xi)
  have p := blind f (k.a.sub k.ax) (k.a.sub az) (k.b.sub bi) xz xi h (k.joint z az xz i bi xi)
  exact h.imp (fun e => e.trans p.1) (fun e => e.trans p.2)

end TwoFamilies

open Finset
namespace TwoFamilies
variable {D I U V A B C T : Block} {H P Q R F G : Family} {x y z w : ℕ}
variable {g : Net}

lemma no_fork {t : ℕ} (f : Frame g I) (iy : y ∈ I) (iz : z ∈ I)
    (sp : Spoke g x y z) (k : Fork I g.R x t A B) : False := by
  have xy : x ≠ y := fun e => sp.2.1 (congrArg _ e)
  have xz : x ≠ z := fun e => sp.2.2.2 (congrArg _ e)
  have a : Next g x y := Or.inl sp.1
  have b : Next g x z := Or.inr sp.2.2.1
  exact (need_close f k iy iz sp (fun h => no_next f k h xy a)
    (fun h => no_next f k.swap h xy a) (fun h => no_next f k h xz b)
    (fun h => no_next f k.swap h xz b)).elim (no_close f k) (no_close f k.swap)

lemma blind_mate {t : ℕ} (f : Frame g I) (ix : x ∈ I) (iy : y ∈ I) (iz : z ∈ I)
    (sp : Spoke g x y z) (it : t ∈ I) (xt : x ≠ t) (n : Next g x t) :
    ∃ u ∈ I, x ≠ u ∧ Parallel g t u ∧ ¬splitOff g.R x t u := by
  have b : ¬clean I g.R x t := by
    intro h
    obtain ⟨A,B,k⟩ := branches f ix it xt h
    exact no_fork f iy iz sp k
  unfold clean at b
  push Not at b
  obtain ⟨u,iu,xu,m⟩ := b
  exact ⟨u,iu,xu,blind f ix it iu xt xu n m,m⟩

lemma exchange (h : splitOff R x y z) : splitOff R x z y := by
  obtain ⟨U,hu,u⟩ := h
  exact ⟨U,hu,by unfold iso at *;grind only⟩

lemma from_apart (f : Frame g I) (ix : x ∈ I) (iy : y ∈ I) (iz : z ∈ I)
    (xy : x ≠ y) (xz : x ≠ z) (ny : Next g x y) (ne : g.p y ≠ g.p z) :
    splitOff g.R x y z :=
  Classical.byContradiction fun h => ne (blind f ix iy iz xy xz ny h).1

lemma two_tips (f : Frame g I) (a : Tip I g.R x w A) (b : Tip I g.R x w B)
    (iw : w ∈ I) (n : A ≠ B) (h : splitOff g.R x w z) : z ∉ A ∨ z ∉ B := by
  obtain ⟨C,c,cz⟩ := tip (a.sub a.atx) h
  by_cases ac : A = C
  · exact Or.inl (ac.symm ▸ cz)
  by_cases bc : B = C
  · exact Or.inr (bc.symm ▸ cz)
  exact (no_triangle g f.sub a.toSide b.toSide c.toSide
    (a.cross b iw n) (a.cross c iw ac) (b.cross c iw bc)).elim

end TwoFamilies

open Finset
namespace TwoFamilies
variable {D I U V A B C T : Block} {H P Q R F G : Family} {x y z w : ℕ}
variable {g : Net}

variable {u v : ℕ}

lemma missing_symm (h : ¬splitOff R x y z) : ¬splitOff R x z y :=
  fun e => h (exchange e)

lemma diamond (f : Frame g I) (a : Tip I g.R x w A) (b : Tip I g.R x w B)
    (iw : w ∈ I) (iy : y ∈ I) (iu : u ∈ I) (iz : z ∈ I) (iv : v ∈ I)
    (m : ¬splitOff g.R x y u) (n : ¬splitOff g.R x z v)
    (ay : y ∉ A) (bu : u ∉ B) (az : z ∉ A) (bv : v ∉ B)
    (h : splitOff g.R x y v) : False := by
  have ix := a.sub a.atx
  obtain ⟨C,c,cx,cy,cv⟩ := side_of_iso ix h
  have au := a.toSide.miss a.atx iy iu m ay
  have av := a.toSide.miss a.atx iz iv n az
  have by' := b.toSide.miss b.atx iu iy (missing_symm m) bu
  have bz := b.toSide.miss b.atx iv iz (missing_symm n) bv
  have cu := c.miss cx iy iu m cy
  have cz := c.miss cx iv iz (missing_symm n) cv
  exact no_triangle g f.sub a.toSide b.toSide c
    (quad ix iu iy iw a.atx b.atx au bu ay by' a.off b.off)
    (quad ix iv iz iy a.atx cx av cv az cz ay cy)
    (quad ix iy iu iv b.atx cx by' cy bu cu bv cv)

lemma no_spoke (f : Frame g I) (ix : x ∈ I) (iy : y ∈ I) (iz : z ∈ I)
    (sp : Spoke g x y z) : False := by
  have xy : x ≠ y := fun e => sp.2.1 (congrArg _ e)
  have xz : x ≠ z := fun e => sp.2.2.2 (congrArg _ e)
  have ny : Next g x y := Or.inl sp.1
  have nz : Next g x z := Or.inr sp.2.2.1
  obtain ⟨u,iu,xu,pu,m⟩ := blind_mate f ix iy iz sp iy xy ny
  obtain ⟨v,iv,xv,pv,n⟩ := blind_mate f ix iy iz sp iz xz nz
  obtain ⟨w,iw,wx,wz⟩ := (frame_connected f).third f.sub x z
  have xw : x ≠ w := fun e => wx (congrArg _ e.symm)
  have nu : Next g x u := Or.inl (sp.1.trans pu.1)
  have nv : Next g x v := Or.inr (sp.2.2.1.trans pv.2)
  have yw : g.p y ≠ g.p w := fun e => wx (sp.1.trans e).symm
  have uw : g.p u ≠ g.p w := fun e => yw (pu.1.trans e)
  have vw : g.p v ≠ g.p w := fun e => wz (pv.1.trans e).symm
  obtain ⟨A,a,ay⟩ := tip ix (exchange (from_apart f ix iy iw xy xw ny yw))
  obtain ⟨B,b,bu⟩ := tip ix (exchange (from_apart f ix iu iw xu xw nu uw))
  have ne : A ≠ B := fun e => bu (e ▸ a.toSide.miss a.atx iy iu m ay)
  have zz := two_tips f a b iw ne (exchange (from_apart f ix iz iw xz xw nz wz.symm))
  have vv := two_tips f a b iw ne (exchange (from_apart f ix iv iw xv xw nv vw))
  have yz : g.p y ≠ g.p z := fun e => sp.2.2.2 (sp.1.trans e)
  have yv : g.p y ≠ g.p v := fun e => yz (e.trans pv.1.symm)
  rcases zz with az|bz
  · have av := a.toSide.miss a.atx iz iv n az
    exact diamond f a b iw iy iu iz iv m n ay bu az (vv.resolve_left (not_not.mpr av))
      (from_apart f ix iy iv xy xv ny yv)
  have bv := b.toSide.miss b.atx iz iv n bz
  exact diamond f a b iw iy iu iv iz m (missing_symm n) ay bu (vv.resolve_right (not_not.mpr bv)) bz
    (from_apart f ix iy iz xy xz ny yz)

end TwoFamilies

open Finset
namespace TwoFamilies
variable {D I U V A B C T : Block} {H P Q R F G : Family} {x y z w : ℕ}
variable {g : Net}

-- A connected incidence graph with at least three labels of each type
-- cannot be a union of stars, even allowing parallel edges.
lemma nested (f : Frame g I) (ix : x ∈ I) (iy : y ∈ I) (p : g.p x = g.p y) :
    g.q x = g.q y := by
  by_contra q
  let family := fun U => ∃ i ∈ I, g.p i = g.p x ∧ g.q i = U
  refine (frame_connected f).two f.sub ix x family ?_
  intro j hj
  rw [or_self]
  constructor
  · exact fun h => ⟨j,hj,h,rfl⟩
  rintro ⟨i,hi,e,a⟩
  by_contra n
  have ne : g.p i ≠ g.p j := fun t => n (t.symm.trans e)
  by_cases b : g.q i = g.q x
  · exact no_spoke f hi iy hj ⟨e.trans p,fun h => q (b.symm.trans h),a,ne⟩
  exact no_spoke f hi ix hj ⟨e,b,a,ne⟩

lemma impossible (g : Net) : False := by
  obtain ⟨I,f⟩ := frame g
  obtain ⟨x,ix⟩ := card_pos.mp (show 0 < I.card by have := f.big; omega)
  refine (frame_connected f).two f.sub ix x (fun U => U = g.q x) ?_
  intro i hi
  rw [or_self]
  exact ⟨nested f hi ix,nested f.flip hi ix⟩

lemma labels (p : Part D P) : ∃ f : ℕ → Block, ∀ i ∈ D, f i ∈ P ∧ i ∈ f i := by
  have h : ∀ i ∈ D, ∃ U ∈ P, i ∈ U := fun i hi => (p.unique i hi).exists
  choose! f hf using h
  exact ⟨f,hf⟩

/-- No robust deck of at most n+4 rows on n ≥ 40 points can contain
    two disjoint subfamilies that both partition the domain into ≥3 cells. -/
theorem two_partitions (large : 40 ≤ D.card) (dom : H ⊆ D.powerset)
    (size : H.card ≤ D.card + 4) (a : P ⊆ H) (b : Q ⊆ H) (p : Part D P)
    (q : Part D Q) (n : Disjoint P Q) : ¬ Robust D H := by
  intro safe
  obtain ⟨u,hu⟩ := labels p
  obtain ⟨v,hv⟩ := labels q
  exact impossible ⟨D,H,P,Q,u,v,⟨by omega,size,dom,safe,a,b,n,p,q⟩,large,hu,hv⟩

end TwoFamilies

theorem Conjectures.TriangleLogSaving.Jx06 : (open scoped Classical in
let good := fun (D : Finset ℕ) (w : ℕ → ℝ) =>
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
let robust := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ E ∈ H, ∀ w v : ℕ → ℝ, good D w → good D v →
    (∀ U ∈ H.erase E, sq D U w = sq D U v) → ∀ i ∈ D, w i = v i
let D := Finset.range 171
let partition := fun P : Finset (Finset ℕ) =>
  3 ≤ P.card ∧ ∅ ∉ P ∧ ∀ x ∈ D, ∃! U, U ∈ P ∧ x ∈ U
∀ H : Finset (Finset ℕ), H ⊆ D.powerset → H.card = 175 →
  ∀ P ⊆ H, ∀ Q ⊆ H, partition P → partition Q → Disjoint P Q → ¬ robust D H) := by
  intro good sq robust D partition H dom card P hp Q hq p q dis
  exact TwoFamilies.two_partitions (D := D) (by simp [D]) dom
    (by simp [card,D]) hp hq ⟨p.1,p.2.1,p.2.2⟩ ⟨q.1,q.2.1,q.2.2⟩ dis
