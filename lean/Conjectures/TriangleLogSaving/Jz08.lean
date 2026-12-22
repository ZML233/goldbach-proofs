import Mathlib
open Finset
namespace BalancedCuts

-- Basic formulas and the dimension lemma follow the argument of Jx06.
abbrev Block := Finset ℕ
abbrev Family := Finset Block
abbrev Signal := ℕ → ℝ

def read (D U : Block) (w : Signal) := ∑ x ∈ D, if x ∈ U then -w x else w x


variable {D U V : Block} {H F : Family} {x : ℕ}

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


def Cross (D U V : Block) :=
  (D ∩ U ∩ V).Nonempty ∧ ((D ∩ U) \ V).Nonempty ∧
  ((D ∩ V) \ U).Nonempty ∧ (D \ (U ∪ V)).Nonempty

def Full (D : Block) (F : Family) :=
  ∀ d : Signal, (∀ U ∈ F, read D U d = 0) → ∀ x ∈ D, d x = 0

def Split (D U : Block) := (D ∩ U).Nonempty ∧ (D \ U).Nonempty
def Opp (x y : ℕ) (U : Block) := (y ∈ U ↔ x ∉ U)

lemma zero_iff (m : Signal) : read D U m = 0 ↔ 2 * (∑ x ∈ D ∩ U, m x) = ∑ x ∈ D, m x := by
  rw [read_eq,sum_ite_mem,sub_eq_zero,eq_comm]

lemma read_scale (D U : Block) (m : Signal) (c : ℝ) :
    read D U (fun i => c * m i) = c * read D U m := by
  unfold read
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by split <;> ring

lemma perturb {m : Signal} (pos : ∀ x ∈ D, 0 < m x)
    (bal : ∀ U ∈ F, read D U m = 0)
    (safe : ∀ w v : Signal, (∀ x ∈ D, 0 < w x ∧ 0 < v x) →
      (∀ U ∈ H, read D U w ^ 2 = read D U v ^ 2) → ∀ x ∈ D, w x = v x) :
    Full D (H \ F) := by
  intro d hd x hx
  let g := fun i => |d i| / m i
  obtain ⟨j,hj,hg⟩ := D.exists_max_image g ⟨x,hx⟩
  let u := fun i => (g j + 1) * m i
  have hu (i) (hi : i ∈ D) : |d i| < u i :=
    (div_lt_iff₀ (pos i hi)).mp ((hg i hi).trans_lt (lt_add_one _))
  have e := safe (u+d) (u-d) (fun i hi => by
    simp only [Pi.add_apply,Pi.sub_apply]
    constructor <;> linarith [(abs_lt.mp (hu i hi)).1,(abs_lt.mp (hu i hi)).2]) (by
      intro U hU
      rw [read_add,read_sub]
      by_cases p : U ∈ F
      · rw [show read D U u = 0 by exact (read_scale _ _ m (g j + 1)).trans (by rw [bal U p,mul_zero])]
        ring
      · rw [hd U (mem_sdiff.mpr ⟨hU,p⟩)]
        ring) x hx
  simp only [Pi.add_apply,Pi.sub_apply] at e
  linarith
end BalancedCuts

open Finset
namespace BalancedCuts
variable {D U V : Block} {H F : Family} {x : ℕ}

lemma oppositePair (hx : x ∈ D) (p : Split D U) (h : Cross D U V ∨ D ∩ U = D \ V) :
    ∃ y ∈ D, Opp x y U ∧ Opp x y V := by
  rcases h with ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,d,hd⟩ | h
  · simp only [mem_sdiff,mem_inter,mem_union,not_or] at ha hb hc hd
    by_cases u : x ∈ U <;> by_cases v : x ∈ V
    · exact ⟨d,hd.1,by simp [Opp,u,hd.2.1],by simp [Opp,v,hd.2.2]⟩
    · exact ⟨c,hc.1.1,by simp [Opp,u,hc.2],by simp [Opp,v,hc.1.2]⟩
    · exact ⟨b,hb.1.1,by simp [Opp,u,hb.1.2],by simp [Opp,v,hb.2]⟩
    · exact ⟨a,ha.1.1,by simp [Opp,u,ha.1.2],by simp [Opp,v,ha.2]⟩
  · have eq (a) (ha : a ∈ D) : a ∈ U ↔ a ∉ V := by
      have f : a ∈ D ∩ U ↔ a ∈ D \ V := by rw [h]
      simpa [ha] using f
    obtain ⟨⟨a,ha⟩,b,hb⟩ := p
    obtain ⟨ad,au⟩ := mem_inter.mp ha
    obtain ⟨bd,bu⟩ := mem_sdiff.mp hb
    by_cases t : x ∈ U
    · exact ⟨b,bd,by simp [Opp,t,bu],by unfold Opp;have := eq x hx;have := eq b bd; tauto⟩
    exact ⟨a,ad,by simp [Opp,t,au],by unfold Opp;have := eq x hx;have := eq a ad; tauto⟩

lemma oppositeSmall (hx : x ∈ D) (n : F.card ≤ 2) (p : ∀ U ∈ F, Split D U)
    (q : ∀ U ∈ F, ∀ V ∈ F, U ≠ V → Cross D U V ∨ D ∩ U = D \ V) :
    ∃ y ∈ D, ∀ U ∈ F, Opp x y U := by
  have a : F.card = 0 ∨ F.card = 1 ∨ F.card = 2 := by omega
  rcases a with a|a|a
  · exact ⟨x,hx,by simp [card_eq_zero.mp a]⟩
  · obtain ⟨U,rfl⟩ := card_eq_one.mp a
    obtain ⟨⟨a,ha⟩,b,hb⟩ := p U (by simp)
    by_cases t : x ∈ U
    · exact ⟨b,(mem_sdiff.mp hb).1,by simp [Opp,t,(mem_sdiff.mp hb).2]⟩
    · exact ⟨a,(mem_inter.mp ha).1,by simp [Opp,t,(mem_inter.mp ha).2]⟩
  · obtain ⟨U,V,h,rfl⟩ := card_eq_two.mp a
    obtain ⟨y,hy,a,b⟩ := oppositePair hx (p U (by simp)) (q U (by simp) V (by simp) h)
    exact ⟨y,hy,by simp [a,b]⟩

def Mass (D : Block) (F : Family) :=
  ∃ m : Signal, (∀ x ∈ D, 0 < m x) ∧ ∀ U ∈ F, read D U m = 0

lemma combine (p : ∀ x ∈ D, ∃ m : Signal, 0 < m x ∧ (∀ i ∈ D, 0 ≤ m i) ∧
    ∀ U ∈ F, read D U m = 0) : Mass D F := by
  choose! m h using p
  refine ⟨fun i => ∑ x ∈ D, m x i,?_,?_⟩
  · exact fun i hi => sum_pos' (fun x hx => (h x hx).2.1 i hi) ⟨i,hi,(h i hi).1⟩
  intro U hU
  have e : read D U (fun i => ∑ x ∈ D, m x i) = ∑ x ∈ D, read D U (m x) := by
    unfold read
    rw [sum_comm (s:=D) (t:=D) (f:=fun x i => if i ∈ U then -m x i else m x i)]
    exact sum_congr rfl fun i _ => by by_cases a : i ∈ U <;> simp [a]
  exact e.trans (sum_eq_zero fun x hx => (h x hx).2.2 _ hU)

lemma twoMass (hx : x ∈ D) {y : ℕ} (hy : y ∈ D) (a : ∀ U ∈ F, Opp x y U) :
    ∃ m : Signal, 0 < m x ∧ (∀ i ∈ D, 0 ≤ m i) ∧ ∀ U ∈ F, read D U m = 0 := by
  refine ⟨unitAt x 1 + unitAt y 1,?_,?_,?_⟩
  · simp only [Pi.add_apply,unitAt,ite_true]
    split <;> norm_num
  · exact fun i _ => add_nonneg (ite_nonneg zero_le_one le_rfl) (ite_nonneg zero_le_one le_rfl)
  · intro U hU
    rw [read_add,pulse hx,pulse hy]
    simp only [show y ∈ U ↔ x ∉ U from a U hU]
    by_cases t : x ∈ U <;> norm_num [t]

lemma threeMass (n : F.card ≤ 3) (p : ∀ U ∈ F, Split D U)
    (q : ∀ U ∈ F, ∀ V ∈ F, U ≠ V → Cross D U V ∨ D ∩ U = D \ V) :
    Mass D F := by
  refine combine fun x hx => ?_
  by_cases op : ∃ y ∈ D, ∀ U ∈ F, Opp x y U
  · obtain ⟨y,hy,t⟩ := op
    exact twoMass hx hy t
  have s : F.card = 3 := by
    by_contra hn
    exact op (oppositeSmall hx (by omega) p q)
  have get (U) (hu : U ∈ F) :
      ∃ y ∈ D, (y ∈ U ↔ x ∈ U) ∧ ∀ V ∈ F, U ≠ V → Opp x y V := by
    obtain ⟨y,hy,h⟩ := oppositeSmall (F:=F.erase U) hx
      (by rw [card_erase_of_mem hu,s])
      (fun _ hv => p _ (mem_of_mem_erase hv))
      (fun _ hv _ ht => q _ (mem_of_mem_erase hv) _ (mem_of_mem_erase ht))
    refine ⟨y,hy,?_,fun V hv e => h V (mem_erase.mpr ⟨e.symm,hv⟩)⟩
    by_contra hn
    apply op
    refine ⟨y,hy,fun V hv => ?_⟩
    by_cases e : V = U
    · subst V;unfold Opp;tauto
    exact h V (mem_erase.mpr ⟨e,hv⟩)
  obtain ⟨A,B,C,ab,ac,bc,rfl⟩ := card_eq_three.mp s
  have ha : A ∈ ({A,B,C} : Family) := by simp
  have hb : B ∈ ({A,B,C} : Family) := by simp
  have hc : C ∈ ({A,B,C} : Family) := by simp
  obtain ⟨a,ad,ae,g⟩ := get _ ha
  obtain ⟨b,bd,be,j⟩ := get _ hb
  obtain ⟨c,cd,ce,k⟩ := get _ hc
  refine ⟨unitAt x 1 + unitAt a 1 + unitAt b 1 + unitAt c 1,?_,?_,?_⟩
  · simp only [Pi.add_apply,unitAt,ite_true]
    split_ifs <;> norm_num
  · have pos (t i : ℕ) : 0 ≤ unitAt t 1 i := ite_nonneg zero_le_one le_rfl
    exact fun i _ => add_nonneg (add_nonneg (add_nonneg (pos _ _) (pos _ _)) (pos _ _)) (pos _ _)
  intro U hU
  rw [read_add,read_add,read_add,pulse hx,pulse ad,pulse bd,pulse cd]
  simp only [mem_insert,mem_singleton] at hU
  rcases hU with rfl|rfl|rfl
  · simp only [ae,show b ∈ U ↔ x ∉ U from j _ ha ab.symm,show c ∈ U ↔ x ∉ U from k _ ha ac.symm]
    by_cases t : x ∈ U <;> norm_num [t]
  · simp only [be,show a ∈ U ↔ x ∉ U from g _ hb ab,show c ∈ U ↔ x ∉ U from k _ hb bc.symm]
    by_cases t : x ∈ U <;> norm_num [t]
  · simp only [ce,show a ∈ U ↔ x ∉ U from g _ hc ac,show b ∈ U ↔ x ∉ U from j _ hc bc]
    by_cases t : x ∈ U <;> norm_num [t]
end BalancedCuts

open Finset
namespace BalancedCuts
variable {D U V : Block} {H F : Family} {x : ℕ}

section geometry
variable {m : Signal}
def Half (D : Block) (m : Signal) (A : Block) :=
  A ⊆ D ∧ 2 * (∑ x ∈ A, m x) = ∑ x ∈ D, m x

lemma halves (e : read D U m = 0) : Half D m (D ∩ U) ∧ Half D m (D \ U) := by
  have h := (zero_iff m).mp e
  refine ⟨⟨inter_subset_left,h⟩,sdiff_subset,?_⟩
  have g := sum_sdiff (f:=m) (show D ∩ U ⊆ D from inter_subset_left)
  rw [sdiff_inter_self_left] at g
  linarith

lemma meets (pos : ∀ x ∈ D, 0 < m x) (a : Half D m U) (b : Half D m V)
    (h : U ≠ D \ V) : ∃ x ∈ U, x ∈ V := by
  by_contra! bad
  have h1 : U ⊆ D \ V := fun x hx => mem_sdiff.mpr ⟨a.1 hx,bad x hx⟩
  have h2 : U ⊂ D \ V := ⟨h1,fun z => h (Subset.antisymm h1 z)⟩
  obtain ⟨x,hx,hn⟩ := (ssubset_iff_of_subset h1).mp h2
  have ht : 0 < ∑ y ∈ (D \ V) \ U, m y := sum_pos
    (fun y hy => pos y (mem_sdiff.mp (mem_sdiff.mp hy).1).1) ⟨x,mem_sdiff.mpr ⟨hx,hn⟩⟩
  linarith only [ht,sum_sdiff (f:=m) h1,sum_sdiff (f:=m) b.1,a.2,b.2]

lemma classify (pos : ∀ x ∈ D, 0 < m x) (hu : read D U m = 0) (hv : read D V m = 0) :
    Cross D U V ∨ D ∩ U = D ∩ V ∨ D ∩ U = D \ V := by
  by_cases e : D ∩ U = D ∩ V
  · exact Or.inr (Or.inl e)
  by_cases g : D ∩ U = D \ V
  · exact Or.inr (Or.inr g)
  obtain ⟨u,w⟩ := halves hu
  obtain ⟨v,t⟩ := halves hv
  have r (A : Block) : D \ (D ∩ A) = D \ A := by ext;simp
  have s (A : Block) : D \ (D \ A) = D ∩ A := by ext;simp
  obtain ⟨a,p,q⟩ := meets pos u v (by rw [r]; exact g)
  obtain ⟨b,i,j⟩ := meets pos u t (by rw [s]; exact e)
  obtain ⟨c,k,l⟩ := meets pos v w (by rw [s]; exact Ne.symm e)
  obtain ⟨d,y,z⟩ := meets pos w t (by
    rw [s]
    intro a
    have := congrArg (fun X => D \ X) a
    exact g (by simpa only [s,r] using this))
  exact Or.inl ⟨⟨a,mem_inter.mpr ⟨p,(mem_inter.mp q).2⟩⟩,
    ⟨b,mem_sdiff.mpr ⟨i,(mem_sdiff.mp j).2⟩⟩,⟨c,mem_sdiff.mpr ⟨k,(mem_sdiff.mp l).2⟩⟩,
    d,mem_sdiff.mpr ⟨(mem_sdiff.mp y).1,fun o => (mem_union.mp o).elim
      (mem_sdiff.mp y).2 (mem_sdiff.mp z).2⟩⟩

lemma split_of (ne : D.Nonempty) (pos : ∀ x ∈ D, 0 < m x) (u : read D U m = 0) :
    Split D U := by
  have p (A : Block) (h : Half D m A) : A.Nonempty := by
    by_contra! t
    have a := h.2
    rw [t,sum_empty,mul_zero] at a
    exact (sum_pos pos ne).ne a
  exact ⟨p _ (halves u).1,p _ (halves u).2⟩
end geometry
end BalancedCuts

open Finset
namespace BalancedCuts
variable {D U V : Block} {H F : Family} {x : ℕ}

def FourFree (D : Block) (H : Family) :=
  ¬ ∃ W ∈ H.powerset, W.card = 4 ∧ ∃ m : Signal, (∀ x ∈ D, 0 < m x) ∧
    ∀ U ∈ W, 2 * (∑ x ∈ U, m x) = ∑ x ∈ D, m x

def Strict (D : Block) (H : Family) :=
  ∀ E ∈ H, ∀ w v : Signal, (∀ x ∈ D, 0 < w x ∧ 0 < v x) →
    (∀ U ∈ H.erase E, read D U w ^ 2 = read D U v ^ 2) → ∀ x ∈ D, w x = v x

lemma fourFree (ne : D.Nonempty) (dom : H ⊆ D.powerset)
    (size : H.card ≤ D.card + 4) (safe : Strict D H) : FourFree D H := by
  rintro ⟨W,hW,hw,m,pos,g⟩
  have sub := mem_powerset.mp hW
  have b : ∀ U ∈ W, read D U m = 0 := by
    intro U hU
    rw [zero_iff,inter_eq_right.mpr (mem_powerset.mp (dom (sub hU)))]
    exact g U hU
  obtain ⟨E,he,t⟩ : ∃ E ∈ H, ((H.erase E) \ W).card < D.card := by
    by_cases e : W = H
    · obtain ⟨E,h⟩ := card_pos.mp (show 0 < H.card by rw [← e,hw];decide)
      refine ⟨E,h,?_⟩
      rw [e,sdiff_eq_empty_iff_subset.mpr (erase_subset _ _),card_empty]
      exact card_pos.mpr ne
    · obtain ⟨E,he,hn⟩ := (ssubset_iff_of_subset sub).mp
        ⟨sub,fun h => e (Subset.antisymm sub h)⟩
      have s : W ⊆ H.erase E := fun i hi => mem_erase.mpr ⟨fun u => hn (u ▸ hi),sub hi⟩
      have f := card_sdiff_add_card_eq_card s
      rw [card_erase_of_mem he] at f
      exact ⟨E,he,by omega⟩
  obtain ⟨d,⟨i,hi,v⟩,hd⟩ := null_read t
  exact v (perturb pos b (safe E he) d hd i hi)

lemma activeSmall (dom : H ⊆ D.powerset) (h : FourFree D H)
    (sub : F ⊆ H) (g : Mass D F) : F.card ≤ 3 := by
  by_contra! t
  obtain ⟨W,hw,c⟩ := exists_subset_card_eq (show 4 ≤ F.card by omega)
  obtain ⟨m,p,b⟩ := g
  apply h
  refine ⟨W,mem_powerset.mpr (hw.trans sub),c,m,p,fun U hu => ?_⟩
  have a := (zero_iff _).mp (b U (hw hu))
  rwa [inter_eq_right.mpr (mem_powerset.mp (dom (sub (hw hu))))] at a

-- The upper budget suffices, and any nonempty domain works.
theorem criterion (ne : D.Nonempty) (dom : H ⊆ D.powerset) (size : H.card ≤ D.card + 4) :
    Strict D H ↔ (FourFree D H ∧ ∀ E ∈ H, ∀ F ∈ (H.erase E).powerset, F.card ≤ 3 →
      (∀ U ∈ F, U ≠ ∅ ∧ U ≠ D) →
      (∀ U ∈ F, ∀ V ∈ F, U ≠ V → Cross D U V ∨ U = D \ V) →
      Full D (H.erase E \ F)) := by
  classical
  constructor
  · intro safe
    refine ⟨fourFree ne dom size safe,?_⟩
    intro E he F hF n a b
    have sub (U) (u : U ∈ F) : U ⊆ D :=
      mem_powerset.mp (dom (mem_of_mem_erase (mem_powerset.mp hF u)))
    obtain ⟨m,pos,bal⟩ := threeMass n (D:=D) (by
      intro U hu
      rw [Split,inter_eq_right.mpr (sub U hu)]
      refine ⟨nonempty_iff_ne_empty.mpr (a U hu).1,nonempty_iff_ne_empty.mpr ?_⟩
      intro g
      exact (a U hu).2 (Subset.antisymm (sub U hu) (sdiff_eq_empty_iff_subset.mp g))) (by
        intro U hu V hv d
        rw [inter_eq_right.mpr (sub U hu)]
        exact b U hu V hv d)
    exact perturb pos bal (safe E he)
  · rintro ⟨h,rank⟩ E he w v hp eq
    have pos : ∀ x ∈ D, 0 < (w+v) x := fun x hx => add_pos (hp x hx).1 (hp x hx).2
    let F := (H.erase E).filter (fun U => read D U (w+v) = 0)
    have s : F ⊆ H.erase E := filter_subset _ _
    have sub (U) (u : U ∈ F) : U ⊆ D := mem_powerset.mp (dom (mem_of_mem_erase (s u)))
    have bal (U) (u : U ∈ F) : read D U (w+v) = 0 := (mem_filter.mp u).2
    have n := activeSmall dom h (s.trans (erase_subset _ _)) ⟨w+v,pos,bal⟩
    have r := rank E he F (mem_powerset.mpr s) n (by
      intro U hu
      have p := split_of ne pos (bal U hu)
      rw [Split,inter_eq_right.mpr (sub U hu)] at p
      exact ⟨p.1.ne_empty,fun e => p.2.ne_empty (by simp [e])⟩) (by
        intro U hu V hv neq
        have t := classify pos (bal U hu) (bal V hv)
        rw [inter_eq_right.mpr (sub U hu),inter_eq_right.mpr (sub V hv)] at t
        exact t.imp_right fun o => o.resolve_left neq)
    have z : ∀ U ∈ H.erase E \ F, read D U (w-v) = 0 := by
      intro U hu
      obtain ⟨i,o⟩ := mem_sdiff.mp hu
      rw [read_sub,sub_eq_zero]
      apply (sq_eq_sq_iff_eq_or_eq_neg.mp (eq U i)).resolve_right
      exact fun e => o (mem_filter.mpr ⟨i,by rw [read_add,e,neg_add_cancel]⟩)
    exact fun x hx => sub_eq_zero.mp (r _ z x hx)
end BalancedCuts

open Finset BalancedCuts in
theorem Conjectures.TriangleLogSaving.Jz08 : (open scoped Classical in
let sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
let full := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ d : ℕ → ℝ, (∀ U ∈ H,
    (∑ x ∈ D, if x ∈ U then -d x else d x) = 0) → ∀ x ∈ D, d x = 0
let noFour := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ¬ ∃ W ∈ H.powerset, W.card = 4 ∧ ∃ m : ℕ → ℝ, (∀ x ∈ D, 0 < m x) ∧
    ∀ U ∈ W, 2 * (∑ x ∈ U, m x) = ∑ x ∈ D, m x
let crossOn := fun S U V : Finset ℕ =>
  (S ∩ U ∩ V).Nonempty ∧ ((S ∩ U) \ V).Nonempty ∧
  ((S ∩ V) \ U).Nonempty ∧ (S \ (U ∪ V)).Nonempty
∀ D : Finset ℕ, 3 ≤ D.card → ∀ H : Finset (Finset ℕ),
  H ⊆ D.powerset → H.card = D.card + 4 →
  ((∀ E ∈ H, ∀ w v : ℕ → ℝ, (∀ x ∈ D, 0 < w x ∧ 0 < v x) →
      (∀ U ∈ H.erase E, sq D U w = sq D U v) → ∀ x ∈ D, w x = v x) ↔
    (noFour D H ∧ ∀ E ∈ H, ∀ F ∈ (H.erase E).powerset, F.card ≤ 3 →
      (∀ U ∈ F, U ≠ ∅ ∧ U ≠ D) →
      (∀ U ∈ F, ∀ V ∈ F, U ≠ V → crossOn D U V ∨ U = D \ V) →
      full D (H.erase E \ F)))) := by
  intro sq full noFour crossOn D n H sub size
  exact criterion (card_pos.mp (by omega)) sub size.le
