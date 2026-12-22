import Mathlib
import Conjectures.TriangleLogSaving.Jz08
import Conjectures.TriangleLogSaving.Jy10

/- On each support use a maximal pairwise crossing family of balanced cuts.
The simultaneous orientation from Jy10 must saturate by averaging. At
saturation each point has another with the complementary incidence vector.
The perturbation and the smaller families use Jz08. -/
open Finset
namespace BalancedCuts
variable {D U V : Block} {H F : Family} {x : ℕ}

variable {K : Family} {W : Block}

def Pairwise (W : Block) (K : Family) :=
  ∀ U ∈ K, ∀ V ∈ K, U ≠ V → Cross W U V

def Represents (W : Block) (K F : Family) :=
  ∀ U ∈ F, ∃ V ∈ K, U ∩ W = V ∩ W ∨ U ∩ W = W \ V

def Oriented (W : Block) (K : Family) (f : Block → Block) :=
  ∀ U ∈ K, f U = U ∩ W ∨ f U = W \ U

def Shape (W : Block) (F : Family) :=
  ∃ K ∈ F.powerset, K.card ≤ 4 ∧
      (∀ U ∈ K, (U ∩ W).Nonempty ∧ (W \ U).Nonempty) ∧
      Pairwise W K ∧ Represents W K F ∧
      (K.card = 4 → ∃ f : Block → Block, Oriented W K f ∧
        ∀ x ∈ W, (K.filter fun U => x ∈ f U).card = 2)

lemma trace (g : Mass W F) : ∃ K ⊆ F, Pairwise W K ∧ Represents W K F := by
  classical
  let L := F.powerset.filter (Pairwise W)
  obtain ⟨K,hk,maxi⟩ := L.exists_max_image Finset.card
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [Pairwise]⟩⟩
  obtain ⟨ks,cr⟩ := mem_filter.mp hk
  have sub := mem_powerset.mp ks
  refine ⟨K,sub,cr,?_⟩
  obtain ⟨m,p,h⟩ := g
  intro U hu
  by_cases e : U ∈ K
  · exact ⟨U,e,Or.inl rfl⟩
  by_contra! bad
  have r (V) (hv : V ∈ K) : Cross W U V := by
    have a := classify p (h U hu) (h V (sub hv))
    rw [inter_comm W U,inter_comm W V] at a
    exact a.resolve_right fun z => z.elim (bad V hv).1 (bad V hv).2
  have t : Pairwise W (insert U K) := by
    intro a ha b hb ab
    rcases mem_insert.mp ha with rfl|i <;> rcases mem_insert.mp hb with rfl|j
    · exact (ab rfl).elim
    · exact r _ j
    · obtain ⟨p,q,s,t⟩ := r _ i
      exact ⟨by rw [inter_right_comm];exact p,s,q,by rw [union_comm];exact t⟩
    · exact cr _ i _ j ab
  have g := maxi (insert U K) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hu sub),t⟩)
  rw [card_insert_of_notMem e] at g
  omega

lemma twoEach {m : Signal} (p : ∀ x ∈ W, 0 < m x) (ne : W.Nonempty)
    (b : ∀ U ∈ K, read W U m = 0) (n : 4 ≤ K.card)
    {f : Block → Block} (o : Oriented W K f)
    (cap : ∀ x ∈ W, (K.filter fun U => x ∈ f U).card ≤ 2) :
    K.card = 4 ∧ ∀ x ∈ W, (K.filter fun U => x ∈ f U).card = 2 := by
  let count := fun x => (K.filter fun U => x ∈ f U).card
  have localEq (U) (hu : U ∈ K) : 2 * (∑ x ∈ W, if x ∈ f U then m x else 0) =
      ∑ x ∈ W, m x := by
    have ff : Half W m (f U) := by
      rcases o U hu with a|a
      · rw [a,inter_comm]; exact (halves (b U hu)).1
      · rw [a];exact (halves (b U hu)).2
    rw [sum_ite_mem,inter_eq_right.mpr ff.1]
    exact ff.2
  have total : ∑ x ∈ W, 2 * (count x : ℝ) * m x = ∑ x ∈ W, (K.card : ℝ) * m x := by
    calc
      _ = ∑ x ∈ W, ∑ U ∈ K, 2 * (if x ∈ f U then m x else 0) := by
        apply sum_congr rfl
        intro x _
        rw [← mul_sum,← sum_filter,sum_const,nsmul_eq_mul,mul_assoc]
      _ = _ := by
        rw [sum_comm]
        simp_rw [← mul_sum]
        rw [mul_sum,sum_congr rfl localEq,sum_const,nsmul_eq_mul]
  have eq (x) (hx : x ∈ W) : 2 * count x = K.card := by
    have lo (y) (hy : y ∈ W) : 2 * count y ≤ K.card := by
      have : count y ≤ 2 := cap y hy
      omega
    by_contra d
    exact (not_lt_of_ge total.ge) (sum_lt_sum (fun y hy => mul_le_mul_of_nonneg_right
      (by exact_mod_cast lo y hy) (p y hy).le) ⟨x,hx,mul_lt_mul_of_pos_right
        (by exact_mod_cast lt_of_le_of_ne (lo x hx) d) (p x hx)⟩)
  obtain ⟨x,hx⟩ := ne
  have cx : count x ≤ 2 := cap x hx
  have h : K.card = 4 := by have := eq x hx;omega
  refine ⟨h,fun y hy => ?_⟩
  change count y = 2
  have := eq y hy
  omega

lemma shape_of {m : Signal} (dom : H ⊆ D.powerset) (h : FourFree D H)
    (sd : W ⊆ D) (ne : W.Nonempty) (sub : F ⊆ H)
    (p : ∀ x ∈ W, 0 < m x) (b : ∀ U ∈ F, read W U m = 0) :
    Shape W F := by
  obtain ⟨K,s,cr,r⟩ := trace (F:=F) ⟨m,p,b⟩
  have o (U) (hu : U ∈ K) : (U ∩ W).Nonempty ∧ (W \ U).Nonempty := by
    rw [inter_comm]
    exact split_of ne p (b U (s hu))
  by_cases n : 4 ≤ K.card
  · have hh : FourFree D K := by
      rintro ⟨T,ht,t,a⟩
      exact h ⟨T,mem_powerset.mpr ((mem_powerset.mp ht).trans (s.trans sub)),t,a⟩
    obtain ⟨⟨f,hf,g⟩,_⟩ := Conjectures.TriangleLogSaving.Jy10 D W sd K
      ((s.trans sub).trans dom) n hh cr
    let l : Block → Block := fun U => f U ∩ W
    have ht : Oriented W K l := by
      intro U hu
      unfold l
      rcases hf U hu with e|e
      · exact Or.inl (by rw [e])
      exact Or.inr (by rw [e];ext x;by_cases a : x ∈ W <;> simp [a,show x ∈ W → x ∈ D from @sd x])
    have cap (x) (hx : x ∈ W) : (K.filter fun U => x ∈ l U).card ≤ 2 :=
      (card_le_card (monotone_filter_right K (fun U _ a => (mem_inter.mp a).1))).trans (g x (sd hx))
    obtain ⟨size,t⟩ := twoEach p ne (fun _ hu => b _ (s hu)) n ht cap
    exact ⟨K,mem_powerset.mpr s,size.le,o,cr,r,fun _ => ⟨l,ht,t⟩⟩
  exact ⟨K,mem_powerset.mpr s,by omega,o,cr,r,fun size => (n size.ge).elim⟩
end BalancedCuts

open Finset
namespace BalancedCuts
variable {D U V : Block} {H F : Family} {x : ℕ}

variable {K : Family} {W : Block}

lemma meet_oriented {f : Block → Block} (o : Oriented W K f)
    (u : U ∈ K) (v : V ∈ K) (h : Cross W U V) : ∃ y ∈ W, y ∈ f U ∧ y ∈ f V := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,d,hd⟩ := h
  simp only [mem_sdiff,mem_inter,mem_union,not_or] at ha hb hc hd
  rcases o _ u with p|p <;> rcases o _ v with q|q <;> rw [p,q]
  · exact ⟨a,ha.1.1,by simp [ha.1.1,ha.1.2,ha.2]⟩
  · exact ⟨b,hb.1.1,by simp [hb.1.1,hb.1.2,hb.2]⟩
  · exact ⟨c,hc.1.1,by simp [hc.1.1,hc.1.2,hc.2]⟩
  · exact ⟨d,hd.1,by simp [hd.1,hd.2.1,hd.2.2]⟩

lemma fourMass (n : K.card = 4) (cr : Pairwise W K)
    {f : Block → Block} (o : Oriented W K f)
    (two : ∀ x ∈ W, (K.filter fun U => x ∈ f U).card = 2) : Mass W K := by
  refine combine fun x hx => ?_
  let J := fun x => K.filter fun U => x ∈ f U
  have sz : (K \ J x).card = 2 := by rw [card_sdiff_of_subset (filter_subset ..),n,two x hx]
  obtain ⟨U,V,uv,eq⟩ := card_eq_two.mp sz
  have hu : U ∈ K \ J x := by simp [eq]
  have hv : V ∈ K \ J x := by simp [eq]
  have u := (mem_sdiff.mp hu).1
  have v := (mem_sdiff.mp hv).1
  obtain ⟨y,hy,a,b⟩ := meet_oriented o u v (cr _ u _ v uv)
  have e : K \ J x = J y := by
    refine eq_of_subset_of_card_le ?_ ((two y hy).le.trans_eq sz.symm)
    rw [eq]
    exact insert_subset (mem_filter.mpr ⟨u,a⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨v,b⟩))
  apply twoMass hx hy
  intro A hA
  have t : A ∈ K \ J x ↔ A ∈ J y := by rw [e]
  simp only [J,mem_sdiff,mem_filter,hA,true_and] at t
  rcases o A hA with p|p <;> simp [p,hx,hy] at t <;> unfold Opp <;> tauto

lemma mass_of (s : Shape W F) : Mass W F := by
  obtain ⟨K,_,n,o,cr,r,k⟩ := s
  have g : Mass W K := by
    by_cases e : K.card = 4
    · obtain ⟨f,h,t⟩ := k e
      exact fourMass e cr h t
    exact threeMass (by omega)
      (by intro U hu;rw [Split,inter_comm W U];exact o U hu)
      (fun U hu V hv ne => Or.inl (cr U hu V hv ne))
  obtain ⟨m,pos,b⟩ := g
  refine ⟨m,pos,fun U hu => ?_⟩
  obtain ⟨V,hv,e⟩ := r U hu
  rw [zero_iff,inter_comm W U]
  rcases e with e|e
  · rw [e,inter_comm V W]
    exact (halves (b V hv)).1.2
  rw [e]
  exact (halves (b V hv)).2.2
end BalancedCuts

open Finset
namespace BalancedCuts
variable {D U V : Block} {H F : Family} {x : ℕ}

variable {W : Block}

def Good (D : Block) (w : Signal) := (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card

def Robust (D : Block) (H : Family) :=
  ∀ E ∈ H, ∀ w v : Signal, Good D w → Good D v →
    (∀ U ∈ H.erase E, read D U w ^ 2 = read D U v ^ 2) → ∀ x ∈ D, w x = v x

lemma restrict_read (s : W ⊆ D) (U : Block) (w : Signal) (h : ∀ x ∈ D, x ∉ W → w x = 0) :
    read W U w = read D U w := by
  exact sum_subset s (fun x hx hn => by rw [h x hx hn];simp)

lemma on_support (r : Robust D H) (s : W ⊆ D) (n : 3 ≤ W.card) : Strict W H := by
  intro E he w v p a x hx
  let ext := fun (u : Signal) (x : ℕ) => if x ∈ W then u x else 0
  have good (u : Signal) (h : ∀ i ∈ W, 0 < u i) : Good D (ext u) := by
    refine ⟨?_,n.trans (card_le_card ?_)⟩
    · intro i _
      by_cases t : i ∈ W
      · simpa [ext,t] using (h i t).le
      simp [ext,t]
    exact fun i hi => mem_filter.mpr ⟨s hi,by simpa [ext,hi] using h i hi⟩
  have score (u : Signal) (A : Block) : read D A (ext u) = read W A u := by
    rw [← restrict_read s A _ (by intro i _ t;simp [ext,t])]
    exact sum_congr rfl fun i hi => by simp [ext,hi]
  have hit := r E he (ext w) (ext v) (good w fun i hi => (p i hi).1)
    (good v fun i hi => (p i hi).2) (by intro A hA;rw [score,score];exact a A hA) x (s hx)
  simpa [ext,hx] using hit

theorem supportCriterion (dom : H ⊆ D.powerset) (h : FourFree D H) :
    Robust D H ↔ ∀ W ∈ D.powerset, 3 ≤ W.card → ∀ E ∈ H, ∀ F ∈ (H.erase E).powerset,
      Shape W F → Full W (H.erase E \ F) := by
  classical
  constructor
  · intro r W hw n E he F _ s
    obtain ⟨m,p,b⟩ := mass_of s
    exact perturb p b (on_support r (mem_powerset.mp hw) n E he)
  intro rank E he w v hw hv eq
  let W := D.filter fun x => 0 < (w+v) x
  have sub : W ⊆ D := filter_subset _ _
  have n : 3 ≤ W.card := hw.2.trans (card_le_card (by
    intro i hi
    obtain ⟨a,b⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨a,add_pos_of_pos_of_nonneg b (hv.1 i a)⟩))
  have zero (x) (hx : x ∈ D) (out : x ∉ W) : w x = 0 ∧ v x = 0 := by
    have le : w x + v x ≤ 0 := le_of_not_gt (fun p => out (mem_filter.mpr ⟨hx,p⟩))
    constructor <;> linarith [hw.1 x hx,hv.1 x hx]
  let F := (H.erase E).filter fun U => read W U (w+v) = 0
  have s : F ⊆ H.erase E := filter_subset _ _
  have t := shape_of (m:=w+v) dom h sub (card_pos.mp (by omega)) (s.trans (erase_subset _ _))
    (fun _ hi => (mem_filter.mp hi).2) (fun _ hu => (mem_filter.mp hu).2)
  have r := rank W (mem_powerset.mpr sub) n E he F (mem_powerset.mpr s) t
  have d : ∀ U ∈ H.erase E \ F, read W U (w-v) = 0 := by
    intro U hu
    obtain ⟨i,o⟩ := mem_sdiff.mp hu
    have a := eq U i
    rw [← restrict_read sub U w (fun x hx hn => (zero x hx hn).1),
        ← restrict_read sub U v (fun x hx hn => (zero x hx hn).2)] at a
    rw [read_sub,sub_eq_zero]
    apply (sq_eq_sq_iff_eq_or_eq_neg.mp a).resolve_right
    exact fun e => o (mem_filter.mpr ⟨i,by rw [read_add,e,neg_add_cancel]⟩)
  intro x hx
  by_cases e : x ∈ W
  · exact sub_eq_zero.mp (r _ d x e)
  exact (zero x hx e).1.trans (zero x hx e).2.symm
end BalancedCuts

open BalancedCuts in
theorem Conjectures.TriangleLogSaving.Jz09 : (open scoped Classical in
let good := fun (D : Finset ℕ) (w : ℕ → ℝ) =>
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
let robust := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ E ∈ H, ∀ w v : ℕ → ℝ, good D w → good D v →
    (∀ U ∈ H.erase E, sq D U w = sq D U v) → ∀ i ∈ D, w i = v i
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
  noFour D H →
  (robust D H ↔
    ∀ W ∈ D.powerset, 3 ≤ W.card → ∀ E ∈ H, ∀ F ∈ (H.erase E).powerset,
    (∃ K ∈ F.powerset, K.card ≤ 4 ∧
      (∀ U ∈ K, (U ∩ W).Nonempty ∧ (W \ U).Nonempty) ∧
      (∀ U ∈ K, ∀ V ∈ K, U ≠ V → crossOn W U V) ∧
      (∀ U ∈ F, ∃ V ∈ K, U ∩ W = V ∩ W ∨ U ∩ W = W \ V) ∧
      (K.card = 4 → ∃ f : Finset ℕ → Finset ℕ,
        (∀ U ∈ K, f U = U ∩ W ∨ f U = W \ U) ∧
        ∀ x ∈ W, (K.filter fun U => x ∈ f U).card = 2)) →
    full W (H.erase E \ F))) := by
  intro good sq robust full noFour crossOn D _ H dom _ h
  exact supportCriterion dom h
