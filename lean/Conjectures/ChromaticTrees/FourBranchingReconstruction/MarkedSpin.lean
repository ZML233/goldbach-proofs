import Conjectures.ChromaticTrees.FourBranchingReconstruction.Pieces

/- A marked component is left intact. On the remaining forest use a general
   two-state partition function, with a crossing factor for each boundary
   edge. This realizes the marked series of Carptopus, Section 2, after
   specializing its symmetric-function variables. -/
noncomputable section
namespace FourHub.Marked
open Finset SimpleGraph ForestSignature TwigTree Classical

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B C D U : Finset (Fin n)} {x y z : Fin n} {k l : ℕ}
variable {R : Type} [CommRing R]

open ThreeBoughs
variable (s : Spin R)

def part (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :=
  ∑ C ∈ A.powerset, s.weight G A C

def factor (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :=
  s.cross ^ (A.card - (internal G A).card) * part s G A

def tight : Spin R :=
  ⟨s.vertex, s.both - s.cross, s.neither - s.cross, 0⟩

def pay (k : ℕ) :=
  s.vertex^k * (s.both-s.cross)^(k-1) + (s.neither-s.cross)^(k-1)

def weighted (n : ℕ) (μ : Multiset ℕ) : R :=
  s.cross^(n-1-(n-μ.card)) * mulParts μ (pay s)

lemma part_split (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (x : Fin n) :
    part s G A = s.root G A x false + s.root G A x true := by
  rw [part,Spin.root,Spin.root,← sum_add_distrib]
  apply sum_congr rfl
  intro C _
  cases decide (x ∈ C) <;> simp

lemma tight_eval (ht : G.IsTree) (ha : full G A) :
    part (tight s) G A = pay s A.card := by
  have a := ha.nonempty.ne_empty
  have e : (internal G A).card = A.card - 1 := by unfold full at ha; omega
  let t := tight s
  have h : part t G A = t.weight G A A + t.weight G A ∅ := by
    have u : ({A,∅} : Finset (Finset (Fin n))) ⊆ A.powerset := by
      intro C h
      simp only [mem_insert,mem_singleton] at h
      rcases h with rfl|rfl <;> simp
    rw [part,← sum_subset u]
    · rw [sum_pair a]
    intro C hc hu
    have hc' := mem_powerset.mp hc
    have h₁ : C.Nonempty :=
      nonempty_iff_ne_empty.mpr (by intro z; exact hu (by simp [z]))
    have h₂ : (A \ C).Nonempty := by
      rw [nonempty_iff_ne_empty,Ne,sdiff_eq_empty_iff_subset]
      exact fun z => hu (by simp [Subset.antisymm hc' z])
    have f₁ := forest_bound ht.2 h₁
    have f₂ := forest_bound ht.2 h₂
    rw [card_sdiff_of_subset hc'] at f₂
    have cc := card_le_card hc'
    have z : cut G A C ≠ 0 := by unfold cut; unfold full at ha; omega
    simp [Spin.weight,t,tight,zero_pow z]
  rw [h]
  simp [Spin.weight,t,tight,empty_edges,cut,e,pay]

lemma local_edges (G : SimpleGraph (Fin n)) (a b c : R) (hc : C ⊆ A)
    (hu : ∀ v ∈ A, v ∈ U ↔ v ∈ C) :
    (∏ e ∈ internal G A, (c + energy a b (colour U) e)) =
    (c+a)^(internal G C).card * (c+b)^(internal G (A \ C)).card * c^cut G A C := by
  let E := internal G C
  let F := internal G (A \ C)
  let I := internal G A
  have hE : E ⊆ I := int_mono _ hc
  have hF : F ⊆ I := int_mono _ sdiff_subset
  have t : cut G A C = (I \ (E ∪ F)).card := by
    rw [card_sdiff_of_subset (union_subset hE hF),
      card_union_of_disjoint (int_dis G disjoint_sdiff_self_right)]
    rfl
  rw [t,← prod_const,← prod_const,← prod_const]
  have h₁ : I.filter (· ∈ E) = E := by
    ext e; simp only [mem_filter,and_iff_right_iff_imp]; exact fun z => hE z
  have h₂ : I.filter (· ∈ F) = F := by
    ext e; simp only [mem_filter,and_iff_right_iff_imp]; exact fun z => hF z
  have h₃ : I.filter (· ∉ E ∪ F) = I \ (E ∪ F) := by ext; simp
  change _ = (∏ _ ∈ E, (c+a)) * (∏ _ ∈ F, (c+b)) * ∏ _ ∈ I \ (E ∪ F), c
  rw [← h₃,← h₂,← h₁]
  simp only [prod_filter,← prod_mul_distrib]
  apply prod_congr rfl
  intro e
  induction e using Sym2.inductionOn with
  | _ v w =>
    intro he
    obtain ⟨had,hv,hw⟩ := in_pair.mp he
    by_cases h : v ∈ C <;> by_cases k : w ∈ C <;>
      simp [E,F,energy,colour,hu v hv,hu w hw,in_pair,h,k,hv,hw,had,hE,hF]

lemma weight_sum (ht : G.IsTree) (ha : full G A)
    (hc : C ⊆ A) (hd : D ⊆ univ \ A) :
    (∑ T ∈ (internal G (univ \ A)).powerset,
      s.cross^(n-1-(internal G A ∪ T).card) *
        cost (internal G A ∪ T) s.vertex (s.both-s.cross) (s.neither-s.cross)
          (colour (C ∪ D))) =
      (tight s).weight G A C *
      (s.cross^((univ \ A).card - (internal G (univ \ A)).card) *
        s.weight G (univ \ A) D) := by
  let B := univ \ A
  let E := internal G A
  let F := internal G B
  let w := energy (s.both - s.cross) (s.neither - s.cross) (colour (C ∪ D))
  have dj : Disjoint A B := disjoint_sdiff_self_right
  have hx : (∏ v, if colour (C ∪ D) v then s.vertex else 1) =
      s.vertex ^ C.card * s.vertex ^ D.card := by
    rw [← prod_filter,← pow_add,← card_union_of_disjoint (dj.mono hc hd)]
    simp [colour]
    congr 2
    ext; simp
  have hA : (∏ e ∈ E, w e) = (s.both-s.cross)^(internal G C).card *
        (s.neither-s.cross)^(internal G (A \ C)).card * (0:R)^cut G A C := by
    have hu : ∀ v ∈ A, v ∈ C ∪ D ↔ v ∈ C := by
      intro v hv
      simp [show v ∉ D from fun h => Finset.disjoint_left.mp dj hv (hd h)]
    simpa only [zero_add] using local_edges G (s.both-s.cross) (s.neither-s.cross) 0 hc hu
  have hB : (∏ e ∈ F, (s.cross + w e)) = s.both^(internal G D).card *
        s.neither^(internal G (B \ D)).card * s.cross^cut G B D := by
    have hu : ∀ v ∈ B, v ∈ C ∪ D ↔ v ∈ D := by
      intro v hv
      simp [show v ∉ C from fun h => Finset.disjoint_right.mp dj hv (hc h)]
    simpa only [add_sub_cancel] using local_edges G (s.both-s.cross) (s.neither-s.cross) s.cross hd hu
  have le : F.card ≤ B.card := by
    rcases B.eq_empty_or_nonempty with hb|hb
    · simp [F,hb,empty_edges]
    exact Nat.le_of_succ_le (forest_bound ht.2 hb)
  have hn : n = A.card + B.card := by
    have z := card_le_univ A
    rw [show B = univ \ A from rfl,card_sdiff_of_subset (subset_univ A),card_univ,Fintype.card_fin]
    rw [Fintype.card_fin] at z
    omega
  have hprod : (∏ e ∈ F, (s.cross + w e)) =
      ∑ T ∈ F.powerset, s.cross^(F.card - T.card) * ∏ e ∈ T, w e := by
    simp_rw [add_comm s.cross]
    rw [prod_add]
    apply sum_congr rfl
    intro T hT
    rw [prod_const,card_sdiff_of_subset (mem_powerset.mp hT),mul_comm]
  calc
    _ = (s.vertex ^ C.card * s.vertex ^ D.card * ∏ e ∈ E, w e) *
        s.cross^(B.card-F.card) * ∏ e ∈ F, (s.cross + w e) := by
      rw [hprod,mul_sum]
      refine sum_congr rfl fun T hT => ?_
      have hh := mem_powerset.mp hT
      have hcard := card_le_card hh
      have eq : n-1-(internal G A ∪ T).card = (B.card-F.card)+(F.card-T.card) := by
        rw [card_union_of_disjoint ((int_dis G dj).mono_right hh)]
        unfold full at ha
        omega
      rw [cost,hx,prod_union ((int_dis G dj).mono_right hh),eq,pow_add]
      unfold E w
      ring
    _ = _ := by
      rw [hA,hB]
      unfold Spin.weight tight F B
      ring

lemma captured (ht : G.IsTree) (ha : full G A) :
    (∑ S ∈ G.edgeFinset.powerset, if piece G S A then weighted s n (shape S) else 0) =
      pay s A.card * factor s G (univ \ A) := by
  let B := univ \ A
  let E := internal G A
  let F := internal G B
  have dj : Disjoint A B := disjoint_sdiff_self_right
  have hd := int_dis G dj
  have hsub : E ∪ F ⊆ G.edgeFinset := union_subset (filter_subset _ _) (filter_subset _ _)
  have h0 (T : Edges n) (hT : T ∈ F.powerset) : (E ∪ T) \ E = T := by
    ext e
    simp only [mem_sdiff,mem_union]
    have h := Finset.disjoint_right.mp hd
    exact ⟨fun g => g.1.resolve_left g.2, fun g => ⟨Or.inr g,h (mem_powerset.mp hT g)⟩⟩
  rw [← sum_filter]
  trans ∑ T ∈ F.powerset, weighted s n (shape (E ∪ T))
  · symm
    apply sum_bij (fun T _ => E ∪ T)
    · intro T hT
      have h := union_subset_union (Subset.refl E) (mem_powerset.mp hT)
      exact mem_filter.mpr ⟨mem_powerset.mpr (h.trans hsub),ha,subset_union_left,h⟩
    · intro T hT V hV eq
      rw [← h0 T hT,eq,h0 V hV]
    · intro S hS
      obtain ⟨_,h1,h2⟩ := (mem_filter.mp hS).2
      refine ⟨S \ E,mem_powerset.mpr ?_,union_sdiff_of_subset h1⟩
      intro e he
      exact (mem_union.mp (h2 (mem_sdiff.mp he).1)).resolve_left (mem_sdiff.mp he).2
    exact fun _ _ => rfl
  trans ∑ T ∈ F.powerset, ∑ K : Finset (Fin n),
    s.cross^(n-1-(E ∪ T).card) *
      cost (E ∪ T) s.vertex (s.both-s.cross) (s.neither-s.cross) (colour K)
  · refine sum_congr rfl fun T hT => ?_
    have hh := (union_subset_union (Subset.refl E) (mem_powerset.mp hT)).trans hsub
    obtain ⟨a,b⟩ := sub_edges hh
    have h := rankS ht.2 hh
    rw [weighted,show n - (shape (E ∪ T)).card = (E ∪ T).card by omega,← mul_sum]
    congr 1
    unfold pay
    rw [parts_cost a (ht.2.anti b)]
    symm
    exact Fintype.sum_bijective colour (colourEquiv n) _ _ (fun _ => rfl)
  have all : (univ : Finset (Finset (Fin n))) = (A ∪ B).powerset := by
    have ab : A ∪ B = univ := union_sdiff_of_subset (subset_univ A)
    rw [ab]
    ext; simp
  rw [sum_comm,all,subsets dj,← tight_eval s ht ha,factor,part,part,sum_mul]
  refine sum_congr rfl fun C hc => ?_
  rw [mul_sum,mul_sum]
  exact sum_congr rfl fun D hd' =>
    weight_sum s ht ha (mem_powerset.mp hc) (mem_powerset.mp hd')

def slice (G : SimpleGraph (Fin n)) (k : ℕ) :=
  ∑ A : Finset (Fin n), if A.card = k ∧ full G A then factor s G (univ \ A) else 0

lemma count_slice (ht : G.IsTree) (k : ℕ) :
    (∑ S ∈ G.edgeFinset.powerset, ↑((shape S).count k) * weighted s n (shape S)) =
    pay s k * slice s G k := by
  simp only [slice,mul_sum]
  have h (S : Edges n) (hS : S ∈ G.edgeFinset.powerset) :
      ↑((shape S).count k) * weighted s n (shape S) =
      ∑ A : Finset (Fin n), if A.card = k ∧ piece G S A then weighted s n (shape S) else 0 := by
    rw [ThreeBoughs.pieces ht (mem_powerset.mp hS),← nsmul_eq_mul,← sum_const,sum_filter]
  rw [sum_congr rfl h,sum_comm]
  refine sum_congr rfl fun A _ => ?_
  by_cases a : A.card = k ∧ full G A
  · simp only [a.1, a.2, true_and,ite_true]
    rw [captured s ht a.2,a.1]
  have z (S : Edges n) : ¬(A.card = k ∧ piece G S A) := fun b => a ⟨b.1,b.2.1⟩
  simp [a,z]

theorem slice_eq [IsDomain R] (ht : G.IsTree) (hu : H.IsTree)
    (hs : ∀ μ, countS G μ = countS H μ) (nz : pay s k ≠ 0) :
    slice s G k = slice s H k := by
  apply mul_left_cancel₀ nz
  rw [← count_slice s ht,← count_slice s hu]
  exact sums (f := shape) (g := shape) hs (fun μ => ↑(μ.count k) * weighted s n μ)

end FourHub.Marked
