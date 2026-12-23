import Conjectures.TriangleLogSaving.Jr14

/- SPDX-License-Identifier: Apache-2.0

JG14. Two independent even constraints on four large regions.

We use the verified Jr14 board and its recovery lemmas from goldbach-proofs.
Source https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/main/lean/Conjectures/TriangleLogSaving/Jr14
In particular the endpoint argument below adapts Uniform.lean, CliqueRecovery.lean
and Jr14.lean, extending the finite uniformity range by one. The chain and
recovery argument in Jr14 build on Je09 and Je01. The latter has SHA256
2572c2421487f64d658886a28be5d04f07f2ce00f18a5e292233d166cda5b365.

Here the two main pieces of each tile may be assigned independently. Their
sizes have gcd 2. One common gadget, when needed, changes all three marked
class parities together. The unused fourth class takes the remainders.
-/

open Finset
open scoped Classical
noncomputable section
namespace FourRegions

/-- Preserve one available gadget even when the total is a multiple of 1120. -/
lemma tile_counts {n N : ℕ} (h : 1120*N + 1400000 ≤ n) :
    ∃ K v : ℕ, 0 < v ∧ v ≤ 1120 ∧ v ≤ K ∧ N ≤ K ∧ 1120*K + 9*v = n := by
  let q := (249*n + 1119) / 1120
  let v := (249*n + 1119) % 1120 + 1
  have hv : v ≤ 1120 := by unfold v; omega
  have hx : v + 1120*q = 249*n + 1120 := by
    have := Nat.mod_add_div (249*n + 1119) 1120
    unfold v q
    omega
  refine ⟨9*q - 2*n - 9,v,by unfold v; omega,hv,?_,?_,?_⟩ <;> omega

/-- Split a sufficiently large even remainder into nearly equal numbers of
514- and 606-point parts. The slack is absolute, independent of the size. -/
lemma split_count {a r : ℕ} (ha : 200000 ≤ a) (hr : r = a % 2) :
    ∃ x y : ℕ, 514*x + 606*y + 3*r = a ∧
      1120*x ≤ a + 400000 ∧ 1120*y ≤ a + 400000 := by
  let k := (a - 200000) / 1120
  let z := (a - 3*r - 1120*k) / 2
  have hz : 2*z + 3*r + 1120*k = a ∧ 99990 ≤ z ∧ z ≤ 101000 := by
    unfold z k
    omega
  let i := 191*z % 303
  let q := 191*z / 303
  have hi : i ≤ 302 := by unfold i; omega
  have he : i + 303*q = 191*z := Nat.mod_add_div _ _
  have hf : 257*i + 303*(257*q) = z + 303*(162*z) := by omega
  let j := 257*q - 162*z
  have hj : 257*i + 303*j = z := by unfold j; omega
  refine ⟨k+i,k+j,?_,?_,?_⟩ <;> omega

def threshold (N : ℕ) : ℕ := 1120*N + 1400000

structure Allocation (a b c d N : ℕ) where
  K : ℕ
  v : ℕ
  r : ℕ
  x₁ : ℕ
  x₂ : ℕ
  x₃ : ℕ
  y₁ : ℕ
  y₂ : ℕ
  y₃ : ℕ
  hv : v ≤ K
  hv' : v ≤ 1120
  pos : 0 < K
  hK : N ≤ K
  hr : r ≤ v
  hx : x₁ + x₂ + x₃ ≤ K
  hy : y₁ + y₂ + y₃ ≤ K
  total : 1120*K + 9*v = a+b+c+d
  first : 514*x₁ + 606*y₁ + 3*r = a
  second : 514*x₂ + 606*y₂ + 3*r = b
  third : 514*x₃ + 606*y₃ + 3*r = c

lemma allocation {a b c d N : ℕ} (ha : threshold N ≤ a) (hb : threshold N ≤ b)
    (hc : threshold N ≤ c) (hd : threshold N ≤ d)
    (he : Even (a+b)) (hf : Even (a+c)) : Nonempty (Allocation a b c d N) := by
  unfold threshold at *
  rw [Nat.even_iff] at he hf
  obtain ⟨K,v,hv,hv',hvK,hK,ht⟩ := tile_counts (n := a+b+c+d) (N := N) (by omega)
  obtain ⟨x₁,y₁,ha₁,hx₁,hy₁⟩ := split_count (a := a) (by omega) rfl
  obtain ⟨x₂,y₂,ha₂,hx₂,hy₂⟩ := split_count (a := b) (r := a % 2) (by omega) (by omega)
  obtain ⟨x₃,y₃,ha₃,hx₃,hy₃⟩ := split_count (a := c) (r := a % 2) (by omega) (by omega)
  exact ⟨⟨K,v,a % 2,x₁,x₂,x₃,y₁,y₂,y₃,hvK,hv',by omega,hK,by omega,by omega,by omega,
    ht,ha₁,ha₂,ha₃⟩⟩

end FourRegions
end

open Finset
open scoped Classical
noncomputable section
namespace FourRegions

abbrev Grid := ℕ × ℕ

def mainPiece (u : ℕ → Bool) (q : Bool) : Finset ℕ :=
  (range 1120).filter fun x => u x = q

def triple (k : ℕ) := Ico (1120 + 3*k) (1123 + 3*k)

def band (i x : ℕ) := Ico i (i+x)

lemma band_card (i x : ℕ) : (band i x).card = x := by
  rw [band,Nat.card_Ico]; omega

lemma band_disjoint {i x j y : ℕ} (h : i+x ≤ j) : Disjoint (band i x) (band j y) := by
  rw [disjoint_left]
  intro z hz hz'
  exact ((mem_Ico.mp hz).2.trans_le h).not_ge (mem_Ico.mp hz').1

lemma band_inside {i x K z : ℕ} (h : i+x ≤ K) (hz : z ∈ band i x) : z < K :=
  (mem_Ico.mp hz).2.trans_le h

def bundle (u : ℕ → Bool) (X Y : Finset ℕ) (r k : ℕ) :=
  X ×ˢ mainPiece u true ∪ Y ×ˢ mainPiece u false ∪ range r ×ˢ triple k

variable {u : ℕ → Bool} {q : Bool} {X Y X' Y' : Finset ℕ} {r k k' : ℕ}

lemma separate_main (u : ℕ → Bool) : Disjoint (mainPiece u true) (mainPiece u false) := by
  exact disjoint_filter.mpr (fun _ _ ht hf => Bool.noConfusion (ht.symm.trans hf))

lemma separate_extra (u : ℕ → Bool) (q : Bool) (k : ℕ) :
    Disjoint (mainPiece u q) (triple k) := by
  rw [disjoint_left]
  intro z hz hz'
  have := mem_range.mp (mem_filter.mp hz).1
  have := (mem_Ico.mp hz').1
  omega

lemma separate_triples (h : k < k') : Disjoint (triple k) (triple k') := by
  rw [disjoint_left]
  intro z hz hz'
  have hh := (mem_Ico.mp hz).2
  have hl := (mem_Ico.mp hz').1
  omega

lemma parts_disjoint (u : ℕ → Bool) (X Y : Finset ℕ) (r k : ℕ) :
    Disjoint (X ×ˢ mainPiece u true ∪ Y ×ˢ mainPiece u false) (range r ×ˢ triple k) :=
  disjoint_union_left.mpr ⟨disjoint_product.mpr (.inr (separate_extra ..)),
    disjoint_product.mpr (.inr (separate_extra ..))⟩

lemma bundle_disjoint (hX : Disjoint X X') (hY : Disjoint Y Y') (hk : k < k') :
    Disjoint (bundle u X Y r k) (bundle u X' Y' r k') := by
  simp only [bundle,disjoint_union_left,disjoint_union_right,disjoint_product,
    hX,hY,separate_main,(separate_main u).symm,separate_extra,
    (separate_extra u true k).symm,(separate_extra u false k).symm,
    separate_triples hk,or_true,true_or,and_self]

lemma bundle_card (h : (mainPiece u true).card = 514) (h' : (mainPiece u false).card = 606)
    (X Y : Finset ℕ) (r k : ℕ) :
    (bundle u X Y r k).card = 514 * X.card + 606 * Y.card + 3*r := by
  have hd : Disjoint (X ×ˢ mainPiece u true) (Y ×ˢ mainPiece u false) :=
    disjoint_product.mpr (.inr (separate_main u))
  rw [bundle,card_union_of_disjoint (parts_disjoint ..),card_union_of_disjoint hd,
    card_product,card_product,card_product,h,h',card_range,triple,Nat.card_Ico]
  have e : 1123 + 3*k - (1120 + 3*k) = 3 := by omega
  rw [e]
  omega

structure Inside (P : Finset Grid) (K v : ℕ) : Prop where
  base : ∀ i < K, ∀ x < 1120, (i,x) ∈ P
  extra : ∀ i < v, ∀ x ∈ Ico 1120 1129, (i,x) ∈ P

variable {P : Finset Grid} {K v : ℕ}

lemma bundle_inside (hp : Inside P K v) (hX : ∀ i ∈ X, i < K)
    (hY : ∀ i ∈ Y, i < K) (hr : r ≤ v) (hk : k < 3) :
    bundle u X Y r k ⊆ P := by
  rintro ⟨i,x⟩ hs
  simp only [bundle,mem_union,mem_product,mainPiece,mem_filter,mem_range,triple,mem_Ico] at hs
  rcases hs with ((⟨hi,hx,_⟩|⟨hi,hx,_⟩)|⟨hi,hx,hx'⟩)
  · exact hp.base i (hX _ hi) x hx
  · exact hp.base i (hY _ hi) x hx
  · exact hp.extra i (hi.trans_le hr) x (mem_Ico.mpr ⟨by omega,by omega⟩)

end FourRegions
end

open Finset
open scoped Classical
noncomputable section
namespace FourRegions

def sliceSize (C : Finset Grid) (i : ℕ) (B : Finset ℕ) :=
  (B.filter fun x => (i,x) ∈ C).card

structure Fair (u : ℕ → Bool) (K v : ℕ) (C : Finset Grid) : Prop where
  main : ∀ i < K, ∀ q, sliceSize C i (mainPiece u q) % 2 = 0
  extra : ∀ i < v, ∀ k < 3, sliceSize C i (triple k) % 2 = sliceSize C i (triple 0) % 2

variable {u : ℕ → Bool} {C : Finset Grid} {X Y : Finset ℕ} {K v r k : ℕ}

lemma restrict_product (C : Finset Grid) (X B : Finset ℕ) :
    (C ∩ (X ×ˢ B)).card = ∑ i ∈ X, sliceSize C i B := by
  rw [inter_comm,←filter_mem_eq_inter,card_filter,sum_product]
  apply sum_congr rfl
  intro i _
  rw [sliceSize,card_filter]

lemma even_product (hf : Fair u K v C) (hX : ∀ i ∈ X, i < K) (q : Bool) :
    (C ∩ (X ×ˢ mainPiece u q)).card % 2 = 0 := by
  rw [restrict_product,sum_nat_mod]
  rw [sum_eq_zero (fun i hi => hf.main i (hX i hi) q)]
  rfl

lemma restrict_union (C : Finset Grid) {P Q : Finset Grid} (hd : Disjoint P Q) :
    (C ∩ (P ∪ Q)).card = (C ∩ P).card + (C ∩ Q).card := by
  rw [inter_union_distrib_left,card_union_of_disjoint
    (disjoint_of_subset_left inter_subset_right (disjoint_of_subset_right inter_subset_right hd))]

lemma bundle_parity (hf : Fair u K v C) (hX : ∀ i ∈ X, i < K) (hY : ∀ i ∈ Y, i < K)
    (hr : r ≤ v) (hk : k < 3) :
    (C ∩ bundle u X Y r k).card % 2 = (C ∩ (range r ×ˢ triple 0)).card % 2 := by
  have hd : Disjoint (X ×ˢ mainPiece u true) (Y ×ˢ mainPiece u false) :=
    disjoint_product.mpr (.inr (separate_main u))
  have he : (C ∩ (range r ×ˢ triple k)).card % 2 = (C ∩ (range r ×ˢ triple 0)).card % 2 := by
    rw [restrict_product,restrict_product,sum_nat_mod (range r) 2,sum_nat_mod _ 2
      (fun i => sliceSize C i (triple 0))]
    exact congrArg (· % 2) (sum_congr rfl fun i hi =>
      hf.extra i ((mem_range.mp hi).trans_le hr) k hk)
  rw [bundle,restrict_union C (parts_disjoint ..),restrict_union C hd]
  have := even_product hf hX true
  have := even_product hf hY false
  omega

end FourRegions
end

open Finset
open scoped Classical
noncomputable section
namespace FourRegions

/-- Three disjoint marked blocks. The fourth block is the unused part of P. -/
structure Arrangement (P : Finset Grid) (a b c : ℕ) where
  A : Finset Grid
  B : Finset Grid
  C : Finset Grid
  a_sub : A ⊆ P
  b_sub : B ⊆ P
  c_sub : C ⊆ P
  ab : Disjoint A B
  ac : Disjoint A C
  bc : Disjoint B C
  size_a : A.card = a
  size_b : B.card = b
  size_c : C.card = c

def Agreement {P : Finset Grid} {a b c : ℕ} (T : Arrangement P a b c) (W : Finset Grid) :=
  (W ∩ T.A).card % 2 = (W ∩ T.B).card % 2 ∧ (W ∩ T.A).card % 2 = (W ∩ T.C).card % 2

lemma arrange {a b c d N : ℕ} {u : ℕ → Bool} (h : (mainPiece u true).card = 514)
    (h' : (mainPiece u false).card = 606) (J : Allocation a b c d N)
    {P : Finset Grid} (hp : Inside P J.K J.v) :
    ∃ T : Arrangement P a b c, ∀ W, Fair u J.K J.v W → Agreement T W := by
  let X₁ := band 0 J.x₁
  let X₂ := band J.x₁ J.x₂
  let X₃ := band (J.x₁+J.x₂) J.x₃
  let Y₁ := band 0 J.y₁
  let Y₂ := band J.y₁ J.y₂
  let Y₃ := band (J.y₁+J.y₂) J.y₃
  let A := bundle u X₁ Y₁ J.r 0
  let B := bundle u X₂ Y₂ J.r 1
  let C := bundle u X₃ Y₃ J.r 2
  have hx := J.hx
  have hy := J.hy
  have hx₁ : ∀ i ∈ X₁, i < J.K := fun _ hi => band_inside (by omega) hi
  have hx₂ : ∀ i ∈ X₂, i < J.K := fun _ hi => band_inside (by omega) hi
  have hx₃ : ∀ i ∈ X₃, i < J.K := fun _ hi => band_inside hx hi
  have hy₁ : ∀ i ∈ Y₁, i < J.K := fun _ hi => band_inside (by omega) hi
  have hy₂ : ∀ i ∈ Y₂, i < J.K := fun _ hi => band_inside (by omega) hi
  have hy₃ : ∀ i ∈ Y₃, i < J.K := fun _ hi => band_inside hy hi
  have hab : Disjoint A B := bundle_disjoint (band_disjoint (by omega))
    (band_disjoint (by omega)) (by decide)
  have hac : Disjoint A C := bundle_disjoint (band_disjoint (by omega))
    (band_disjoint (by omega)) (by decide)
  have hbc : Disjoint B C := bundle_disjoint (band_disjoint le_rfl)
    (band_disjoint le_rfl) (by decide)
  have ca : A.card = a := by unfold A X₁ Y₁; rw [bundle_card h h',band_card,band_card,J.first]
  have cb : B.card = b := by unfold B X₂ Y₂; rw [bundle_card h h',band_card,band_card,J.second]
  have cc : C.card = c := by unfold C X₃ Y₃; rw [bundle_card h h',band_card,band_card,J.third]
  let T : Arrangement P a b c := ⟨A,B,C,bundle_inside hp hx₁ hy₁ J.hr (by decide),
    bundle_inside hp hx₂ hy₂ J.hr (by decide),bundle_inside hp hx₃ hy₃ J.hr (by decide),
    hab,hac,hbc,ca,cb,cc⟩
  refine ⟨T,fun W hf => ?_⟩
  have pa := bundle_parity hf hx₁ hy₁ J.hr (by decide : 0 < 3)
  have pb := bundle_parity hf hx₂ hy₂ J.hr (by decide : 1 < 3)
  have pc := bundle_parity hf hx₃ hy₃ J.hr (by decide : 2 < 3)
  exact ⟨pa.trans pb.symm,pa.trans pc.symm⟩

end FourRegions
end

open Finset
open scoped Classical
noncomputable section
namespace FourRegions

variable {P : Finset Grid} {a b c : ℕ}
variable {D S Y : Finset ℕ}

lemma atom_count (hs : S ⊆ D) (hy : Y ⊆ D) :
    (S ∩ Y).card + (S \ Y).card + (Y \ S).card + (D \ (S ∪ Y)).card = D.card := by
  have hu : S ∪ Y ⊆ D := union_subset hs hy
  have h1 := card_sdiff_add_card_inter S Y
  have h2 := card_sdiff_add_card_inter Y S
  rw [inter_comm Y S] at h2
  have h3 := card_union_add_card_inter S Y
  have h4 := card_le_card hu
  rw [card_sdiff_of_subset hu]
  omega

def OntoPieces := ∀ (U : Finset Grid) (V : Finset ℕ), U.card = V.card → ∃ f : Grid → ℕ, U.image f = V

lemma relabel_four (onto : OntoPieces) (hs : S ⊆ D) (hy : Y ⊆ D)
    (T : Arrangement P (S ∩ Y).card (S \ Y).card (Y \ S).card)
    (hp : P.card = D.card) :
    ∃ f : Grid → ℕ, Set.InjOn f (P : Set Grid) ∧ P.image f = D ∧
      T.A.image f = S ∩ Y ∧ T.B.image f = S \ Y ∧ T.C.image f = Y \ S := by
  let R := T.A ∪ T.B ∪ T.C
  have hR : R ⊆ P := union_subset (union_subset T.a_sub T.b_sub) T.c_sub
  have hcard : (P \ R).card = (D \ (S ∪ Y)).card := by
    have h := atom_count hs hy
    rw [card_sdiff_of_subset hR,hp]
    unfold R
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨T.ac,T.bc⟩),
      card_union_of_disjoint T.ab,T.size_a,T.size_b,T.size_c]
    omega
  obtain ⟨f₁,h₁⟩ := onto _ _ T.size_a
  obtain ⟨f₂,h₂⟩ := onto _ _ T.size_b
  obtain ⟨f₃,h₃⟩ := onto _ _ T.size_c
  obtain ⟨f₄,h₄⟩ := onto _ _ hcard
  let f := fun x => if x ∈ T.A then f₁ x else if x ∈ T.B then f₂ x
    else if x ∈ T.C then f₃ x else f₄ x
  have e₁ : T.A.image f = S ∩ Y :=
    (image_congr (fun x hx => if_pos hx)).trans h₁
  have e₂ : T.B.image f = S \ Y :=
    (image_congr (fun x hx => by change x ∈ T.B at hx; simp [f,hx,disjoint_left.mp T.ab.symm hx])).trans h₂
  have e₃ : T.C.image f = Y \ S :=
    (image_congr (fun x hx => by
      change x ∈ T.C at hx
      simp [f,hx,disjoint_left.mp T.ac.symm hx,disjoint_left.mp T.bc.symm hx])).trans h₃
  have e₄ : (P \ R).image f = D \ (S ∪ Y) := by
    refine (image_congr ?_).trans h₄
    intro x hx
    have hr := (mem_sdiff.mp hx).2
    simp only [R,mem_union,not_or] at hr
    simp [f,hr.1.1,hr.1.2,hr.2]
  have eq : P.image f = D := by
    calc
      _ = ((P \ R) ∪ R).image f := congrArg (image f) (sdiff_union_of_subset hR).symm
      _ = D := by
        rw [image_union,e₄]
        unfold R
        rw [image_union,image_union,e₁,e₂,e₃]
        ext x
        have := @hs x
        have := @hy x
        simp only [mem_union,mem_sdiff,mem_inter]
        tauto
  exact ⟨f,injOn_of_card_image_eq (by rw [eq,hp]),eq,e₁,e₂,e₃⟩

lemma intersection_size {f : Grid → ℕ} (hf : Set.InjOn f (P : Set Grid))
    {U V : Finset Grid} (hu : U ⊆ P) (hv : V ⊆ P) :
    (U.image f ∩ V.image f).card = (U ∩ V).card := by
  have hinj : Set.InjOn f ((U : Set Grid) ∪ (V : Set Grid)) :=
    hf.mono fun _ hz => hz.elim (fun h => hu h) (fun h => hv h)
  rw [← image_inter_of_injOn _ _ hinj,card_image_of_injOn (hf.mono
    (show ((U ∩ V : Finset Grid) : Set Grid) ⊆ P from fun _ hx => hu (mem_inter.mp hx).1))]

lemma even_from_agreement {f : Grid → ℕ} (hf : Set.InjOn f (P : Set Grid))
    {T : Arrangement P a b c} (ha : T.A.image f = S ∩ Y)
    (hb : T.B.image f = S \ Y) (hc : T.C.image f = Y \ S)
    {W : Finset Grid} (hw : W ⊆ P) (he : Agreement T W) :
    Even (W.image f ∩ S).card ∧ Even (W.image f ∩ Y).card := by
  have s := intersection_size hf hw T.a_sub
  have t := intersection_size hf hw T.b_sub
  have u := intersection_size hf hw T.c_sub
  rw [ha] at s
  rw [hb] at t
  rw [hc] at u
  have l := card_sdiff_add_card_inter (W.image f ∩ S) Y
  have r := card_sdiff_add_card_inter (W.image f ∩ Y) S
  rw [inter_assoc] at l
  rw [inter_assoc,inter_comm Y S] at r
  have splitDiff (U V : Finset ℕ) : (W.image f ∩ U) \ V = W.image f ∩ (U \ V) := by
    ext x
    simp only [mem_sdiff,mem_inter,and_assoc]
  rw [splitDiff] at l r
  obtain ⟨hab,hac⟩ := he
  rw [Nat.even_iff,Nat.even_iff]
  omega

end FourRegions
end

open Finset
open scoped Classical
noncomputable section
namespace FourRegions

variable {C : Finset Grid} {i : ℕ} {W : Finset ℕ} {ok : Prop} [Decidable ok]

lemma project_main {u : ℕ → Bool} {q : Bool}
    (hs : ∀ x < 1120, (i,x) ∈ C ↔ ok ∧ x ∈ W) :
    sliceSize C i (mainPiece u q) =
      if ok then (W.filter (fun x => x < 1120 ∧ u x = q)).card else 0 := by
  unfold sliceSize
  by_cases b : ok
  · rw [if_pos b]
    apply congrArg card
    ext x
    simp only [mainPiece,mem_filter,mem_range]
    by_cases hx : x < 1120
    · rw [hs x hx]
      tauto
    tauto
  rw [if_neg b,card_eq_zero]
  apply filter_false_of_mem
  intro x hx h
  exact b ((hs x (mem_range.mp (mem_filter.mp hx).1)).mp h).1

lemma project_extra {k : ℕ} (hk : k < 3)
    (hs : ∀ x ∈ Ico 1120 1129, (i,x) ∈ C ↔ ok ∧ x ∈ W) :
    sliceSize C i (triple k) =
      if ok then (W.filter (fun x => 1120+3*k ≤ x ∧ x < 1123+3*k)).card else 0 := by
  unfold sliceSize
  by_cases b : ok
  · rw [if_pos b]
    apply congrArg card
    ext x
    simp only [triple,mem_filter,mem_Ico]
    by_cases hx : x ∈ Ico 1120 1129
    · rw [hs x hx]
      tauto
    rw [mem_Ico] at hx
    have : ¬(1120+3*k ≤ x ∧ x < 1123+3*k) := by omega
    tauto
  rw [if_neg b,card_eq_zero]
  apply filter_false_of_mem
  intro x hx h
  obtain ⟨ha,hb⟩ := mem_Ico.mp hx
  exact b ((hs x (mem_Ico.mpr ⟨by omega,by omega⟩)).mp h).1

end FourRegions
end

open Finset
open scoped Classical
noncomputable section
namespace FourRegions

/-- A local row has even main intersections and equal gadget parities. -/
structure GoodRow (u : ℕ → Bool) (W : Finset ℕ) : Prop where
  t : (W.filter (fun x => x < 1120 ∧ u x = true)).card % 2 = 0
  f : (W.filter (fun x => x < 1120 ∧ u x = false)).card % 2 = 0
  e₁ : (W.filter (fun x => 1120 ≤ x ∧ x < 1123)).card % 2 =
    (W.filter (fun x => 1123 ≤ x ∧ x < 1126)).card % 2
  e₂ : (W.filter (fun x => 1123 ≤ x ∧ x < 1126)).card % 2 =
    (W.filter (fun x => 1126 ≤ x ∧ x < 1129)).card % 2

lemma fairness_of_rows {K v : ℕ} {u : ℕ → Bool} {P C : Finset Grid}
    (hp : Inside P K v) (hv : v ≤ K)
    (h : ∀ i < K, ∃ (W : Finset ℕ) (ok : Prop), GoodRow u W ∧
      ∀ x, (i,x) ∈ P → ((i,x) ∈ C ↔ ok ∧ x ∈ W)) : Fair u K v C := by
  constructor
  · intro i hi q
    obtain ⟨W,ok,g,hg⟩ := h i hi
    rw [project_main (ok := ok) (W := W) (fun x hx => hg x (hp.base i hi x hx))]
    by_cases ho : ok
    · rw [if_pos ho]
      cases q
      · exact g.f
      · exact g.t
    rw [if_neg ho]
  · intro i hi k hk
    obtain ⟨W,ok,g,hg⟩ := h i (hi.trans_le hv)
    have he (x) (hx : x ∈ Ico 1120 1129) := hg x (hp.extra i hi x hx)
    rw [project_extra hk he,project_extra (by decide : 0 < 3) he]
    split
    · interval_cases k
      · rfl
      · exact g.e₁.symm
      · exact (g.e₁.trans g.e₂).symm
    rfl

end FourRegions
end

open Finset
open scoped Classical
noncomputable section
namespace FourRegions

lemma sizes_for {D S Y : Finset ℕ} {N : ℕ}
    (he : Even S.card) (hf : Even Y.card)
    (ha : threshold N ≤ (S ∩ Y).card) (hb : threshold N ≤ (S \ Y).card)
    (hc : threshold N ≤ (Y \ S).card) (hd : threshold N ≤ (D \ (S ∪ Y)).card) :
    Nonempty (Allocation (S ∩ Y).card (S \ Y).card (Y \ S).card (D \ (S ∪ Y)).card N) := by
  apply allocation ha hb hc hd
  · rw [add_comm,card_sdiff_add_card_inter]
    exact he
  rw [add_comm,inter_comm S Y,card_sdiff_add_card_inter]
  exact hf

lemma encode_marks {D S Y : Finset ℕ} {N : ℕ} {P : Finset Grid} {u : ℕ → Bool}
    (onto : OntoPieces) (hs : S ⊆ D) (hy : Y ⊆ D)
    (h : (mainPiece u true).card = 514) (h' : (mainPiece u false).card = 606)
    (J : Allocation (S ∩ Y).card (S \ Y).card (Y \ S).card (D \ (S ∪ Y)).card N)
    (hp : Inside P J.K J.v) (hn : P.card = 1120*J.K + 9*J.v) :
    ∃ f : Grid → ℕ, Set.InjOn f (P : Set Grid) ∧ P.image f = D ∧ P.card = D.card ∧
      ∀ W ⊆ P, Fair u J.K J.v W →
        Even (W.image f ∩ S).card ∧ Even (W.image f ∩ Y).card := by
  obtain ⟨T,agree⟩ := arrange h h' J hp
  have he := hn.trans (J.total.trans (atom_count hs hy))
  obtain ⟨f,hf,hD,h₁,h₂,h₃⟩ := relabel_four onto hs hy T he
  exact ⟨f,hf,hD,he,fun _ hw hw' => even_from_agreement (T := T) hf h₁ h₂ h₃ hw (agree _ hw')⟩

end FourRegions
end

/- SPDX-License-Identifier: Apache-2.0
Modified from the verified Jr14 Uniform, CliqueRecovery and main modules.
The finite family here includes v = 1120, needed at multiples of 1120. -/
namespace FourRegions
open Finset TLS14 Filter

def UniformClosed (K : ℕ) : Prop :=
  ∀ v : Fin 1121, ∀ a b c d : Fin 1133, ∀ p q r : Bool,
    Stable K v (bv a p) (bv b q) (bv c r) (vec d)
      (amount a p) (amount b q) (amount c r) (countRow d)

lemma eventually_closed : ∃ N, ∀ K, N ≤ K → UniformClosed K := by
  apply eventually_atTop.mp
  unfold UniformClosed
  simp only [eventually_all]
  intro v a b c d p q r
  exact eventually_unique _ _ _ _ _ _ _ _ _ _ _

lemma closed_instance {L : Layout} (h : UniformClosed L.K)
    (hv : L.v < 1121)
    {a b c d : ℕ} (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I) (hd : d ∈ I)
    (p q r : Bool) :
    Stable L.K L.v (bv a p) (bv b q) (bv c r) (vec d)
      (amount a p) (amount b q) (amount c r) (countRow d) :=
  h ⟨_,hv⟩ ⟨_,mem_range.mp ha⟩ ⟨_,mem_range.mp hb⟩
    ⟨_,mem_range.mp hc⟩ ⟨_,mem_range.mp hd⟩ p q r

set_option maxHeartbeats 4000000 in
lemma closed_clique {L : Layout} {e : Pos} {m d : Pos → ℝ} (tests : ∀ r ∈ I, rootTest r = true)
    (hU : UniformClosed L.K) (hv : L.v < 1121)
    (he : e ∈ readers L) (h : Scene L e m d)
    (pairs : ∀ i ∈ active L e d, ∀ j ∈ active L e d, touch L i j) :
    ∀ x ∈ pts L, d x = 0 := by
  obtain ⟨W,hW,fam,h3⟩ := (rep_fam (act_in L e d) pairs).fill
  obtain ⟨i,a,b,c,ht⟩ := fam.triangle h3
  have hs := fam.rows
  rw [ht.eq] at hW hs
  have ha := hs (show link i a ∈ ({link i a,link i b,link i c} : Finset Pos) by simp)
  have hb := hs (show link i b ∈ ({link i a,link i b,link i c} : Finset Pos) by simp)
  have hc := hs (show link i c ∈ ({link i a,link i b,link i c} : Finset Pos) by simp)
  have hab := comparable (i := i) ht.rs
  have hac := comparable (i := i) (ht.rs.trans ht.st)
  have hbc := comparable (i := i) ht.st
  have cover := packets_cover (act_in L e d) hW
  obtain ⟨o,ho,hout,hoff⟩ := outside_packets he cover
  obtain ⟨j,t,hj,hk,hn,hg,rfl⟩ := exterior_form i ht.pos ho
  let flag := fun p => paired (active L e d) (link i p)
  have pass := tested ht.r_in ht.s_in ht.t_in ht.rs ht.st ht.hit_rs ht.hit_st ht.hit_rt
    (tests _ ht.r_in)
  have clear' : Clear (bv a (flag a)) (bv b (flag b)) (bv c (flag c)) (vec t) i j :=
    exterior_clear paired_high paired_high paired_high pass hk hn hg (off_reps hout)
  apply from_zero d
  apply no_scores h hoff
  apply closed_instance hU hv ht.r_in ht.s_in ht.t_in hk (flag a) (flag b) (flag c)
    i j ht.pos.le hj clear' _ _ _ _ (total L d)
  · intro l
    have eq := (packets_sum h ha hb hc hab hac hbc ho hout hoff
      (fun r => pot r l)).trans (pot_equation L d l)
    rw [packet_pot _ _ ht.r_in,packet_pot _ _ ht.s_in,packet_pot _ _ ht.t_in,pot_link] at eq
    exact eq
  · have eq := (packets_sum h ha hb hc hab hac hbc ho hout hoff
      (fun r => (countRow r.2 : ℝ))).trans (parent_equation L d)
    rw [packet_count _ _ ht.r_in,packet_count _ _ ht.s_in,packet_count _ _ ht.t_in,
      count_link] at eq
    exact eq

lemma closed_recovery {L : Layout} (hU : UniformClosed L.K) (hv : L.v < 1121) :
    Recovers L := by
  intro e he m d h
  by_cases hp : ∀ i ∈ active L e d, ∀ j ∈ active L e d, touch L i j
  · exact closed_clique (fun r hr => rootTestPass r (Nat.zero_le r) (mem_range.mp hr))
      hU hv he h hp
  push Not at hp
  obtain ⟨a,ha,b,hb,hn⟩ := hp
  have hs := (full h (region_sub L a) (region_sub L b) (h.bal a ha) (h.bal b hb)
    (not_not.mp hn)).trans (union_subset_union (parent_region L a) (parent_region L b))
  have h1 := act_in L e d ha
  have h2 := act_in L e d hb
  have hz := vacant h h1 h2 hs
  intro z hz'
  by_contra hne
  have hc := difference_ne hz ⟨z,mem_filter.mpr ⟨hz',hne⟩⟩
  rcases hc.eq_or_lt with hh|hh
  · exact no_two h hz hh.symm
  · exact no_many h hz hh h1 h2 hs

end FourRegions

namespace FourRegions
open Finset TLS14

lemma board_inside (L : Layout) : Inside (pts L) L.K L.v := by
  constructor
  · exact fun _ hi _ hx => main_pt hi hx
  · intro i hi x hx
    have h := (mem_Ico.mp hx).2
    exact point_iff.mpr ⟨hi.trans_le L.hv,mem_range.mpr h,.inr ⟨hi,h⟩⟩

lemma board_fair {L : Layout} {a : Pos} (ha : a ∈ readers L) :
    Fair xcls.testBit L.K L.v (region L a) := by
  apply fairness_of_rows (board_inside L) L.hv
  intro i _
  have hr := at_valid ha i
  refine ⟨R (atRow i a),a = link i (atRow i a),?_,?_⟩
  · obtain ⟨ht,hf,h1,h2⟩ := (row_info hr).2.2.2
    exact ⟨ht,hf,h1,h2⟩
  · intro x hx
    constructor
    · exact fun h => ⟨(locate h).1,projection h⟩
    rintro ⟨e,h⟩
    rw [e]
    exact (here hx hr).mpr h

end FourRegions

open TLS14 FourRegions Finset in
theorem Conjectures.TriangleLogSaving.Jg14 : (
open scoped Classical in
let good := fun (D : Finset ℕ) (w : ℕ → ℝ) =>
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
let robust := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ E ∈ H, ∀ w v : ℕ → ℝ, good D w → good D v →
    (∀ U ∈ H.erase E, sq D U w = sq D U v) → ∀ i ∈ D, w i = v i
∃ N : ℕ, 1 ≤ N ∧ ∀ D S Y : Finset ℕ, S ⊆ D → Y ⊆ D →
  Even S.card → Even Y.card → N ≤ (S ∩ Y).card → N ≤ (S \ Y).card →
  N ≤ (Y \ S).card → N ≤ (D \ (S ∪ Y)).card →
  ∃ K : Finset (Finset ℕ), K ⊆ D.powerset ∧ K.card = D.card + 4 ∧
    (∀ U ∈ K, Even (U ∩ S).card ∧ Even (U ∩ Y).card) ∧ robust D K
) := by
  classical
  intro good sq robust
  obtain ⟨N,hN⟩ := eventually_closed
  refine ⟨FourRegions.threshold N,by unfold FourRegions.threshold; omega,?_⟩
  intro D S Y hs hy hS hY ha hb hc hd
  obtain ⟨J⟩ := sizes_for hS hY ha hb hc hd
  let L : Layout := ⟨J.K,J.v,J.pos,J.hv⟩
  obtain ⟨f,hf,hD,hp,hpar⟩ := encode_marks (u := xcls.testBit) onto_of_size hs hy
    first_size second_size J (board_inside L) (card_pts L)
  have hv : L.v < 1121 := Nat.lt_succ_of_le J.hv'
  have recov : Recovers L := closed_recovery (hN J.K J.hK) hv
  refine ⟨(readers L).image (code L f),image_subset_iff.mpr (fun a _ => code_inside hD a),
    ?_,?_,?_⟩
  · rw [card_image_of_injOn (code_inj hf),card_readers,hp]
  · intro U hU
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hU
    exact hpar _ (region_sub L a) (board_fair ha)
  · intro E hE w v hw hv' hh
    exact reconstruct recov hf hD hE w v hw.1 hv'.1 hw.2 hh
