import Mathlib

import Conjectures.CenterManuscripts.QuadDujellaCriterion

/- A signed variant of the smooth squarefree representation theorem.
   We use the plentiful-pair idea of Booker and Pomerance, arXiv 1607.01557,
   with an elementary sieve for small-index subgroups. The expansion argument
   below is the finite-group atom argument. -/
namespace SignedCover
open Finset
open scoped Pointwise
variable {G : Type} [CommGroup G] [DecidableEq G] [Fintype G]

noncomputable def generated (T : Finset G) : Finset G := by
  classical
  exact univ.filter fun u => ∃ n : ℕ, u ∈ T^n

lemma gen_iff {T : Finset G} {u : G} :
    u ∈ generated T ↔ ∃ n : ℕ, u ∈ T^n := by
  classical
  simp [generated]

lemma gen_unit (T : Finset G) : 1 ∈ generated T :=
  gen_iff.mpr ⟨0, by simp⟩

lemma base_sub (T : Finset G) : T ⊆ generated T :=
  fun x hx => gen_iff.mpr ⟨1, by simpa⟩

lemma gen_mp {T : Finset G} {x y : G} (hx : x ∈ generated T)
    (hy : y ∈ generated T) : x*y ∈ generated T := by
  obtain ⟨m,hm⟩ := gen_iff.mp hx
  obtain ⟨n,hn⟩ := gen_iff.mp hy
  exact gen_iff.mpr ⟨m+n, by rw [pow_add];exact mem_mul.mpr ⟨x,hm,y,hn,rfl⟩⟩

lemma gen_mul {T S R : Finset G} (hs : S ⊆ generated T)
    (hr : R ⊆ generated T) : S*R ⊆ generated T :=
  mul_subset_iff.mpr fun _ hx _ hy => gen_mp (hs hx) (hr hy)

lemma gen_shift {T : Finset G} {u : G} (hu : u ∈ generated T) :
    ({u} : Finset G) * generated T = generated T := by
  exact eq_of_subset_of_card_le (gen_mul (singleton_subset_iff.mpr hu) (Subset.refl _))
    (card_singleton_mul u (generated T)).ge

lemma gen_inv {T : Finset G} {u : G} (hu : u ∈ generated T) : u⁻¹ ∈ generated T := by
  have hh := gen_unit T
  rw [← gen_shift hu] at hh
  obtain ⟨x,hx,y,hy,e⟩ := mem_mul.mp hh
  obtain rfl := mem_singleton.mp hx
  rwa [← inv_eq_of_mul_eq_one_right e] at hy

omit [Fintype G] in
lemma extend {T : Finset G} (ht : 1 ∈ T) (S : Finset G) : S ⊆ S*T :=
  fun x hx => mem_mul.mpr ⟨x,hx,1,ht,mul_one x⟩

lemma strict_step {S T : Finset G} (ht : 1 ∈ T) (hs : S.Nonempty)
    (hsub : S ⊆ generated T) (h : S*T ≠ generated T) :
    S.card < (S*T).card := by
  by_contra! hc
  have eq := eq_of_subset_of_card_le (extend ht S) hc
  have hh (n : ℕ) : S * T^n = S := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,← mul_assoc,ih,← eq]
  obtain ⟨u,hu⟩ := hs
  apply h
  rw [← eq]
  refine Subset.antisymm hsub ?_
  intro x hx
  obtain ⟨n,hn⟩ := gen_iff.mp (gen_mp (gen_inv (hsub hu)) hx)
  have hmem : x ∈ S*T^n := mem_mul.mpr ⟨u,hu,_,hn,mul_inv_cancel_left u x⟩
  rwa [hh] at hmem

omit [CommGroup G] [Fintype G] in
lemma card_out {A S : Finset G} (h : S ⊆ A) :
    (A \ S).card + S.card = A.card := by
  rw [card_sdiff_of_subset h, Nat.sub_add_cancel (card_le_card h)]

lemma dual_set {S T : Finset G} (hs : S.Nonempty)
    (hsub : S ⊆ generated T) (h : S*T ≠ generated T) :
    ∃ C : Finset G, C.Nonempty ∧ C ⊆ generated T ∧ C*T ≠ generated T ∧
      C.card + (S*T).card = (generated T).card ∧
      (C*T).card + S.card ≤ (generated T).card := by
  have st := gen_mul hsub (base_sub T)
  have nd : (generated T \ (S*T)).Nonempty := sdiff_nonempty.mpr (fun h' => h (Subset.antisymm st h'))
  let C := (generated T \ (S*T))⁻¹
  have ccard : C.card + (S*T).card = (generated T).card := by
    simp only [C,card_inv,card_out st]
  have cp : (C*T)⁻¹ ⊆ generated T \ S := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_inv.mp hz
    obtain ⟨v,hv,x,hx,rfl⟩ := mem_mul.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_inv.mp hv
    obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
    refine mem_sdiff.mpr ⟨gen_inv (gen_mp (gen_inv hy) (base_sub T hx)),?_⟩
    intro hc
    exact hn (mem_mul.mpr ⟨_,hc,x,hx,by rw [mul_inv_rev,inv_inv,mul_comm,mul_inv_cancel_left]⟩)
  have uc := card_le_card cp
  rw [card_inv] at uc
  have em := card_out hsub
  have np := card_pos.mpr hs
  refine ⟨C,?_,?_,?_,ccard,by omega⟩
  · obtain ⟨y,hy⟩ := nd
    exact ⟨y⁻¹,mem_inv.mpr ⟨y,hy,rfl⟩⟩
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_inv.mp hy
    exact gen_inv (mem_sdiff.mp hz).1
  · intro eq
    rw [eq] at uc
    omega
end SignedCover
namespace SignedCover
open Finset
open scoped Pointwise
variable {G : Type} [CommGroup G] [DecidableEq G] [Fintype G]


def fragment (T A : Finset G) : Prop :=
  A.Nonempty ∧ A ⊆ generated T ∧ A*T ≠ generated T

def fringe (T A : Finset G) : ℕ := (A*T).card - A.card

structure Atom (T A : Finset G) : Prop where
  frag : fragment T A
  small (C : Finset G) : fragment T C → fringe T A ≤ fringe T C
  least (C : Finset G) : fragment T C → fringe T C ≤ fringe T A → A.card ≤ C.card

lemma get_atom {T S : Finset G} (hS : fragment T S) : ∃ A, Atom T A := by
  classical
  let Fs := univ.filter (fragment T)
  have fm (A) : A ∈ Fs ↔ fragment T A := by simp [Fs]
  obtain ⟨B,hB,hBm⟩ := exists_min_image Fs (fringe T) ⟨S,(fm S).mpr hS⟩
  let L := Fs.filter fun A => fringe T A ≤ fringe T B
  obtain ⟨A,hA,hm⟩ := exists_min_image L card
    ⟨B,mem_filter.mpr ⟨hB,le_rfl⟩⟩
  obtain ⟨hf,he⟩ := mem_filter.mp hA
  exact ⟨A, (fm _).mp hf, fun C h => he.trans (hBm C ((fm C).mpr h)),
    fun C h e => hm C (mem_filter.mpr ⟨(fm C).mpr h,e.trans he⟩)⟩

lemma small_atom {T A : Finset G} (ht : 1 ∈ T) (ha : Atom T A) :
    A.card + (A*T).card ≤ (generated T).card := by
  obtain ⟨hn,hs,hd⟩ := ha.frag
  obtain ⟨C,nc,sc,dc,ec,hc⟩ := dual_set hn hs hd
  have le := card_le_card (extend ht A)
  have h := ha.least C ⟨nc,sc,dc⟩ (by unfold fringe;omega)
  omega

lemma atoms_identical {T A B : Finset G} (ht : 1 ∈ T) (ha : Atom T A)
    (hb : fragment T B) (he : A.card = B.card) (hef : (A*T).card = (B*T).card)
    (hd : (A ∩ B).Nonempty) : A = B := by
  let I := A ∩ B
  let U := A ∪ B
  have ua := ha.frag
  have se := small_atom ht ha
  have hi : I*T ⊆ (A*T) ∩ (B*T) := by
    exact subset_inter (mul_subset_mul inter_subset_left (Subset.refl _))
      (mul_subset_mul inter_subset_right (Subset.refl _))
  have ia : I*T ⊆ A*T := hi.trans inter_subset_left
  have fi : fragment T I := by
    refine ⟨hd,inter_subset_left.trans ua.2.1,?_⟩
    intro eq
    exact ua.2.2 (Subset.antisymm (gen_mul ua.2.1 (base_sub T)) (eq ▸ ia))
  have hi' := ha.small I fi
  have ca := card_le_card (extend ht A)
  have ci := card_le_card (extend ht I)
  have le : (U*T).card + (I*T).card ≤ (A*T).card + (B*T).card := by
    unfold U
    rw [union_mul]
    exact (Nat.add_le_add_left (card_le_card hi) _).trans (card_union_add_card_inter _ _).le
  have card : U.card + I.card = A.card + B.card := card_union_add_card_inter A B
  have fU : fragment T U := by
    refine ⟨ua.1.mono subset_union_left,union_subset ua.2.1 hb.2.1,?_⟩
    have cp := card_pos.mpr (show I.Nonempty from hd)
    intro eq
    rw [eq] at le
    unfold fringe at hi'
    omega
  have hu := ha.small U fU
  have cu := card_le_card (extend ht U)
  have eq : fringe T I ≤ fringe T A := by unfold fringe at *;omega
  have lea := ha.least I fi eq
  have e1 : I = A := eq_of_subset_of_card_le inter_subset_left lea
  exact e1.symm.trans (eq_of_subset_of_card_le inter_subset_right (he ▸ lea))

end SignedCover
namespace SignedCover
open Finset
open scoped Pointwise
variable {G : Type} [CommGroup G] [DecidableEq G] [Fintype G]

lemma double_atom {T A : Finset G} (ht : 1 ∈ T) (ha : Atom T A) :
    2 * A.card ≤ (A*T).card := by
  obtain ⟨hn, hs, hd⟩ := ha.frag
  have hns : ¬ A*T ⊆ A := fun e =>
    not_le_of_gt (strict_step ht hn hs hd) (card_le_card e)
  obtain ⟨u,hu,hout⟩ := not_subset.mp hns
  obtain ⟨a,hA,b,hb,rfl⟩ := mem_mul.mp hu
  let B := ({b} : Finset G)*A
  have he : B.card = A.card := card_singleton_mul b A
  have hf : (B*T).card = (A*T).card := by
    unfold B
    rw [mul_assoc,card_singleton_mul]
  have hB : B ⊆ A*T := by
    rw [mul_comm A]
    exact mul_subset_mul (singleton_subset_iff.mpr hb) (Subset.refl _)
  have fb : fragment T B := by
    refine ⟨card_pos.mp (he ▸ card_pos.mpr hn), hB.trans (gen_mul hs (base_sub T)),?_⟩
    intro e
    rw [e] at hf
    exact hd (eq_of_subset_of_card_le (gen_mul hs (base_sub T)) hf.le)
  have dis : Disjoint A B := by
    by_contra h
    have ei := atoms_identical ht ha fb he.symm hf.symm (not_disjoint_iff_nonempty_inter.mp h)
    apply hout
    rw [ei]
    exact mem_mul.mpr ⟨b,mem_singleton_self b,a,hA,mul_comm _ _⟩
  have h := card_le_card (union_subset (extend ht A) hB)
  rw [card_union_of_disjoint dis, he, ← two_mul] at h
  exact h

lemma boundary {T S : Finset G} (ht : 1 ∈ T) (hs : fragment T S) :
    T.card + 2 * S.card ≤ 2 * (S*T).card := by
  obtain ⟨A,ha⟩ := get_atom hs
  obtain ⟨a,ha'⟩ := ha.frag.1
  have h := card_le_card (mul_subset_mul (singleton_subset_iff.mpr ha') (Subset.refl T))
  rw [card_singleton_mul] at h
  have h1 := double_atom ht ha
  have h2 := ha.small S hs
  have h3 := card_le_card (extend ht S)
  unfold fringe at h2
  omega

lemma pow_sub_gen (T : Finset G) (i : ℕ) : T^i ⊆ generated T :=
  fun _ h => gen_iff.mpr ⟨i,h⟩

lemma pow_growth (T : Finset G) (ht : 1 ∈ T) (i : ℕ)
    (h : T^i ≠ generated T) : i*T.card < 2*(T^i).card := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ] at h ⊢
    have f : fragment T (T^i) := ⟨⟨1,one_mem_pow ht⟩, pow_sub_gen T i,h⟩
    have step := boundary ht f
    have ne : T^i ≠ generated T := by
      intro eq
      apply h
      exact Subset.antisymm (gen_mul (pow_sub_gen T i) (base_sub T))
        (by simpa only [eq] using extend ht (T^i))
    have := ih ne
    rw [Nat.succ_mul]
    omega

lemma short_words {T : Finset G} (ht : 1 ∈ T) (l : ℕ)
    (h : Fintype.card G ≤ l * T.card) : T^(2*l) = generated T := by
  by_contra hn
  have q := pow_growth T ht _ hn
  rw [mul_assoc] at q
  have := card_le_univ (T^(2*l))
  omega
end SignedCover
namespace SignedCover
open Finset
open scoped Pointwise
variable {G : Type} [CommGroup G] [DecidableEq G] [Fintype G]

structure Closed (K : Finset G) : Prop where
  unit : 1 ∈ K
  mul {u v : G} : u ∈ K → v ∈ K → u*v ∈ K
  inv {u : G} : u ∈ K → u⁻¹ ∈ K

lemma gen_closed (T : Finset G) : Closed (generated T) :=
  ⟨gen_unit T,gen_mp,gen_inv⟩

noncomputable def spread (K P : Finset G) : Finset G := by
  classical
  exact univ.filter fun z => ∃ u ∈ K, ∃ C ⊆ P, u * (∏ r ∈ C, r) = z

lemma spread_iff {z : G} {K P : Finset G} :
    z ∈ spread K P ↔ ∃ u ∈ K, ∃ C ⊆ P, u * (∏ r ∈ C, r) = z := by
  classical
  simp only [spread,mem_filter,mem_univ,true_and]

lemma spread_mono {K P Q : Finset G} (h : P ⊆ Q) :
    spread K P ⊆ spread K Q := by
  intro z hz
  obtain ⟨u,hu,C,hC,e⟩ := spread_iff.mp hz
  exact spread_iff.mpr ⟨u,hu,C,hC.trans h,e⟩

lemma sub_spread (K P : Finset G) : K ⊆ spread K P :=
  fun z hz => spread_iff.mpr ⟨z,hz,∅,empty_subset _,by simp⟩

lemma spread_step {K P : Finset G} {r : G} (hr : r ∉ P) :
    spread K (insert r P) = spread K P ∪ (({r} : Finset G)*spread K P) := by
  ext z
  constructor
  · intro hz
    obtain ⟨u,hu,C,hC,rfl⟩ := spread_iff.mp hz
    by_cases h : r ∈ C
    · have hs : C.erase r ⊆ P := by
        intro a ha
        exact (mem_insert.mp (hC (mem_of_mem_erase ha))).resolve_left (mem_erase.mp ha).1
      refine mem_union_right _ (mem_mul.mpr ⟨r,mem_singleton_self r,_,
        spread_iff.mpr ⟨u,hu,C.erase r,hs,rfl⟩,?_⟩)
      rw [mul_left_comm, mul_prod_erase _ (fun x => x) h]
    · refine mem_union_left _ (spread_iff.mpr ⟨u,hu,C,?_,rfl⟩)
      intro a ha
      exact (mem_insert.mp (hC ha)).resolve_left (by rintro rfl; contradiction)
  · intro hz
    rcases mem_union.mp hz with hz|hz
    · exact spread_mono (subset_insert ..) hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hz
    obtain rfl := mem_singleton.mp hx
    obtain ⟨u,hu,C,hC,rfl⟩ := spread_iff.mp hy
    refine spread_iff.mpr ⟨u,hu,insert x C,insert_subset_insert x hC,?_⟩
    rw [prod_insert (fun h => hr (hC h)),mul_left_comm]

def fixes (A : Finset G) (u : G) : Prop := ∀ z ∈ A, u*z ∈ A

omit [Fintype G] in
lemma fixes_inv {A : Finset G} {u : G} (h : fixes A u) : fixes A u⁻¹ := by
  have eq : ({u} : Finset G)*A = A :=
    eq_of_subset_of_card_le (mul_subset_iff.mpr fun x hx => (mem_singleton.mp hx).symm ▸ h)
      (card_singleton_mul u A).ge
  intro z hz
  rw [← eq] at hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hz
  obtain rfl := mem_singleton.mp hx
  simpa

lemma fixes_spread {K D : Finset G} (hk : Closed K) {u : G} (hu : u ∈ K) :
    fixes (spread K D) u := by
  intro z hz
  obtain ⟨v,hv,C,hC,rfl⟩ := spread_iff.mp hz
  exact spread_iff.mpr ⟨u*v,hk.mul hu hv,C,hC,mul_assoc ..⟩

lemma fixes_more {K D P : Finset G} {u : G} (h : fixes (spread K D) u)
    (hD : D ⊆ P) : fixes (spread K P) u := by
  intro z hz
  obtain ⟨v,hv,C,hC,rfl⟩ := spread_iff.mp hz
  let E := C ∩ D
  have hh := h _ (spread_iff.mpr ⟨v,hv,E,inter_subset_right,rfl⟩)
  obtain ⟨w,hw,B,hB,e⟩ := spread_iff.mp hh
  have hd : Disjoint B (C \ D) := disjoint_left.mpr fun x hx hx' => (mem_sdiff.mp hx').2 (hB hx)
  refine spread_iff.mpr ⟨w,hw,B ∪ (C \ D),union_subset (hB.trans hD)
    (sdiff_subset.trans hC),?_⟩
  rw [prod_union hd,← mul_assoc,e,mul_assoc,mul_assoc]
  unfold E
  rw [prod_inter_mul_prod_sdiff]
end SignedCover
namespace SignedCover
open Finset
open scoped Pointwise
variable {G : Type} [CommGroup G] [DecidableEq G] [Fintype G]

omit [Fintype G] in
lemma gain {A B K : Finset G} (hk : Closed K)
    (ha : ∀ u ∈ K, fixes A u) (hb : ∀ u ∈ K, fixes B u)
    (hs : A ⊆ B) {z : G} (hf : z ∉ A) (hz : z ∈ B) :
    A.card + K.card ≤ B.card := by
  have ht : ({z} : Finset G)*K ⊆ B := by
    refine mul_subset_iff.mpr ?_
    intro x hx u hu
    rw [mem_singleton.mp hx,mul_comm]
    exact hb u hu z hz
  have hd : Disjoint A (({z} : Finset G)*K) := by
    apply disjoint_left.mpr
    intro w hw hw'
    obtain ⟨v,hv,u,hu,rfl⟩ := mem_mul.mp hw'
    rw [mem_singleton.mp hv,mul_comm] at hw
    exact hf (by simpa using ha u⁻¹ (hk.inv hu) _ hw)
  have := card_le_card (union_subset hs ht)
  rwa [card_union_of_disjoint hd,card_singleton_mul] at this

lemma lower_spread {K P : Finset G} (hk : Closed K)
    (h : ∀ u ∈ P, ¬ fixes (spread K (P.erase u)) u) :
    (P.card+1)*K.card ≤ (spread K P).card := by
  induction P using Finset.induction_on with
  | empty => simpa using card_le_card (sub_spread K ∅)
  | @insert u P hu ih =>
    have hn : ¬ fixes (spread K P) u :=
      by simpa only [erase_insert hu] using h u (mem_insert_self ..)
    have bd := ih (fun v hv he => h v (mem_insert_of_mem hv) (fixes_more he (erase_subset_erase _ (subset_insert ..))))
    unfold fixes at hn
    push Not at hn
    obtain ⟨z,hz,hout⟩ := hn
    have hi : u*z ∈ spread K (insert u P) := by
      rw [spread_step hu]
      exact mem_union_right _ (mem_mul.mpr ⟨u,mem_singleton_self u,z,hz,rfl⟩)
    have hi' := gain hk (fun _ hm => fixes_spread hk hm) (fun _ hm => fixes_spread hk hm)
      (spread_mono (subset_insert u P)) hout hi
    rw [card_insert_of_notMem hu, Nat.succ_mul]
    exact (Nat.add_le_add_right bd _).trans hi'

lemma few_factors {K P : Finset G} (hk : Closed K) {l : ℕ}
    (hl : Fintype.card G ≤ l*K.card) {z : G} (hz : z ∈ spread K P) :
    ∃ u ∈ K, ∃ D ⊆ P, D.card ≤ l ∧ u * (∏ t ∈ D, t) = z := by
  classical
  let A := P.powerset.filter fun D => z ∈ spread K D
  obtain ⟨D,hD,hm⟩ := exists_min_image A card
    ⟨P,mem_filter.mpr ⟨mem_powerset_self _,hz⟩⟩
  obtain ⟨hp,hd⟩ := mem_filter.mp hD
  have hs := mem_powerset.mp hp
  have hh : ∀ u ∈ D, ¬ fixes (spread K (D.erase u)) u := by
    intro u hu hf
    have hi : z ∈ spread K (D.erase u) := by
      have eq := spread_step (K:=K) (notMem_erase u D)
      rw [insert_erase hu] at eq
      rw [eq] at hd
      rcases mem_union.mp hd with hn|hn
      · exact hn
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hn
      rw [mem_singleton.mp hx]
      exact hf _ hy
    exact (not_lt_of_ge (hm (D.erase u) (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset ..).trans hs),hi⟩))) (card_erase_lt_of_mem hu)
  obtain ⟨u,hu,E,he,hz⟩ := spread_iff.mp hd
  have hle := (lower_spread hk hh).trans ((card_le_univ _).trans hl)
  have hpos := card_pos.mpr (show K.Nonempty from ⟨1,hk.unit⟩)
  exact ⟨u,hu,E,he.trans hs,(card_le_card he).trans
    (Nat.le_of_succ_le (Nat.le_of_mul_le_mul_right hle hpos)),hz⟩
end SignedCover
namespace SignedCover
open Finset
open scoped Pointwise
variable {G : Type} [CommGroup G] [DecidableEq G] [Fintype G]

lemma obstruct {H P : Finset G} (hh : Closed H) (hn : spread H P ≠ univ) :
    ∃ K : Finset G, Closed K ∧ H ⊆ K ∧
      ((P \ K).card+2)*K.card ≤ Fintype.card G := by
  classical
  let S := spread H P
  let K := univ.filter (fixes S)
  have km (x) : x ∈ K ↔ fixes S x := by simp [K]
  have hk : Closed K := by
    constructor
    · exact (km _).mpr (by intro z hz;simpa)
    · intro x y hx hy
      refine (km _).mpr ?_
      intro z hz
      rw [mul_assoc]
      exact (km x).mp hx _ ((km y).mp hy z hz)
    · intro x hx
      exact (km _).mpr (fixes_inv ((km x).mp hx))
  have sub : H ⊆ K := fun u hu => (km u).mpr (fixes_spread hh hu)
  let R := P \ K
  have eq : spread K R = S := by
    ext z
    constructor
    · intro h
      obtain ⟨u,hu,D,hd,rfl⟩ := spread_iff.mp h
      exact (km u).mp hu _ (spread_iff.mpr ⟨1,hh.unit,D,hd.trans sdiff_subset,one_mul _⟩)
    · intro h
      obtain ⟨u,hu,D,hd,rfl⟩ := spread_iff.mp h
      have pr : (∏ x ∈ D ∩ K, x) ∈ K := by
        suffices ∀ A : Finset G, A ⊆ K → (∏ x ∈ A,x) ∈ K from this _ inter_subset_right
        intro A
        induction A using Finset.induction_on with
        | empty => simp only [prod_empty];exact fun _ => hk.unit
        | @insert a A hna ih =>
          intro ha
          rw [prod_insert hna]
          exact hk.mul (ha (mem_insert_self ..)) (ih ((subset_insert ..).trans ha))
      refine spread_iff.mpr ⟨_,hk.mul (sub hu) pr,D \ K,
        sdiff_subset_sdiff hd (Subset.refl _),?_⟩
      rw [mul_assoc,prod_inter_mul_prod_sdiff]
  have hlow : (R.card+1)*K.card ≤ S.card := by
    rw [← eq]
    refine lower_spread hk ?_
    intro u hu hfix
    apply (mem_sdiff.mp hu).2
    rw [km,← eq]
    exact fixes_more hfix (erase_subset ..)
  obtain ⟨z,hz,hf⟩ := not_subset.mp
    (show ¬ (univ : Finset G) ⊆ S from fun h => hn (Subset.antisymm (subset_univ _) h))
  have htop := gain hk (fun u hu => (km u).mp hu)
    (B:=univ) (fun _ _ _ _ => mem_univ _) (subset_univ S) hf hz
  rw [card_univ] at htop
  refine ⟨K,hk,sub,?_⟩
  change (R.card+1+1)*K.card ≤ _
  rw [Nat.succ_mul]
  exact (Nat.add_le_add_right hlow _).trans htop
end SignedCover
namespace SignedCover
open Finset
open scoped Pointwise
variable {G : Type} [CommGroup G] [DecidableEq G] [Fintype G]

def pairs (A : Finset G) (e g : G) :=
  A.offDiag.filter fun u => g = u.1*u.2 ∨ g = e*(u.1*u.2)

def rich (A : Finset G) (e : G) (l : ℕ) :=
  univ.filter fun g => g=1 ∨ g=e ∨ 10*l < (pairs A e g).card

def separated (A : Finset G) (e : G) : Prop :=
  ∀ a ∈ A, e*a ∉ A

omit [Fintype G] in
lemma pair_data {A : Finset G} {e g : G} {u : G × G} (h : u ∈ pairs A e g) :
    u.1 ∈ A ∧ u.2 ∈ A ∧ u.1 ≠ u.2 ∧ (g = u.1*u.2 ∨ g = e*(u.1*u.2)) := by
  obtain ⟨ha,hg⟩ := mem_filter.mp h
  exact ⟨(mem_offDiag.mp ha).1,(mem_offDiag.mp ha).2.1,(mem_offDiag.mp ha).2.2,hg⟩

omit [Fintype G] [DecidableEq G] in
lemma partner_unique {A : Finset G} {e g : G} (ha : separated A e)
    {x y z : G} (hy : y ∈ A) (hz : z ∈ A)
    (h : g = x*y ∨ g = e*(x*y)) (k : g = x*z ∨ g = e*(x*z)) : y=z := by
  rcases h with h|h <;> rcases k with k|k
  · exact mul_left_cancel (h.symm.trans k)
  · have eq : y=e*z := mul_left_cancel (h.symm.trans (k.trans (mul_left_comm ..)))
    exact (ha z hz (eq ▸ hy)).elim
  · have eq : z=e*y := mul_left_cancel (k.symm.trans (h.trans (mul_left_comm ..)))
    exact (ha y hy (eq ▸ hz)).elim
  · exact mul_left_cancel (mul_left_cancel (h.symm.trans k))

omit [Fintype G] in
lemma pair_inj {A : Finset G} {e g : G} (ha : separated A e) :
    Set.InjOn Prod.fst (↑(pairs A e g) : Set (G × G)) := by
  rintro ⟨u,v⟩ h ⟨u',v'⟩ h' he
  change u = u' at he
  subst u'
  obtain ⟨_,hv,_,e1⟩ := pair_data h
  obtain ⟨_,hv',_,e2⟩ := pair_data h'
  exact Prod.ext rfl (partner_unique ha hv hv' e1 e2)

omit [Fintype G] in
lemma pair_swap {A : Finset G} {e g : G} {u : G × G} (h : u ∈ pairs A e g) :
    u.swap ∈ pairs A e g := by
  obtain ⟨h1,h2,hn,he⟩ := pair_data h
  refine mem_filter.mpr ⟨mem_offDiag.mpr ⟨h2,h1,hn.symm⟩,?_⟩
  simpa only [Prod.fst_swap,Prod.snd_swap,mul_comm u.2 u.1] using he

omit [Fintype G] in
lemma free_pair {A : Finset G} {e g : G} (ha : separated A e)
    (D : Finset G) (h : 2*D.card < (pairs A e g).card) :
    ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ x ∉ D ∧ y ∉ D ∧ (g=x*y ∨ g=e*(x*y)) := by
  let L := (pairs A e g).filter fun u => u.1 ∈ D
  have bd : L.card ≤ D.card := card_le_card_of_injOn Prod.fst
    (fun _ hi => (mem_filter.mp hi).2) (fun _ hi _ hj =>
      pair_inj ha (mem_filter.mp hi).1 (mem_filter.mp hj).1)
  by_contra hn
  have sub : pairs A e g ⊆ L ∪ L.image Prod.swap := by
    intro u hu
    obtain ⟨hx,hy,hne,he⟩ := pair_data hu
    by_cases h1 : u.1 ∈ D
    · exact mem_union_left _ (mem_filter.mpr ⟨hu,h1⟩)
    have h2 : u.2 ∈ D := by
      by_contra h2
      exact hn ⟨_,hx,_,hy,hne,h1,h2,he⟩
    exact mem_union_right _ (mem_image.mpr ⟨u.swap,mem_filter.mpr ⟨pair_swap hu,h2⟩,Prod.swap_swap _⟩)
  have hle := (card_le_card sub).trans (card_union_le _ _)
  have hle' : (L.image Prod.swap).card ≤ L.card := card_image_le
  omega

lemma many_pairs (A : Finset G) {e : G} (he : e ≠ 1) :
    ∑ g : G, (pairs A e g).card = 2*A.offDiag.card := by
  unfold pairs
  have sc (p : G × G → Prop) [DecidablePred p] :
      (A.offDiag.filter p).card = ∑ u ∈ A.offDiag, (if p u then (1:ℕ) else 0) := by simp
  simp_rw [sc]
  rw [sum_comm]
  have hv (u : G × G) : (∑ g : G, if g=u.1*u.2 ∨ g=e*(u.1*u.2) then 1 else 0 : ℕ) = 2 := by
    have ne : u.1*u.2 ≠ e*(u.1*u.2) :=
      fun eq => he (mul_right_cancel (eq.symm.trans (one_mul _).symm))
    rw [sum_boole]
    have hs : univ.filter (fun g => g=u.1*u.2 ∨ g=e*(u.1*u.2)) = {u.1*u.2,e*(u.1*u.2)} := by
      ext
      simp
    rw [hs]
    simp [ne]
  simp_rw [hv]
  simp [mul_comm]

lemma rich_bound (A : Finset G) {e : G} (he : e ≠ 1) (ha : separated A e) (l : ℕ) :
    2 * (A.card*A.card - A.card) ≤ (rich A e l).card*A.card + Fintype.card G*(10*l) := by
  rw [← offDiag_card,← many_pairs A he]
  have hle (g : G) (_ : g ∈ univ) :
      (pairs A e g).card ≤ (if g ∈ rich A e l then A.card else 0) + (10*l) := by
    split
    · exact (card_le_card_of_injOn Prod.fst (fun _ hx => (pair_data hx).1)
        (pair_inj ha)).trans (Nat.le_add_right ..)
    · rename_i hn
      simp only [rich,mem_filter,mem_univ,true_and,not_or,not_lt] at hn
      exact hn.2.2.trans (Nat.le_add_left ..)
  calc
    _ ≤ _ := sum_le_sum hle
    _ = _ := by rw [sum_add_distrib,← sum_filter];simp
end SignedCover
namespace SignedCover
open Finset
open scoped Pointwise
variable {G : Type} [CommGroup G] [DecidableEq G] [Fintype G]


lemma rich_size {n m l b : ℕ} (hl : 9 ≤ l)
    (hn : 11*l^3 ≤ n) (hm : n ≤ l*(m+1))
    (hb : 2 * (m*m-m) ≤ b*m + n*(10*l)) :
    n ≤ l*b := by
  have hlp : 0 < l := by omega
  have be : 11*l^2 ≤ m+1 := Nat.le_of_mul_le_mul_left
    (by rw [show l*(11*l^2)=11*l^3 by ring];exact hn.trans hm) hlp
  have bm := be
  by_contra! h
  have h' : b ≤ m := by
    by_contra! hlt
    exact h.not_ge (hm.trans (Nat.mul_le_mul_left l hlt))
  have hh : 2 * (m*m-m) ≤ m*m + (l*(m+1))*(10*l) :=
    hb.trans (Nat.add_le_add (Nat.mul_le_mul_right m h') (Nat.mul_le_mul_right _ hm))
  have mm : m ≤ m*m := by nlinarith
  have e1 := Nat.mul_le_mul_right m bm
  have e2 : 10*l^2 ≤ m := by omega
  have e3 : 5*m ≤ l^2*m := Nat.mul_le_mul_right m (by nlinarith)
  have mp : 0 < m := by nlinarith
  rw [Nat.mul_sub, Nat.sub_le_iff_le_add] at hh
  nlinarith only [hh,e1,e2,e3,mp]

lemma index_bound {n m l t b : ℕ} (hl : 9 ≤ l)
    (hn : 11*l^3 ≤ n) (hm : n ≤ l*(m+1))
    (hb : n ≤ l*b) (hi : (t+2)*b ≤ n) (hs : 2*m ≤ b+2*t) :
    2*(t+2) ≤ l := by
  have hlp : 0 < l := by omega
  have hp : 0 < n := lt_of_lt_of_le (by positivity) hn
  have bp : 0 < b := Nat.pos_of_mul_pos_left (hp.trans_le hb)
  have ht : t+2 ≤ l := Nat.le_of_mul_le_mul_right (hi.trans hb) bp
  have be : 11*l^2 ≤ m+1 := Nat.le_of_mul_le_mul_left
    (by rw [show l*(11*l^2)=11*l^3 by ring];exact hn.trans hm) hlp
  by_contra! h
  have hq := Nat.mul_le_mul_right m (show l+1 ≤ 2*(t+2) by omega)
  have hr := Nat.mul_le_mul_left (t+2) hs
  have htl : (t+2)*t ≤ l*l := Nat.mul_le_mul ht (by omega)
  have al : l ≤ l*l := by nlinarith
  nlinarith only [hi,hm,be,hq,hr,htl,hl,al]

lemma error_est (t : ℕ) : (t+1)*(t+2) < 2^(t+3) := by
  induction t with
  | zero => decide
  | succ t ih =>
    rcases t with _|t
    · decide
    · rw [show t.succ.succ+3=t.succ+3+1 by omega,pow_succ]
      nlinarith

lemma error_small {n l t : ℕ} (hn : 2^(l-1) ≤ n) (ht : 2*(t+2) ≤ l) :
    2^t * ((t+1)*(t+2)) < n := by
  have he : 2^(t+(t+3)) ≤ n :=
    le_trans (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega)) hn
  rw [pow_add] at he
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (error_est t) (by positivity)) he

omit [Fintype G] in
lemma index_primes {A P K : Finset G} {e : G} (hk : Closed K) (he : e ∈ K)
    (ha : separated A e) (hp : A ⊆ P) :
    2*A.card ≤ K.card + 2*(P \ K).card := by
  let R := A ∩ K
  have hr : ({e} : Finset G)*R ⊆ K := by
    apply mul_subset_iff.mpr
    intro a h b hb
    rw [mem_singleton.mp h]
    exact hk.mul he (mem_inter.mp hb).2
  have hd : Disjoint R (({e} : Finset G)*R) := by
    apply disjoint_left.mpr
    intro y hy hy'
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_mul.mp hy'
    rw [mem_singleton.mp hu] at hy
    exact ha _ (mem_inter.mp hv).1 (mem_inter.mp hy).1
  have hle := card_le_card (union_subset (show R ⊆ K from inter_subset_right) hr)
  rw [card_union_of_disjoint hd,card_singleton_mul] at hle
  have inc : A ⊆ R ∪ (P \ K) := by
    intro x hx
    by_cases h : x ∈ K
    · exact mem_union_left _ (mem_inter.mpr ⟨hx,h⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hp hx,h⟩)
  have := (card_le_card inc).trans (card_union_le _ _)
  omega
end SignedCover
namespace SignedCover
open Finset
open scoped Pointwise
variable {G : Type} [CommGroup G] [DecidableEq G] [Fintype G]


omit [Fintype G] [DecidableEq G] in
lemma join_sign {e a b u v : G} (he : e*e=1)
    (h : u=a ∨ u=e*a) (k : v=b ∨ v=e*b) :
    u*v=a*b ∨ u*v=e*(a*b) := by
  rcases h with rfl|rfl <;> rcases k with rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr (mul_left_comm ..)
  · exact Or.inr (mul_assoc ..)
  · exact Or.inl (by rw [mul_mul_mul_comm,he,one_mul])

def rep (A D : Finset G) (e z : G) : Prop :=
  ∃ R ⊆ A, Disjoint R D ∧ (z=(∏ u ∈ R,u) ∨ z=e*(∏ u ∈ R,u))

lemma take_one {A : Finset G} {e g : G} (ha : separated A e)
    {l : ℕ} (hg : g ∈ rich A e l) {D : Finset G} (hd : D.card ≤ 5*l) :
    ∃ R ⊆ A, Disjoint R D ∧ R.card ≤ 2 ∧
      (g=(∏ u ∈ R,u) ∨ g=e*(∏ u ∈ R,u)) := by
  rcases (mem_filter.mp hg).2 with rfl|rfl|h
  · exact ⟨∅,empty_subset _,by simp⟩
  · exact ⟨∅,empty_subset _,by simp⟩
  obtain ⟨x,hx,y,hy,ne,dx,dy,hg⟩ := free_pair ha D (g:=g) (by omega)
  refine ⟨{x,y}, insert_subset hx (singleton_subset_iff.mpr hy),by simp [Finset.disjoint_left,dx,dy],by simp [ne],?_⟩
  simpa [ne]

lemma use_pairs {A : Finset G} {e : G} (he : e*e=1) (ha : separated A e)
    {l : ℕ} (k : ℕ) (D : Finset G) (hd : D.card+2*k ≤ 5*l)
    {g : G} (hg : g ∈ (rich A e l)^k) : rep A D e g := by
  induction k generalizing D g with
  | zero =>
    have eq : g=1 := by simpa using hg
    exact ⟨∅,empty_subset _,by simp [eq]⟩
  | succ k ih =>
    rw [pow_succ] at hg
    obtain ⟨v,hv,w,hw,rfl⟩ := mem_mul.mp hg
    obtain ⟨R,hR,hdis,hc,heq⟩ := take_one ha hw (D:=D) (by omega)
    have bd := card_union_le D R
    obtain ⟨U,hU,hud,hue⟩ := ih (D ∪ R) (by omega) hv
    obtain ⟨hu,hur⟩ := disjoint_union_right.mp hud
    refine ⟨U ∪ R,union_subset hU hR,disjoint_union_left.mpr ⟨hu,hdis⟩,?_⟩
    rw [prod_union hur]
    exact join_sign he hue heq

lemma cover_all {A P : Finset G} {e : G} (he : e*e=1) (hne : e≠1)
    (ha : separated A e) (hp : A ⊆ P)
    {l : ℕ} (hl : 9 ≤ l) (hn : 11*l^3 ≤ Fintype.card G)
    (hn' : 2^(l-1) ≤ Fintype.card G) (hm : Fintype.card G ≤ l*(A.card+1))
    (sieve : ∀ K : Finset G, Closed K →
      let t := (P \ K).card
      2^t*((t+1)*(t+2)) < Fintype.card G → Fintype.card G < (t+2)*K.card)
    (z : G) : ∃ D ⊆ P, z=(∏ x ∈ D,x) ∨ z=e*(∏ x ∈ D,x) := by
  let T := rich A e l
  let H := generated T
  have t1 : (1 : G) ∈ T := mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩
  have te : e ∈ T := mem_filter.mpr ⟨mem_univ _,Or.inr (Or.inl rfl)⟩
  have tc : Fintype.card G ≤ l*T.card := rich_size hl hn hm (rich_bound A hne ha l)
  have hc : Fintype.card G ≤ l*H.card := tc.trans (Nat.mul_le_mul_left _ (card_le_card (base_sub T)))
  have eq : spread H P = univ := by
    by_contra hh
    obtain ⟨K,hk,sub,hi⟩ := obstruct (gen_closed T) hh
    have ksize := hc.trans (Nat.mul_le_mul_left _ (card_le_card sub))
    have b := index_primes hk (sub (base_sub T te)) ha hp
    have ti := index_bound hl hn hm ksize hi b
    exact hi.not_gt (sieve K hk (error_small hn' ti))
  have hz : z ∈ spread H P := eq.symm ▸ mem_univ _
  obtain ⟨u,hu,D,hD,hd,rfl⟩ := few_factors (gen_closed T) hc hz
  have hv : u ∈ T^(2*l) := by rw [short_words t1 l tc]; exact hu
  obtain ⟨R,hR,dr,hr⟩ := use_pairs he ha (l:=l) (2*l) D (by omega) hv
  refine ⟨R ∪ D,union_subset (hR.trans hp) hD,?_⟩
  rw [prod_union dr]
  exact join_sign he hr (Or.inl rfl)
end SignedCover
namespace SignedCover
open Finset

def passes (D : Finset ℕ) (x : ℕ) : Prop := ∀ r ∈ D, ¬ r ∣ x

noncomputable def sift (D : Finset ℕ) (n : ℕ) : Finset ℕ := by
  classical
  exact (Ioc 0 n).filter (passes D)

lemma sift_iff {D : Finset ℕ} {x n : ℕ} :
    x ∈ sift D n ↔ (0 < x ∧ x ≤ n) ∧ passes D x := by
  classical
  simp [sift]

lemma sift_add {D : Finset ℕ} {r : ℕ} (hr : r.Prime) (h : r ∉ D)
    (hd : ∀ q ∈ D, Nat.Prime q) (n : ℕ) :
    (sift (insert r D) n).card + (sift D (n/r)).card = (sift D n).card := by
  classical
  have hi (x) : r*x ∈ sift D n ↔ x ∈ sift D (n/r) := by
    rw [sift_iff,sift_iff,Nat.le_div_iff_mul_le hr.pos,mul_comm r x]
    have hf (q) (hq : q ∈ D) : ¬ q ∣ r :=
      fun he => h (((Nat.prime_dvd_prime_iff_eq (hd q hq) hr).mp he) ▸ hq)
    have he : passes D (x*r) ↔ passes D x := by
      constructor
      · exact fun H q hq dv => H q hq (dvd_mul_of_dvd_left dv r)
      · exact fun H q hq dv => H q hq (((hd _ hq).dvd_mul.mp dv).resolve_right (hf q hq))
    rw [he]
    simp only [Nat.mul_pos_iff_of_pos_right hr.pos]
  have left : sift (insert r D) n = (sift D n).filter (fun x => ¬ r ∣ x) := by
    ext x
    simp only [mem_filter,sift_iff,passes,forall_mem_insert]
    tauto
  have right : (sift D (n/r)).image (fun x => r*x) = (sift D n).filter (fun x => r ∣ x) := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact mem_filter.mpr ⟨(hi x).mpr hx,dvd_mul_right ..⟩
    · intro hy
      obtain ⟨hy,⟨x,rfl⟩⟩ := mem_filter.mp hy
      exact mem_image.mpr ⟨x,(hi x).mp hy,rfl⟩
  rw [left,← card_image_of_injective (sift D (n/r)) (mul_right_injective₀ hr.ne_zero),right,add_comm]
  exact card_filter_add_card_filter_not ..

noncomputable def weight (D : Finset ℕ) : ℝ := ∏ q ∈ D,(1-1/(q:ℝ))

lemma weight_unit {D : Finset ℕ} (hd : ∀ q ∈ D, Nat.Prime q) :
    0 ≤ weight D ∧ weight D ≤ 1 := by
  have h (q : ℕ) (hq : q ∈ D) : 0 ≤ 1-1/(q:ℝ) := by
    have hq' : (1:ℝ) ≤ q := by exact_mod_cast (hd q hq).one_lt.le
    exact sub_nonneg.mpr ((div_le_one (by linarith : (0:ℝ)<q)).mpr hq')
  exact ⟨prod_nonneg h,prod_le_one₀ h (fun _ _ => sub_le_self _ (by positivity))⟩

lemma weight_bound {D : Finset ℕ} (hd : ∀ q ∈ D, Nat.Prime q) :
    1 ≤ ((D.card : ℝ) + 1) * weight D := by
  induction D using Finset.induction_on_max with
  | empty => simp [weight]
  | insert r D hr ih =>
    have hp := hd r (mem_insert_self ..)
    have hD : ∀ q ∈ D, Nat.Prime q := fun q hq => hd q (mem_insert_of_mem hq)
    have hne : r ∉ D := fun h => lt_irrefl _ (hr r h)
    have hs : D ⊆ Ico 2 r := fun x hx => mem_Ico.mpr ⟨(hD _ hx).two_le,hr x hx⟩
    have hb := card_le_card hs
    rw [Nat.card_Ico] at hb
    have hp' := hp.two_le
    have hcr : (D.card:ℝ)+2 ≤ r := by exact_mod_cast (show D.card+2 ≤ r by omega)
    have hr' : (0:ℝ) < r := by positivity
    have ha : (D.card:ℝ)+1 ≤ ((D.card:ℝ)+1+1)*(1-1/(r:ℝ)) := by
      field_simp
      nlinarith
    rw [card_insert_of_notMem hne, Nat.cast_add, Nat.cast_one,
      show weight (insert r D) = _ from (prod_insert hne : weight (insert r D) =
        (1-1/(r:ℝ))*weight D), ← mul_assoc]
    exact (ih hD).trans (mul_le_mul_of_nonneg_right ha (weight_unit hD).1)
end SignedCover
namespace SignedCover
open Finset

lemma sift_error {D : Finset ℕ} (hd : ∀ q ∈ D, Nat.Prime q) (n : ℕ) :
    |((sift D n).card:ℝ) - n*weight D| ≤ 2^D.card-1 := by
  induction D using Finset.induction_on generalizing n with
  | empty =>
    have he : sift ∅ n = Ioc 0 n := by ext; simp [sift_iff,passes]
    simp [he,weight]
  | @insert r D hr ih =>
    have hp := hd r (mem_insert_self ..)
    have dd : ∀ q ∈ D, Nat.Prime q := fun q hq => hd q (mem_insert_of_mem hq)
    have de (m : ℕ) := abs_le.mp (ih dd m)
    have hp' : (0:ℝ) < r := by exact_mod_cast hp.pos
    have hx : ((n/r:ℕ):ℝ) ≤ (n:ℝ)/r := Nat.cast_div_le
    have hy : (n:ℝ)/r ≤ ((n/r:ℕ):ℝ)+1 := by
      rw [div_le_iff₀ hp',mul_comm]
      exact_mod_cast (Nat.lt_mul_div_succ n hp.pos).le
    have hw := weight_unit dd
    have hwa := mul_le_mul_of_nonneg_right hx hw.1
    have hwb := mul_le_mul_of_nonneg_right hy hw.1
    have hs : ((sift (insert r D) n).card:ℝ)+(sift D (n/r)).card = (sift D n).card :=
      by exact_mod_cast sift_add hp hr dd n
    have eq : (n:ℝ)*weight (insert r D) = n*weight D - (n:ℝ)/r*weight D := by
      unfold weight
      rw [prod_insert hr]
      ring
    rw [eq,card_insert_of_notMem hr,pow_succ,abs_le]
    constructor <;> linarith [(de n).1,(de n).2,(de (n/r)).1,(de (n/r)).2,hw.2]

lemma sieve_count {D : Finset ℕ} (hd : ∀ q ∈ D, Nat.Prime q) (n : ℕ)
    (he : 2^D.card * ((D.card+1)*(D.card+2)) < n) :
    n < (D.card+2)*(sift D n).card := by
  let t : ℝ := D.card
  let a : ℝ := (sift D n).card
  have hf : (2:ℝ)^D.card*((t+1)*(t+2)) < n := by
    unfold t
    exact_mod_cast he
  have hh : (n:ℝ) ≤ (t+1)*(a+2^D.card) := by
    have hi : (n:ℝ)*weight D ≤ a+2^D.card := by
      unfold a
      linarith [(abs_le.mp (sift_error hd n)).1]
    have hq := mul_le_mul_of_nonneg_left hi (by unfold t; positivity : 0 ≤ t+1)
    have hy := mul_le_mul_of_nonneg_left (weight_bound hd) (by positivity : 0 ≤ (n:ℝ))
    unfold t at *
    nlinarith only [hq,hy]
  have hs := mul_le_mul_of_nonneg_right hh (by unfold t; positivity : 0 ≤ t+2)
  have hfinal : (n:ℝ) < (t+2)*a := by
    apply lt_of_mul_lt_mul_left _ (by unfold t; positivity : 0 ≤ t+1)
    nlinarith only [hs,hf]
  unfold t a at hfinal
  exact_mod_cast hfinal
end SignedCover
namespace SignedCover
open Finset
variable {p : ℕ} [Fact p.Prime]

noncomputable def unitAt (p : ℕ) [Fact p.Prime] (x : ℕ) : (ZMod p)ˣ :=
  if h : (x:ZMod p) = 0 then 1 else Units.mk0 _ h

lemma cast_unit {x : ℕ} (hx : 0 < x) (hp : x < p) :
    (unitAt p x : ZMod p) = (x:ZMod p) := by
  have hn : (x:ZMod p) ≠ 0 := by
    intro h
    have hh := ZMod.val_natCast_of_lt hp
    rw [h,ZMod.val_zero] at hh
    omega
  simp [unitAt,hn]

lemma unit_inj {x y : ℕ} (hx : 0 < x) (hx' : x < p) (hy : 0 < y) (hy' : y < p)
    (h : unitAt p x = unitAt p y) : x=y := by
  have e := congrArg (fun z : (ZMod p)ˣ => (z : ZMod p)) h
  change (unitAt p x:ZMod p)=(unitAt p y:ZMod p) at e
  rw [cast_unit hx hx',cast_unit hy hy',ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt hx',Nat.mod_eq_of_lt hy'] at e
  exact e

lemma unit_prime_inj : Set.InjOn (unitAt p) (↑p.primesBelow : Set ℕ) :=
  fun _ hx _ hy => unit_inj (Nat.prime_of_mem_primesBelow hx).pos
    (Nat.lt_of_mem_primesBelow hx) (Nat.prime_of_mem_primesBelow hy).pos (Nat.lt_of_mem_primesBelow hy)

noncomputable def candidates (p : ℕ) [Fact p.Prime] : Finset (ZMod p)ˣ :=
  p.primesBelow.image (unitAt p)

lemma units_card (p : ℕ) [h : Fact p.Prime] : Fintype.card (ZMod p)ˣ = p-1 := by
  rw [ZMod.card_units_eq_totient, Nat.totient_prime h.out]

lemma by_factors {K : Finset (ZMod p)ˣ} (hk : Closed K) (x : ℕ)
    (hx : 0 < x) (hp : x < p)
    (hc : ∀ q : ℕ, q.Prime → q ∣ x → unitAt p q ∈ K) : unitAt p x ∈ K := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases h1 : x=1
    · subst x
      have eq : unitAt p 1 = 1 := by apply Units.ext; rw [cast_unit hx hp];simp
      exact eq.symm ▸ hk.unit
    obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd h1
    have hlt := Nat.div_lt_self hx hq.one_lt
    have hle := Nat.le_of_dvd hx hd
    have hy := Nat.div_pos hle hq.pos
    have he := Nat.mul_div_cancel' hd
    have hs := ih (x/q) hlt hy (hlt.trans hp)
      (fun r hr hv => hc r hr (dvd_trans hv (Nat.div_dvd_of_dvd hd)))
    have eq : unitAt p x = unitAt p q * unitAt p (x/q) := by
      apply Units.ext
      rw [Units.val_mul,cast_unit hx hp,cast_unit hq.pos (hle.trans_lt hp),
        cast_unit hy (hlt.trans hp),← Nat.cast_mul,he]
    rw [eq]
    exact hk.mul (hc q hq hd) hs

lemma sieve_mod (K : Finset (ZMod p)ˣ) (hk : Closed K) :
    let t := (candidates p \ K).card
    2^t*((t+1)*(t+2)) < Fintype.card (ZMod p)ˣ → Fintype.card (ZMod p)ˣ < (t+2)*K.card := by
  let D := p.primesBelow.filter (fun r => unitAt p r ∉ K)
  have eq : candidates p \ K = D.image (unitAt p) := by
    ext u
    simp only [candidates,mem_sdiff,mem_image,D,mem_filter]
    constructor
    · rintro ⟨⟨r,hr,rfl⟩,hn⟩
      exact ⟨r,⟨hr,hn⟩,rfl⟩
    · rintro ⟨r,⟨hr,hn⟩,rfl⟩
      exact ⟨⟨r,hr,rfl⟩,hn⟩
  have ht : (candidates p \ K).card = D.card := by
    rw [eq,card_image_of_injOn (unit_prime_inj.mono (show (D : Set ℕ) ⊆ p.primesBelow from
      fun _ hx => (mem_filter.mp hx).1))]
  dsimp only
  rw [ht,units_card]
  intro he
  have bd := sieve_count (D:=D) (fun q hq =>
    Nat.prime_of_mem_primesBelow (mem_filter.mp hq).1) (p-1) he
  have si : (sift D (p-1)).card ≤ K.card := by
    apply card_le_card_of_injOn (unitAt p)
    · intro x hx
      obtain ⟨⟨hx,hl⟩,hs⟩ := sift_iff.mp hx
      apply by_factors hk x hx (by omega)
      intro q hq hd
      by_contra hn
      have hle := Nat.le_of_dvd hx hd
      exact hs q (mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨by omega,hq⟩,hn⟩) hd
    · intro x hx y hy
      obtain ⟨⟨hx,hl⟩,_⟩ := sift_iff.mp hx
      obtain ⟨⟨hy,hl'⟩,_⟩ := sift_iff.mp hy
      exact unit_inj hx (by omega) hy (by omega)
  exact bd.trans_le (Nat.mul_le_mul_left _ si)
end SignedCover
namespace SignedCover
open Finset
variable {p : ℕ} [Fact p.Prime]

lemma prime_supply (n : ℕ) (hn : 4 ≤ n) :
    n ≤ (Nat.log 2 n + 1)*n.primeCounting := by
  let l := Nat.log 2 n + 1
  have hlo : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  have hbase : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlt : (n:ℝ) < (2:ℝ)^l := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) n
  have hu := Real.log_le_log (by positivity : (0:ℝ)<n) hlt.le
  rw [Real.log_pow] at hu
  have he := (div_le_iff₀ hlo).mp (Chebyshev.pi_ge_of_four_le hn)
  have hz : (n:ℝ)*Real.log 2 ≤ ((l:ℝ)*n.primeCounting)*Real.log 2 := by
    exact he.trans (by simpa only [mul_left_comm,mul_assoc,mul_comm] using
      mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (n.primeCounting:ℝ)))
  have hw := le_of_mul_le_mul_right hz hbase
  exact_mod_cast hw

lemma cubic (l : ℕ) (hl : 17 ≤ l) : 12*l^3 ≤ 2^(l-1) := by
  induction l, hl using Nat.le_induction with
  | base => decide
  | succ l h ih =>
    rw [show l+1-1=l-1+1 by omega,pow_succ (2:ℕ) (l-1)]
    have hw : 12*(l+1)^3 ≤ 2*(12*l^3) := by
      have e := Nat.pow_le_pow_left (show 5*(l+1) ≤ l*6 by omega) 3
      nlinarith only [e,Nat.zero_le (l^3)]
    exact hw.trans (by rw [mul_comm _ (2:ℕ)]; exact Nat.mul_le_mul_left _ ih)

noncomputable def oddChoices (p : ℕ) [Fact p.Prime] :=
  (p.primesBelow.erase 2).image (unitAt p)

lemma odd_card (hp : 2 < p) : (oddChoices p).card+1 = (p-1).primeCounting := by
  have h2 : 2 ∈ p.primesBelow := Nat.mem_primesBelow.mpr ⟨hp,Nat.prime_two⟩
  unfold oddChoices
  rw [card_image_of_injOn (unit_prime_inj.mono (show (↑(p.primesBelow.erase 2):Set ℕ) ⊆
    p.primesBelow from fun _ h => mem_of_mem_erase h)),card_erase_add_one h2,
    Nat.primesBelow_eq_primesLE_sub_one,Nat.primesLE_card_eq_primeCounting]

lemma odd_sep (hp : 2 < p) : separated (oddChoices p) (-1) := by
  intro a ha hn
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,he⟩ := mem_image.mp hn
  obtain ⟨x2,hx⟩ := mem_erase.mp hx
  obtain ⟨y2,hy⟩ := mem_erase.mp hy
  obtain ⟨xp,px⟩ := Nat.mem_primesBelow.mp hx
  obtain ⟨yp,py⟩ := Nat.mem_primesBelow.mp hy
  have h : (y:ZMod p) = -(x:ZMod p) := by
    rw [← cast_unit py.pos yp,he,Units.val_mul,cast_unit px.pos xp]
    simp
  have hd : p ∣ y+x := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add,h,neg_add_cancel]
  have ho := (Fact.out : Nat.Prime p).odd_of_ne_two (by omega)
  have hx' := px.odd_of_ne_two x2
  have hy' := py.odd_of_ne_two y2
  have nx := px.pos
  obtain ⟨w,hw⟩ := hd
  have hw' : w=1 := by
    by_contra hn
    have wpos : w ≠ 0 := by intro hz;rw [hz,mul_zero] at hw;omega
    have : p*2 ≤ p*w := Nat.mul_le_mul_left p (by omega)
    omega
  rw [hw',mul_one] at hw
  obtain ⟨k,hk⟩ := ho
  obtain ⟨t,ht⟩ := hx'
  obtain ⟨r,hr⟩ := hy'
  omega
end SignedCover
namespace SignedCover
open Finset
variable {p : ℕ} [Fact p.Prime]

def supported (p : ℕ) (z : ZMod p) : Prop :=
  ∃ a : ℕ, a ∣ (∏ r ∈ p.primesBelow,r) ∧ (z=(a:ZMod p) ∨ z= -(a:ZMod p))

lemma enough {l : ℕ} (hp2 : 2 < p) (hl : 9 ≤ l)
    (hn : 2^(l-1) ≤ p-1) (hc : 11*l^3 ≤ p-1) (hm : p-1 ≤ l*(p-1).primeCounting)
    (z : ZMod p) (hz : z ≠ 0) : supported p z := by
  rw [← odd_card hp2] at hm
  rw [← units_card p] at hm hc hn
  have ne : (-1 : (ZMod p)ˣ) ≠ 1 := by
    intro e
    have e' : (-1 : ZMod p)=1 := by simpa using congrArg (fun z : (ZMod p)ˣ => (z:ZMod p)) e
    have h2 : p ∣ 2 := by
      rw [← ZMod.natCast_eq_zero_iff,Nat.cast_two,← one_add_one_eq_two]
      exact neg_eq_iff_add_eq_zero.mp e'
    exact hp2.not_ge (Nat.le_of_dvd (by decide) h2)
  have inc : oddChoices p ⊆ candidates p := image_mono (unitAt p) (erase_subset ..)
  let u := Units.mk0 z hz
  obtain ⟨D,hD,he⟩ := cover_all (by simp : (-1:(ZMod p)ˣ)*(-1)=1) ne
    (odd_sep hp2) inc hl hc hn hm sieve_mod u
  let R := p.primesBelow.filter (fun r => unitAt p r ∈ D)
  have sr : R ⊆ p.primesBelow := filter_subset _ _
  have eq : R.image (unitAt p)=D := by
    ext v
    constructor
    · intro h
      obtain ⟨t,ht,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp ht).2
    · intro h
      obtain ⟨t,ht,rfl⟩ := mem_image.mp (hD h)
      exact mem_image.mpr ⟨t,mem_filter.mpr ⟨ht,h⟩,rfl⟩
  have eqp : (↑(∏ d ∈ D,d) : ZMod p) = ((∏ r ∈ R,r : ℕ):ZMod p) := by
    rw [← eq, prod_image (unit_prime_inj.mono (show (R:Set ℕ) ⊆ p.primesBelow from sr)),
      Units.coe_prod,Nat.cast_prod]
    exact prod_congr rfl (fun r hr => cast_unit (Nat.prime_of_mem_primesBelow (sr hr)).pos
      (Nat.lt_of_mem_primesBelow (sr hr)))
  refine ⟨_, prod_dvd_prod_of_subset R _ (fun x => x) sr, ?_⟩
  change (u:ZMod p)=_ ∨ (u:ZMod p)=_
  rw [← eqp]
  rcases he with h|h
  · exact Or.inl (by rw [h])
  · right;rw [h,Units.val_mul];simp

lemma large_primes (hp : 65536 ≤ p-1) (z : ZMod p) (hz : z ≠ 0) : supported p z := by
  have hp2 : 2 < p := by omega
  let l := Nat.log 2 (p-1)+1
  have hl : 17 ≤ l := Nat.succ_le_succ
    (Nat.le_log_of_pow_le (by decide : 1 < (2:ℕ)) (by norm_num;omega))
  have hn : 2^(l-1) ≤ p-1 := Nat.pow_log_le_self 2 (by omega)
  apply enough hp2 (l:=l) (by omega) hn _ (prime_supply _ (by omega)) z hz
  exact le_trans (by omega : 11*l^3 ≤ 12*l^3) ((cubic l hl).trans hn)
end SignedCover

namespace SignedCover
open Finset

/- The finite range uses binary masks of divisors of a primorial. Each mask
   serves a full dyadic interval of moduli. The value at position j on the
   reversed mask certifies the divisor M-j. -/
def primeTest (x : ℕ) : Bool :=
  if x ≤ 256 then decide x.Prime else Nat.gcd x (Nat.factorial 256) == 1

lemma prime_test {x : ℕ} (hx : x ≤ 65536) : primeTest x = true ↔ x.Prime := by
  unfold primeTest
  split
  · exact decide_eq_true_iff
  · rename_i h
    rw [beq_iff_eq]
    change x.Coprime (Nat.factorial 256) ↔ _
    constructor
    · intro hp
      have hm := (Nat.coprime_factorial_iff (by omega : x ≠ 1)).mp hp
      by_contra hn
      have := Nat.minFac_sq_le_self (by omega : 0 < x) hn
      nlinarith
    · exact fun hq => hq.coprime_factorial_of_lt (by omega)

def startProd : ℕ → ℕ → ℕ
  | 0, a => if primeTest a then a else 1
  | k+1, a => startProd k a * startProd k (a+2^k)

lemma start_prod (k a : ℕ) :
    startProd k a = ∏ i ∈ Ico a (a+2^k), if primeTest i then i else 1 := by
  induction k generalizing a with
  | zero => simp [startProd]
  | succ k ih =>
    rw [startProd,ih,ih,prod_Ico_consecutive _ (Nat.le_add_right ..) (Nat.le_add_right ..)]
    rw [pow_succ,mul_two,add_assoc]

lemma small_support {p k : ℕ} (hl : 2^k ≤ p) (hu : p ≤ 65536) :
    startProd k 0 ∣ ∏ i ∈ p.primesBelow, i := by
  rw [start_prod,zero_add,← prod_filter]
  apply prod_dvd_prod_of_subset
  intro i hi
  obtain ⟨hs,ht⟩ := mem_filter.mp hi
  have h := (mem_Ico.mp hs).2
  exact Nat.mem_primesBelow.mpr ⟨by omega,(prime_test (by omega)).mp ht⟩

def mask (f : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, a => if f a then 1 else 0
  | k+1,a => mask f k a ||| (mask f k (a+2^k) <<< (2^k))

lemma bit_of_mask (f : ℕ → Bool) (k a i : ℕ)
    (h : (mask f k a).testBit i = true) : i < 2^k ∧ f (a+i) = true := by
  induction k generalizing a i with
  | zero =>
    rw [mask] at h
    split at h
    · rename_i he
      obtain rfl := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h
      simpa using he
    · simp at h
  | succ k ih =>
    rw [mask,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true] at h
    rw [pow_succ]
    rcases h with h|h
    · obtain ⟨hi,hf⟩ := ih _ _ h
      exact ⟨by omega,hf⟩
    · obtain ⟨hs,ht⟩ := Bool.and_eq_true_iff.mp h
      have he := of_decide_eq_true hs
      obtain ⟨hi,hf⟩ := ih _ _ ht
      rw [show a+2^k+(i-2^k)=a+i by omega] at hf
      exact ⟨by omega,hf⟩

def takeMask (D : ℕ) (k : ℕ) := mask (fun n => Nat.mod D n == 0) k 0
def backMask (D : ℕ) (k : ℕ) := mask (fun n => Nat.mod D (2^k-n) == 0) k 0

def window (p f b M : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => (window p f b M j) ||| (f >>> (j*p)) ||| (b >>> (M-(j+1)*p))

def doneAt (p f b M : ℕ) :=
  let cover := (1 <<< p)-1
  !(primeTest p) || ((window p f b M 16 &&& cover) == cover)

def testRange (f b M : ℕ) : ℕ → ℕ → Bool
  | 0,a => doneAt a f b M
  | k+1,a => testRange f b M k a && testRange f b M k (a+2^k)

def batch (k : ℕ) :=
  let D := startProd k 0
  testRange (takeMask D (k+5)) (backMask D (k+5)) (2^(k+5)) k (2^k)
end SignedCover

namespace SignedCover
open Finset

lemma window_correct {p D k : ℕ} (hd : D ∣ ∏ r ∈ p.primesBelow,r)
    (i : ℕ) (hi : 0 < i) (hp : i < p)
    (j : ℕ) (hj : j*p ≤ 2^k)
    (hw : (window p (takeMask D k) (backMask D k) (2^k) j).testBit i = true) :
    supported p (i:ZMod p) := by
  induction j with
  | zero =>
    rw [window,Nat.testBit_one_eq_true_iff_self_eq_zero] at hw
    omega
  | succ j ih =>
    rw [window,Nat.testBit_or,Nat.testBit_or,Nat.testBit_shiftRight,
      Nat.testBit_shiftRight,Bool.or_eq_true,Bool.or_eq_true] at hw
    rcases hw with (h|h)|h
    · exact ih (by rw [Nat.succ_mul] at hj;omega) h
    · obtain ⟨_,he⟩ := bit_of_mask _ _ _ _ h
      change (Nat.mod D (0+(j*p+i)) == 0) = true at he
      rw [zero_add,beq_iff_eq] at he
      exact ⟨_,dvd_trans (Nat.dvd_of_mod_eq_zero he) hd, Or.inl (by
        simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,zero_add])⟩
    · obtain ⟨_,he⟩ := bit_of_mask _ _ _ _ h
      change (Nat.mod D (2^k - (0+(2^k-(j+1)*p+i))) == 0) = true at he
      have h1 : i ≤ (j+1)*p := by rw [Nat.succ_mul];omega
      rw [show 2^k - (0+(2^k-(j+1)*p+i))=(j+1)*p-i by omega,beq_iff_eq] at he
      exact ⟨_,dvd_trans (Nat.dvd_of_mod_eq_zero he) hd, Or.inr (by
        rw [Nat.cast_sub h1,Nat.cast_mul,ZMod.natCast_self,mul_zero,zero_sub,neg_neg])⟩

lemma range_at (f b M k a p : ℕ) (h : testRange f b M k a = true)
    (hl : a ≤ p) (hu : p < a+2^k) : doneAt p f b M = true := by
  induction k generalizing a with
  | zero =>
    rw [pow_zero] at hu
    obtain rfl := show a=p by omega
    exact h
  | succ k ih =>
    rw [testRange,Bool.and_eq_true_iff] at h
    rw [pow_succ] at hu
    by_cases hh : p < a+2^k
    · exact ih a h.1 hl hh
    · exact ih _ h.2 (le_of_not_gt hh) (by omega)

lemma by_batch {k p : ℕ} (h : batch k = true) (hl : 2^k ≤ p) (hu : p < 2^(k+1))
    (hp : p.Prime) (hp' : p ≤ 65536) (z : ZMod p) (hz : z ≠ 0) : supported p z := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let D := startProd k 0
  let K := k+5
  have hw := range_at (takeMask D K) (backMask D K) (2^K) k (2^k) p h hl
    (by rw [pow_succ] at hu;omega)
  have hm := (prime_test hp').mpr hp
  simp only [doneAt,hm,Bool.not_true,Bool.false_or,beq_iff_eq,Nat.shiftLeft_eq,one_mul] at hw
  have hv := congrArg (fun t : ℕ => t.testBit z.val) hw
  have lt := z.val_lt
  simp only [Nat.testBit_and,Nat.testBit_two_pow_sub_one,decide_eq_true lt,Bool.and_true] at hv
  have hpos : 0 < z.val := Nat.pos_of_ne_zero fun h =>
    hz (by rw [← ZMod.natCast_zmod_val z,h,Nat.cast_zero])
  have he : 16*p ≤ 2^K := by
    unfold K
    rw [pow_add]
    rw [pow_succ] at hu
    omega
  have ans := window_correct (small_support hl hp') z.val hpos lt 16 he hv
  rwa [ZMod.natCast_zmod_val] at ans
end SignedCover

namespace SignedCover
open Finset

def blockCount : ℕ → ℕ → ℕ
  | 0, a => if primeTest a then 1 else 0
  | k+1,a => blockCount k a + blockCount k (a+2^k)

lemma block_count (k a : ℕ) :
    blockCount k a = ∑ i ∈ Ico a (a+2^k), if primeTest i then 1 else 0 := by
  induction k generalizing a with
  | zero => simp [blockCount,filter_singleton];split <;> simp_all
  | succ k ih =>
    rw [blockCount,ih,ih,sum_Ico_consecutive _ (Nat.le_add_right ..) (Nat.le_add_right ..)]
    rw [pow_succ,mul_two,add_assoc]

def totalCount : ℕ → ℕ
  | 0 => 0
  | j+1 => totalCount j + blockCount 10 (j*1024)

lemma total_count (j : ℕ) :
    totalCount j = ∑ i ∈ Ico 0 (j*1024), if primeTest i then 1 else 0 := by
  induction j with
  | zero => simp [totalCount]
  | succ j ih =>
    rw [totalCount,ih,block_count,sum_Ico_consecutive _ (Nat.zero_le _) (Nat.le_add_right ..),
      Nat.succ_mul]
    rfl

lemma total_bound {j n : ℕ} (h : j*1024 ≤ n) (hn : n ≤ 65536) :
    totalCount j ≤ n.primeCounting := by
  rw [total_count,← sum_filter,← Nat.primesLE_card_eq_primeCounting]
  simp only [sum_const,nsmul_eq_mul,mul_one]
  apply card_le_card
  intro i hi
  obtain ⟨hl,ht⟩ := mem_filter.mp hi
  have hle := (mem_Ico.mp hl).2
  exact Nat.mem_primesLE.mpr ⟨by omega,(prime_test (by omega)).mp ht⟩

def scale (j : ℕ) := if j<11 then 9 else if j<16 then 10 else if j<24 then 11 else 12

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 100000 in
lemma grid_check : ((List.range 64).all fun j =>
    decide (8 ≤ j → 9 ≤ scale j ∧ 2^(scale j - 1) ≤ j*1024 ∧
      11*(scale j)^3 ≤ j*1024 ∧ (j+1)*1024 ≤ scale j*totalCount j)) = true := by
  decide +kernel

lemma grid {n : ℕ} (hl : 8192 ≤ n) (hu : n < 65536) :
    ∃ l : ℕ, 9 ≤ l ∧ 2^(l-1) ≤ n ∧ 11*l^3 ≤ n ∧ n ≤ l*n.primeCounting := by
  let j := n/1024
  have hj : j ∈ List.range 64 := List.mem_range.mpr (by unfold j;omega)
  have h : j*1024 ≤ n := by unfold j;omega
  have h' : n ≤ (j+1)*1024 := by unfold j;omega
  have ht := of_decide_eq_true (List.all_eq_true.mp grid_check j hj)
  obtain ⟨ha,hb,hc,hd⟩ := ht (by unfold j;omega)
  exact ⟨_,ha,hb.trans h,hc.trans h,le_trans h'
    (hd.trans (Nat.mul_le_mul_left _ (total_bound h hu.le)))⟩
end SignedCover

namespace SignedCover
set_option maxHeartbeats 700000000 in
set_option maxRecDepth 200000 in
theorem batch_1 : batch 1 = true := by decide +kernel
set_option maxHeartbeats 700000000 in
set_option maxRecDepth 200000 in
theorem batch_2 : batch 2 = true := by decide +kernel
set_option maxHeartbeats 700000000 in
set_option maxRecDepth 200000 in
theorem batch_3 : batch 3 = true := by decide +kernel
set_option maxHeartbeats 700000000 in
set_option maxRecDepth 200000 in
theorem batch_4 : batch 4 = true := by decide +kernel
set_option maxHeartbeats 700000000 in
set_option maxRecDepth 200000 in
theorem batch_5 : batch 5 = true := by decide +kernel
set_option maxHeartbeats 700000000 in
set_option maxRecDepth 200000 in
theorem batch_6 : batch 6 = true := by decide +kernel
set_option maxHeartbeats 700000000 in
set_option maxRecDepth 200000 in
theorem batch_7 : batch 7 = true := by decide +kernel
set_option maxHeartbeats 700000000 in
set_option maxRecDepth 200000 in
theorem batch_8 : batch 8 = true := by decide +kernel
end SignedCover

namespace SignedCover
set_option maxHeartbeats 700000000 in
set_option maxRecDepth 200000 in
theorem batch_9 : batch 9 = true := by decide +kernel
set_option maxHeartbeats 700000000 in
set_option maxRecDepth 200000 in
theorem batch_10 : batch 10 = true := by decide +kernel
set_option maxHeartbeats 700000000 in
set_option maxRecDepth 200000 in
theorem batch_11 : batch 11 = true := by decide +kernel
set_option maxHeartbeats 700000000 in
set_option maxRecDepth 200000 in
theorem batch_12 : batch 12 = true := by decide +kernel
end SignedCover

namespace SignedCover
open Finset
lemma checked {k : ℕ} (hl : 1 ≤ k) (hu : k ≤ 12) : batch k=true := by
  interval_cases k
  · exact batch_1
  · exact batch_2
  · exact batch_3
  · exact batch_4
  · exact batch_5
  · exact batch_6
  · exact batch_7
  · exact batch_8
  · exact batch_9
  · exact batch_10
  · exact batch_11
  · exact batch_12

theorem signed_smooth {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (z : ZMod p) (hz : z ≠ 0) : supported p z := by
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases h : 65536 ≤ p-1
  · exact large_primes h z hz
  by_cases h8 : 8192 ≤ p-1
  · obtain ⟨l,ha,hb,hc,hd⟩ := grid h8 (by omega)
    exact enough hp2 ha hb hc hd z hz
  have lo := Nat.pow_log_le_self 2 hp.ne_zero
  have hi := Nat.lt_pow_succ_log_self (by decide : 1<(2:ℕ)) p
  have pos := Nat.le_log_of_pow_le (by decide : 1<(2:ℕ))
    (by omega : 2^1 ≤ p)
  have lim : Nat.log 2 p ≤ 12 := by
    by_contra! j
    have hle := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 13 ≤ Nat.log 2 p by omega)
    have hn : p ≠ 8192 := by rintro rfl;norm_num at hp
    norm_num at hle
    omega
  exact by_batch (checked pos lim) lo hi hp (by omega) z hz

end SignedCover

namespace UniformQuad
open Finset

/- We use Taoyu Zhu's arithmetic progression construction for the
   nonperiodicity theorem, and the community's congruence criterion. -/
def Q (m : ℕ) (b : ℤ) := ∃ A B : Fin 4 → ℤ, (∀ i, A i ≠ 0) ∧
    Function.Injective (fun i => (A i,B i)) ∧ (∀ i j, i ≠ j → ∃ R : Polynomial ℤ,
    (Polynomial.C (A i)*Polynomial.X + Polynomial.C (B i)) *
    (Polynomial.C (A j)*Polynomial.X + Polynomial.C (B j)) +
    (Polynomial.C (2*(m:ℤ))*Polynomial.X + Polynomial.C b) = R^2)

def allRoots (m : ℕ) := ∀ z : ℤ, Q m (z^2)

def LocalTest (g l : ℕ) (h : ℤ) :=
  (2:ℤ) ∣ h-g ∧ ((8 ∣ l ∧ ((16:ℤ) ∣ h-g ∨ (16:ℤ) ∣ h-9*g)) ∨
    (3 ∣ l ∧ (3:ℤ) ∣ h-g) ∨ (9 ∣ l ∧ (9:ℤ) ∣ h) ∨
    ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ l ∧ (p:ℤ) ∣ (h-g)*(h-9*g)*(9*h-g))

lemma test {m : ℕ} {b : ℤ} (hm : 0 < m) : Q m b ↔
    ∃ g : ℕ, 0 < g ∧ g ∣ m ∧ (g:ℤ) ∣ b ∧ LocalTest g (m/g) (b/g) :=
  Conjectures.CenterManuscripts.QuadDujellaCriterion m b hm

lemma works {m g : ℕ} {b h : ℤ} (hm : 0 < m) (hg : 0 < g) (hd : g ∣ m)
    (e : b=(g:ℤ)*h) (ht : LocalTest g (m/g) h) : Q m b := by
  refine (test hm).mpr ⟨g,hg,hd,⟨h,e⟩,?_⟩
  rw [e, Int.mul_ediv_cancel_left _ (by positivity : (g:ℤ) ≠ 0)]
  exact ht

lemma split_free {P g l q : ℕ} (sf : Squarefree P) (e : g*l=8*P)
    (hq : q.Prime) (ho : 2 < q) (hl : q ∣ l) : ¬ q ∣ g := by
  intro hg
  have hh := Nat.mul_dvd_mul hg hl
  rw [e] at hh
  have hc := (Nat.coprime_primes hq Nat.prime_two).mpr (by omega)
  have h8 : Nat.Coprime (q*q) 8 := by
    rw [show 8=(2:ℕ)^3 by decide]
    exact (hc.mul_left hc).pow_right _
  exact Nat.squarefree_iff_prime_squarefree.mp sf q hq (h8.dvd_of_dvd_mul_left hh)

lemma no_nine {P g l : ℕ} (sf : Squarefree P) (e : g*l=8*P) : ¬9 ∣ l := by
  intro h
  have hd : 9 ∣ 8*P := e ▸ dvd_mul_of_dvd_right h g
  exact Nat.squarefree_iff_prime_squarefree.mp sf 3 Nat.prime_three
    ((show Nat.Coprime 9 8 by decide).dvd_of_dvd_mul_left hd)

lemma odd_prime_fail {q g : ℕ} {h : ℤ} (hq : q.Prime) (h5 : 5 ≤ q)
    (hg : ¬ q ∣ g) (hd : (q:ℤ) ∣ h) :
    ¬ (q:ℤ) ∣ (h-g)*(h-9*g)*(9*h-g) := by
  have hp : Prime (q:ℤ) := Nat.prime_iff_prime_int.mp hq
  have h9 : ¬(q:ℤ) ∣ 9 := by
    intro hi
    have dvd : q ∣ (3:ℕ)*3 := by exact_mod_cast hi
    have h3 := (hq.dvd_mul.mp dvd).elim id id
    have := Nat.le_of_dvd (by decide : 0 < (3:ℕ)) h3
    omega
  have ng : ¬(q:ℤ) ∣ g := by exact_mod_cast hg
  intro hf
  rcases hp.dvd_or_dvd hf with ht|ht
  · rcases hp.dvd_or_dvd ht with h1|h2
    · exact ng (by simpa using dvd_sub hd h1)
    · have dv : (q:ℤ) ∣ 9*g := by simpa using dvd_sub hd h2
      exact ng ((hp.dvd_or_dvd dv).resolve_left h9)
  · exact ng (by simpa using dvd_sub (hd.mul_left 9) ht)

lemma obstruction {P : ℕ} (hP : 0 < P) (sf : Squarefree P) (he : 2 ∣ P) :
    ¬ allRoots (8*P) := by
  intro h
  obtain ⟨B,hB⟩ := he
  obtain ⟨g,hg,hd,_,ht⟩ := (test (by positivity : 0 < 8*P)).mp (h (2*P))
  set l := 8*P/g
  have e : g*l=8*P := Nat.mul_div_cancel' hd
  have eh : (2*(P:ℤ))^2=(g:ℤ)*(l*B) := by
    rw [← mul_assoc,← Nat.cast_mul,e,hB]
    push_cast
    ring
  rw [eh,Int.mul_ediv_cancel_left _ (by positivity : (g:ℤ)≠0)] at ht
  obtain ⟨hy,h8|h3|h9|⟨q,hq,h5,hql,hqf⟩⟩ := ht
  · obtain ⟨r,hr⟩ := h8.1
    have dg : g ∣ P := by
      refine ⟨r,?_⟩
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < (8:ℕ))
      rw [← e,hr]
      ring
    have h4 : ¬ 4 ∣ g := fun d => Nat.squarefree_iff_prime_squarefree.mp sf 2 Nat.prime_two (dvd_trans d dg)
    have d8 : (8:ℤ) ∣ (l:ℤ)*B := dvd_mul_of_dvd_left (by exact_mod_cast h8.1) _
    have := h8.2
    omega
  · have h3g := split_free sf e Nat.prime_three (by decide) h3.1
    have hdv : (3:ℤ) ∣ (l:ℤ)*B := dvd_mul_of_dvd_left (by exact_mod_cast h3.1) _
    have := h3.2
    omega
  · exact no_nine sf e h9.1
  · exact odd_prime_fail hq h5 (split_free sf e hq (by omega) hql)
      (dvd_mul_of_dvd_left (by exact_mod_cast hql) _) hqf
end UniformQuad

namespace UniformQuad
open Finset

def steps (p : ℕ) := ∏ r ∈ p.primesBelow,r

lemma steps_eq (p : ℕ) : steps p = primorial (p-1) := by
  unfold steps
  rw [Nat.primesBelow_eq_primesLE_sub_one]
  rfl

lemma steps_pos (p : ℕ) : 0 < steps p := steps_eq p ▸ primorial_pos _

lemma prime_in {p q : ℕ} (hq : q.Prime) (hl : q < p) : q ∣ steps p :=
  dvd_prod_of_mem (fun r => r) (Nat.mem_primesBelow.mpr ⟨hl,hq⟩)

lemma first_gap {p : ℕ} {w : ℤ} (hp : p.Prime) (hw : 2 ∣ w) (hn : ¬(p:ℤ) ∣ w) :
    ∃ q : ℕ, q.Prime ∧ 2 < q ∧ q ≤ p ∧ ¬(q:ℤ) ∣ w ∧ (steps q : ℤ) ∣ w := by
  classical
  have ex : ∃ q : ℕ, q.Prime ∧ ¬(q:ℤ) ∣ w := ⟨p,hp,hn⟩
  let q := Nat.find ex
  obtain ⟨hq,hqn⟩ := Nat.find_spec ex
  have hlo : 2 < q := by
    have h2 : q ≠ 2 := by
      intro he
      apply hqn
      change (q:ℤ) ∣ w
      simpa [he] using hw
    exact lt_of_le_of_ne hq.two_le (Ne.symm h2)
  refine ⟨q,hq,hlo,Nat.find_min' ex ⟨hp,hn⟩,hqn,?_⟩
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
  apply prod_primes_dvd
  · exact fun _ hr => (Nat.prime_of_mem_primesBelow hr).prime
  intro r hr
  have hd : (r:ℤ) ∣ w := by
    by_contra hh
    exact Nat.find_min ex (Nat.lt_of_mem_primesBelow hr)
      ⟨Nat.prime_of_mem_primesBelow hr,hh⟩
  simpa using Int.natAbs_dvd_natAbs.mpr hd

lemma cover_gap {p e : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (he : 2 ≤ e)
    (w : ℤ) (hw : 2 ∣ w) :
    ∃ q a : ℕ, q.Prime ∧ 2 < q ∧ 0 < a ∧ a*q ∣ steps p*p^e ∧
      ∃ v : ℤ, w=a*v ∧ (q:ℤ) ∣ (a:ℤ)*(v^2-1) := by
  by_cases hd : (p:ℤ) ∣ w
  · obtain ⟨v,hv⟩ := hd
    refine ⟨p,p,hp,by omega,hp.pos,?_,v,hv,dvd_mul_right ..⟩
    exact dvd_mul_of_dvd_right (by rw [← sq];exact pow_dvd_pow _ he) _
  obtain ⟨q,hq,h2,hqp,hn,hdw⟩ := first_gap hp hw hd
  have hz : (w:ZMod q) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd w q).mp hn
  obtain ⟨a,ha,hs⟩ := SignedCover.signed_smooth hq h2 w hz
  have dap : a ∣ steps p := dvd_trans ha (prod_dvd_prod_of_subset _ _ (fun r => r)
    (fun r hr => Nat.mem_primesBelow.mpr ⟨(Nat.lt_of_mem_primesBelow hr).trans_le hqp,
      Nat.prime_of_mem_primesBelow hr⟩))
  have da : (a:ℤ) ∣ w := dvd_trans (by exact_mod_cast ha : (a:ℤ) ∣ steps q) hdw
  have nqa : ¬ q ∣ a := fun h => hn (dvd_trans (by exact_mod_cast h : (q:ℤ) ∣ a) da)
  have ap : 0 < a := Nat.pos_of_dvd_of_pos dap (steps_pos _)
  have qdv : q ∣ steps p*p^e := by
    rcases hqp.eq_or_lt with rfl|hlt
    · exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
    · exact dvd_mul_of_dvd_left (prime_in hq hlt) _
  have hcop := (hq.coprime_iff_not_dvd.mpr nqa).symm
  obtain ⟨v,hv⟩ := da
  refine ⟨q,a,hq,h2,ap,hcop.mul_dvd_of_dvd_of_dvd (dvd_mul_of_dvd_left dap _) qdv,v,hv,?_⟩
  have hs2 : (q:ℤ) ∣ w^2-(a:ℤ)^2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rcases hs with hs|hs <;> simp [hs]
  have hf : (q:ℤ) ∣ (a:ℤ)*((a:ℤ)*(v^2-1)) := by
    rw [show (a:ℤ)*((a:ℤ)*(v^2-1))=w^2-(a:ℤ)^2 by rw [hv];ring]
    exact hs2
  exact ((Nat.prime_iff_prime_int.mp hq).dvd_or_dvd hf).resolve_left (by exact_mod_cast nqa)
end UniformQuad

namespace UniformQuad
open Finset

lemma eight_odd (a : ℤ) (h : ¬2 ∣ a) : a^2 % 8 = 1 := by
  have hmod : a % 8 ≡ a [ZMOD 8] := Int.emod_emod ..
  have e := hmod.pow 2
  change (a % 8)^2 % 8 = a^2 % 8 at e
  have ht : a % 8=1 ∨ a % 8=3 ∨ a % 8=5 ∨ a % 8=7 := by omega
  rcases ht with ha|ha|ha|ha <;> rw [ha] at e <;> norm_num at e <;> omega

lemma odd_root {m : ℕ} (hm : 0 < m) (hd : 8 ∣ m) (z : ℤ) (hz : ¬2 ∣ z) :
    Q m (z^2) := by
  refine works (g:=1) (h:=z^2) hm (by decide) (one_dvd m) (by simp) ?_
  have he := eight_odd z hz
  rw [Nat.div_one]
  exact ⟨by omega,Or.inl ⟨hd,by omega⟩⟩

lemma twice_odd {m : ℕ} (hm : 0 < m) (hd : 16 ∣ m) (w : ℤ) (hw : ¬2 ∣ w) :
    Q m ((2*w)^2) := by
  refine works (g:=2) (h:=2*w^2) hm (by decide) (by omega) (by push_cast;ring) ?_
  have he := eight_odd w hw
  exact ⟨by omega,Or.inl ⟨by omega,Or.inl (by omega)⟩⟩

lemma from_factor {m q a : ℕ} (hm : 0 < m) (hq : q.Prime) (h2 : 2 < q)
    (ha : 0 < a) (hd : a*q ∣ m) (v : ℤ) (hv : (q:ℤ) ∣ (a:ℤ)*(v^2-1)) :
    Q (8*m) ((2*((a:ℤ)*v))^2) := by
  obtain ⟨r,hr⟩ := hd
  have e : 8*m=(2*a)*(q*(4*r)) := by rw [hr];ring
  refine works (g:=2*a) (h:=2*a*v^2) (by positivity) (by positivity) ⟨_,e⟩ (by push_cast;ring) ?_
  have d : (q:ℤ) ∣ 2*(a:ℤ)*v^2 - ((2*a:ℕ):ℤ) := by
    rw [show 2*(a:ℤ)*v^2 - ((2*a:ℕ):ℤ) = 2*((a:ℤ)*(v^2-1)) by push_cast;ring]
    exact hv.mul_left 2
  rw [e,Nat.mul_div_cancel_left _ (by positivity : 0 < 2*a)]
  refine ⟨?_,Or.inr ?_⟩
  · push_cast;rw [mul_assoc];omega
  by_cases h3 : q=3
  · subst q
    exact Or.inl ⟨dvd_mul_right ..,by simpa using d⟩
  have h4 : q ≠ 4 := by rintro rfl;norm_num at hq
  exact Or.inr (Or.inr ⟨q,hq,by omega,dvd_mul_right ..,
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left d _) _⟩)

lemma success {p e : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (he : 2 ≤ e) :
    allRoots (8*steps p*p^e) := by
  have p0 := hp.pos
  have s0 := steps_pos p
  have d : 2 ∣ steps p := prime_in Nat.prime_two (by omega)
  have hd : 16 ∣ 8*steps p*p^e := dvd_mul_of_dvd_left (by omega) _
  intro z
  by_cases h : 2 ∣ z
  · obtain ⟨w,rfl⟩ := h
    by_cases h2 : 2 ∣ w
    · obtain ⟨q,a,hq,hq2,ha,dqa,v,hv,hh⟩ := cover_gap hp h5 he w h2
      rw [mul_assoc,hv]
      exact from_factor (by positivity) hq hq2 ha dqa v hh
    · exact twice_odd (by positivity) hd w h2
  · exact odd_root (by positivity) (by omega) z h
end UniformQuad

namespace UniformQuad
open Finset

lemma no_period : ∀ d : ℕ, 0 < d → ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧
    ¬ (allRoots m ↔ allRoots (m+d)) := by
  intro d hd N
  by_contra! h
  obtain ⟨p,hp,hq⟩ := Nat.exists_infinite_primes (N+d+6)
  have h5 : 5 ≤ p := by omega
  have cop : Nat.Coprime p d := hq.coprime_iff_not_dvd.mpr
    fun hh => (by have := Nat.le_of_dvd hd hh;omega)
  have epos : 2 ≤ d.totient*2 := by
    have := Nat.totient_pos.mpr hd
    omega
  let m := 8*steps p
  have hm : N ≤ m := by
    have ht := lt_primorial_self (show 2 < p-1 by omega)
    unfold m
    rw [steps_eq]
    omega
  have he : m ≡ m*p^(d.totient*2) [MOD d] := by
    rw [pow_mul]
    simpa using ((Nat.ModEq.pow_totient cop).symm.pow 2).mul_left m
  have hle : m ≤ m*p^(d.totient*2) :=
    Nat.le_mul_of_pos_right m (pow_pos hq.pos _)
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_exists_eq_add hle).mp he
  have hf (i : ℕ) : ¬allRoots (m + d*i) := by
    induction i with
    | zero =>
      rw [mul_zero,add_zero]
      exact obstruction (steps_pos p) (by rw [steps_eq];exact squarefree_primorial _)
        (prime_in Nat.prime_two (by omega))
    | succ i ih =>
      rw [Nat.mul_succ,← add_assoc]
      intro hs
      exact ih ((h (m + d*i) (by omega)).mpr hs)
  apply hf t
  rw [← ht]
  exact success hq h5 epos
end UniformQuad


theorem Conjectures.CenterManuscripts.QuadNoEventualPeriod : (by
  classical
  exact let Q := fun (m : ℕ) (b : ℤ) => ∃ A B : Fin 4 → ℤ, (∀ i, A i ≠ 0) ∧ Function.Injective (fun i => (A i,B i)) ∧ (∀ i j, i ≠ j → ∃ R : Polynomial ℤ, (Polynomial.C (A i)*Polynomial.X + Polynomial.C (B i)) * (Polynomial.C (A j)*Polynomial.X + Polynomial.C (B j)) + (Polynomial.C (2*(m:ℤ))*Polynomial.X + Polynomial.C b) = R^2); let V := fun m => ∀ z : ℤ, Q m (z^2); ∀ d : ℕ, 0 < d → ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ ¬ (V m ↔ V (m+d))) := by
  exact UniformQuad.no_period
