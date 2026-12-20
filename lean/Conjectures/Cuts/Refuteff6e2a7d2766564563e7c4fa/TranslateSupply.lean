import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.TranslateBounds
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.GridBatch

/-!
Count all (shift, anchor) pairs surviving the new small-prime sieve.
A preassigned global event on the chosen value function may be imposed
to preserve any further construction, including the ordinary joints.

The resulting pools are fed directly to GridBatch.choose_many. High
label and collision conditions are supplied by the grid chain and
the finite collision budget. Only the new small primes are tested by
Screen. The old modulus is left unchanged by construction.
-/

namespace GN06.Translate.Supply
open Finset GN06.Segments GN06.GridBatch GN06.Reuse GN06.ReuseBridge GN06.ReuseRows
open GN06.GridClash GN06.Intersections GN06.Translate.Bounds
open scoped Classical
noncomputable section

variable {S : Segment} {b k s q M R lower δ L H g N t : ℕ} {K : Vec}

section
/-- Disjoint counting of usable (shift, anchor) pairs, performed
with the translation index on the outside. -/
def fiber {α : Type*} (pool : Finset α) (ok : α → ℕ → Prop) (v : ℕ) :=
  pool.filter fun x => ok x v

theorem count_pairs {α : Type*} {P J : Finset α} {D : ℕ} {ok : α → ℕ → Prop}
    (hs : J ⊆ P) (hh : P.card ≤ 2*J.card)
    (hm : ∀ x ∈ J, ∃ W ⊆ range N, N ≤ W.card * D ∧ ∀ v ∈ W, ok x v) :
    P.card * N ≤ (2*D) * ∑ v ∈ range N, (fiber P ok v).card := by
  have h (x : α) (hx : x ∈ J) :
      N ≤ D * ∑ v ∈ range N, if ok x v then 1 else 0 := by
    obtain ⟨W,hW,hc,hw⟩ := hm x hx
    have hu : W ⊆ (range N).filter (ok x) :=
      fun v hv => mem_filter.mpr ⟨hW hv, hw v hv⟩
    rw [← card_filter, mul_comm]
    exact hc.trans (Nat.mul_le_mul_right _ (card_le_card hu))
  calc
    _ ≤ 2*J.card*N := Nat.mul_le_mul_right _ hh
    _ = 2 * (∑ _ ∈ J, N) := by rw [sum_const, smul_eq_mul, mul_assoc]
    _ ≤ 2 * (∑ x ∈ J, D * ∑ v ∈ range N, if ok x v then 1 else 0) :=
      Nat.mul_le_mul_left _ (sum_le_sum h)
    _ ≤ 2 * (∑ x ∈ P, D * ∑ v ∈ range N, if ok x v then 1 else 0) :=
      Nat.mul_le_mul_left _ (sum_le_sum_of_subset hs)
    _ = _ := by
      rw [← mul_sum, sum_comm, ← mul_assoc]
      simp only [fiber, card_filter]

theorem spend {D cost count total : ℕ} (hn : 0 < N)
    (he : 2*D*cost < q*count) (hh : count*N ≤ (2*D)*total) :
    N * cost < q * total := by
  apply Nat.lt_of_mul_lt_mul_left (a := 2*D)
  calc
    _ = N*(2*D*cost) := by ring
    _ < N*(q*count) := Nat.mul_lt_mul_of_pos_left he hn
    _ = q*(count*N) := by ring
    _ ≤ q*(2*D*total) := Nat.mul_le_mul_left _ hh
    _ = _ := by ring

abbrev Anchor (s : ℕ) := Fin (dimension s) → ℤ

def shift (M : ℕ) (a : ℤ) (v : ℕ) := a + (M:ℤ)*v

def marked (S : Segment) (s : ℕ) (K : Vec) (a : ℤ) (x : Anchor s) : Finset ℤ :=
  (words (bits s) ×ˢ allMarks S s).image fun z =>
    atMark (diagram S s) K a (extendZero x) z.1 z.2

def sites (S : Segment) (s : ℕ) (K : Vec) (a : ℤ) (x : Anchor s) : Finset ℤ :=
  (words (bits s) ×ˢ range (dimension s)).image fun z =>
    vertices (diagram S s) K (extendZero x) a z.1 z.2

def charge (s : ℕ) := 2 + 2^bits s * (16*2^s+8) + 100 * (2^bits s * dimension s)

theorem charge_min (s : ℕ) : 2 ≤ charge s := by unfold charge; omega

theorem marked_card (S : Segment) (s : ℕ) (K : Vec) (a : ℤ) (x : Anchor s) :
    (marked S s K a x).card ≤ 2^bits s * (16*2^s+8) := by
  unfold marked
  apply card_image_le.trans
  rw [card_product, card_words]
  exact Nat.mul_le_mul_left _ (allMarks_card ..)

theorem sites_card (S : Segment) (s : ℕ) (K : Vec) (a : ℤ) (x : Anchor s) :
    (sites S s K a x).card ≤ 2^bits s * dimension s := by
  unfold sites
  apply card_image_le.trans
  rw [card_product, card_words, card_range]

/-- Including all vertices in sites is harmless. Only the two copy vertices
per row are subsequently needed. The constant charge depends on s alone. -/
def demand (S : Segment) (b k s N : ℕ) (K : Vec) (a : ℤ) (x : Anchor s) :=
  Demand.ofCopies S b k N false (marked S s K a x) (sites S s K a x)

theorem demand_short (hs : S.Fits b k) (hn : 2^(3*advance k) ≤ N)
    (K : Vec) (a : ℤ) (x : Anchor s) :
    (demand S b k s N K a x).Short k (charge s) := by
  apply copies_short hs hn
  unfold charge
  have := marked_card S s K a x
  have := sites_card S s K a x
  omega
end

section
variable {x : Anchor s} {a : ℤ} {v : ℕ} {value : ℕ → ℕ}

theorem vertices_shift (S : Segment) (s : ℕ) (K : Vec) (x : Anchor s)
    (M : ℕ) (a : ℤ) (v : ℕ) (ω : Bits) (u : ℕ) :
    vertices (diagram S s) K (extendZero x) (shift M a v) ω u =
      vertices (diagram S s) K (extendZero x) a ω u + (M:ℤ)*v := by
  unfold vertices Form.position shift
  ring

theorem marked_shift (S : Segment) (s : ℕ) (K : Vec) (x : Anchor s)
    (M : ℕ) (a : ℤ) (v : ℕ) (ω : Bits) (d : Mark) :
    atMark (diagram S s) K (shift M a v) (extendZero x) ω d =
      atMark (diagram S s) K a (extendZero x) ω d + (M:ℤ)*v := by
  rw [atMark, atMark, vertices_shift]
  ring

/-- A full grid with its common translation has survived all new
small-prime tests on the sources, terminal ports and protected copies. -/
structure Screen (S : Segment) (b k s M : ℕ) (K : Vec) (value : ℕ → ℕ)
    (x : Anchor s) (a : ℤ) : Prop where
  fresh : ∀ p ≤ cut b (advance k), p.Prime → ¬ p ∣ M →
    ∀ ω ∈ words (bits s), ∀ d ∈ allMarks S s,
      ¬ (p:ℤ) ∣ (value p:ℤ) + atMark (diagram S s) K a (extendZero x) ω d
  old : ∀ p ≤ cut b (advance k), p.Prime → ¬ p ∣ M → p ≤ 2*scale k →
    ∀ ω ∈ words (bits s), ∀ u < dimension s, ∀ y ∈ S.protect (cut b k),
      ¬ (p:ℤ) ∣ (value p:ℤ) +
        (vertices (diagram S s) K (extendZero x) a ω u + y)

theorem screen_of_clean
    (h : (demand S b k s N K a x).Clean b k M value v) :
    Screen S b k s M K value x (shift M a v) := by
  constructor
  · intro p hp hpr hm ω hω d hd
    have hx : atMark (diagram S s) K a (extendZero x) ω d ∈
        (demand S b k s N K a x).fresh :=
      mem_image.mpr ⟨(ω,d),mem_product.mpr ⟨hω,hd⟩,rfl⟩
    have hc := h.new_source hp hpr hm hx
    rw [marked_shift, add_comm _ ((M:ℤ)*v), ← add_assoc]
    exact hc
  · intro p hp hpr hm hy ω hω u hu y hy'
    have hx : vertices (diagram S s) K (extendZero x) a ω u ∈ sites S s K a x :=
      mem_image.mpr ⟨(ω,u),mem_product.mpr ⟨hω,mem_range.mpr hu⟩,rfl⟩
    rw [vertices_shift]
    exact copied_source h hp hy hpr hm hx hy'

def screened (S : Segment) (b k s M : ℕ) (K : Vec) (value : ℕ → ℕ)
    (a : ℤ) (X : Finset (Anchor s)) :=
  fiber X (fun x v => Screen S b k s M K value x (shift M a v))

theorem mem_screened {X : Finset (Anchor s)} :
    x ∈ screened S b k s M K value a X v ↔
      x ∈ X ∧ Screen S b k s M K value x (shift M a v) := mem_filter

theorem double_count {X J : Finset (Anchor s)} (ht : 0 < t)
    (hk : 10*t*(128*g+1) ≤ k) (hs : J ⊆ X) (hh : X.card ≤ 2*J.card)
    (hm : ∀ x ∈ J, (demand S b k s N K a x).Many b k M g value) :
    X.card * N ≤ (2*2^(advance k/t)) *
      ∑ v ∈ range N, (screened S b k s M K value a X v).card := by
  apply count_pairs hs hh
  intro x hx
  obtain ⟨W,hW,hn,hc⟩ := (hm x hx).retains ht hk
  exact ⟨W,hW,hn,fun v hv => screen_of_clean (hc v hv)⟩
end

section
/-- A seam condition may depend on the complete value function. All
such conditions are fixed before choosing the common residue vector. -/
def failures (b k M : ℕ) (prior : ℕ → ℕ) (event : (ℕ → ℕ) → Prop) :=
  (space (tested b k M)).filter (fun θ => ¬event (extend θ prior))

def eligible (b k M : ℕ) (prior : ℕ → ℕ) (reserve : Finset ℤ)
    (event : (ℕ → ℕ) → Prop) :=
  allowed (tested b k M) (banned reserve) \ failures b k M prior event

def Required (b k M g : ℕ) (prior : ℕ → ℕ) (reserve : Finset ℤ)
    (event : (ℕ → ℕ) → Prop) : Prop :=
  (space (tested b k M)).card ≤ (eligible b k M prior reserve event).card *
    2^(128*g*copies k)

theorem required_true (hb : 0 < b) (hg : 2 ≤ g) (hk : beginAt b g ≤ k)
    (hm : ∀ p ≤ cut b k, p.Prime → p ∣ M) (prior : ℕ → ℕ)
    (reserve : Finset ℤ) (hr : reserve.card ≤ 4) :
    Required b k M g prior reserve (fun _ => True) := by
  have hs := of_modulus hb (by omega : 0 < g) (A := 128*g+2) hk hm
  simp only [Required, eligible, failures, not_true_eq_false, filter_false, sdiff_empty]
  refine hs.allowed_card (banned reserve) ?_
  intro p _
  have hh : g ≤ g * copies k := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  apply (banned_card reserve p).trans
  unfold envelope
  split <;> omega

/-- Only four fixed offsets need be reserved. The cost per dyadic group
is at most 64 bits, independent of the old template and its size. -/
theorem reserve_density {P : Finset ℕ} {A : ℕ} (hs : Bounds.Scale P k g A)
    (R : Finset ℤ) (hr : R.card ≤ 4) :
    (space P).card ≤ (allowed P (banned R)).card * 2^(64*k) := by
  let F := fun _ : ℕ => range 4
  have hk := hs.four
  have hp (p : ℕ) (h : p ∈ P) : 0 < p ∧ 2 * (F p).card ≤ p := by
    have h1 : 2^4 ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
    have h2 := (hs.support h).1
    simp only [F,card_range]
    omega
  have hb (i : ℕ) : Dyadic.budget F (Dyadic.groups P k i) ≤ (2:ℚ)^64 := by
    refine Dyadic.budget_bound (a := Dyadic.lo k i) (K := 4)
      (by unfold Dyadic.lo; positivity) ?_ (fun _ _ => (card_range 4).le)
    intro p h
    obtain ⟨h0,h1,h2⟩ := mem_filter.mp h
    rw [Dyadic.lo_succ] at h2
    exact ⟨hs.prime p h0,h1,h2⟩
  have hall : Dyadic.budget F P ≤ (2:ℚ)^(64*k) := by
    have he : (range k).biUnion (Dyadic.groups P k) = P :=
      Dyadic.split_groups fun _ h => hs.support h
    calc
      _ = ∏ i ∈ range k, Dyadic.budget F (Dyadic.groups P k i) := by
        unfold Dyadic.budget
        exact (congrArg (fun s : Finset ℕ => ∏ p ∈ s, (1 + 2*Dyadic.rate F p))
          he.symm).trans (prod_biUnion (Dyadic.disjoint_groups P k))
      _ ≤ ∏ _ ∈ range k, (2:ℚ)^64 := prod_le_prod₀
        (fun _ _ => le_trans (by decide : (0:ℚ) ≤ 1) (Dyadic.budget_ge _ _)) fun i _ => hb i
      _ = _ := by rw [prod_const, card_range, pow_mul]
  have he : ((space P).card:ℚ) * Dyadic.clean F P ≤ (allowed P (banned R)).card := by
    rw [space_card, modulus, Nat.cast_prod, Dyadic.clean, ← prod_mul_distrib,
      allowed, choices_card, Nat.cast_prod]
    apply prod_le_prod₀
    · intro p h
      have h' := hp p h
      apply mul_nonneg (Nat.cast_nonneg _)
      rw [sub_nonneg, Dyadic.rate, div_le_iff₀ (Nat.cast_pos.mpr h'.1), one_mul]
      exact Nat.cast_le.mpr (by omega)
    intro p h
    rw [Dyadic.rate, mul_sub, mul_one, mul_div_cancel₀ _ (Nat.cast_pos.mpr (hp p h).1).ne',
      card_sdiff_of_subset (banned_subset R (hs.prime p h)), card_range]
    have hh := (banned_card R p).trans hr
    have h' := hp p h
    simp only [F,card_range] at h' ⊢
    rw [Nat.cast_sub (by omega)]
    exact sub_le_sub le_rfl (Nat.cast_le.mpr hh)
  have hnn : (0:ℚ) ≤ Dyadic.budget F P :=
    le_trans (by decide : (0:ℚ) ≤ 1) (Dyadic.budget_ge _ _)
  have hq := mul_le_mul he hall hnn (Nat.cast_nonneg _)
  rw [mul_assoc] at hq
  have ht := (le_mul_of_one_le_right (Nat.cast_nonneg _) (Dyadic.clean_bound hp)).trans hq
  exact_mod_cast ht

theorem required_of_few_bad (hb : 0 < b) (hg : 2 ≤ g) (hk : beginAt b g ≤ k)
    (hm : ∀ p ≤ cut b k, p.Prime → p ∣ M) (prior : ℕ → ℕ)
    (reserve : Finset ℤ) (hr : reserve.card ≤ 4) (event : (ℕ → ℕ) → Prop)
    (hf : (failures b k M prior event).card * 2^(64*k+1) ≤ (space (tested b k M)).card) :
    Required b k M g prior reserve event := by
  let P := tested b k M
  let A := allowed P (banned reserve)
  let E := eligible b k M prior reserve event
  let F := failures b k M prior event
  have hs := of_modulus hb (by omega : 0 < g) (A := 128*g+2) hk hm
  have ha : (space P).card ≤ A.card * 2^(64*k) := reserve_density hs reserve hr
  have he : A.card ≤ E.card + F.card := by
    apply le_trans _ (card_union_le E F)
    apply card_le_card
    intro θ hθ
    by_cases h : θ ∈ F
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨hθ,h⟩)
  have hl := ha.trans (Nat.mul_le_mul_right _ he)
  have hh : F.card * 2^(64*k+1) ≤ (space P).card := hf
  have hk' : 64*k+1 ≤ 128*g*copies k := by
    have hm' : k < copies k := Nat.lt_two_pow_self
    have hv := Nat.mul_le_mul_right (copies k) (Nat.mul_le_mul_left 128 hg)
    omega
  apply le_trans _ (Nat.mul_le_mul_left E.card (Nat.pow_le_pow_right (by decide) hk'))
  change (space P).card ≤ E.card * 2^(64*k+1)
  rw [Nat.add_mul] at hl
  rw [pow_succ, ← Nat.mul_assoc] at hh ⊢
  omega
end

section
variable {ι κ : Type*} {I : Finset ι} {J : ι → Finset κ} {D : ι → κ → Demand}

theorem sources_under (hb : 0 < b) (hg : 2 ≤ g) (hk : beginAt b g ≤ k)
    (hm : ∀ p ≤ cut b k, p.Prime → p ∣ M) (prior : ℕ → ℕ)
    (R : Finset ℤ) (event : (ℕ → ℕ) → Prop) (he : Required b k M g prior R event)
    (hj : ∀ i ∈ I, (J i).Nonempty)
    (hD : ∀ i ∈ I, ∀ j ∈ J i, (D i j).Short k g) :
    ∃ value, Protected b k M prior value R ∧ event value ∧
      ∃ good ⊆ I, (100*b-1)*I.card ≤ 100*b*good.card ∧
        ∀ i ∈ good, ∃ pool ⊆ J i, (J i).card ≤ 2*pool.card ∧
          ∀ j ∈ pool, (D i j).Many b k M g value := by
  unfold beginAt at hk
  have hs := of_modulus hb (by omega : 0 < g) hk hm
  have hk' : 40*((128*g+2)+4) ≤ k := by unfold start at hk; omega
  have hc (i : ι) (hi : i ∈ I) : (0:ℚ) < (J i).card :=
    Nat.cast_pos.mpr (card_pos.mpr (hj i hi))
  let w (i : ι) (_ : κ) := ((J i).card:ℚ)⁻¹
  have hw (i : ι) (hi : i ∈ I) : (∑ j ∈ J i, w i j) = 1 := by
    unfold w
    rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ (hc i hi).ne']
  have hf : Family (tested b k M) k g (128*g+2) I J w
      (fun i j => (D i j).line k M) :=
    ⟨fun _ _ _ _ => by unfold w; positivity,hw,fun i hi j hj => (hD i hi j hj).fit M b hk'⟩
  have hi : eligible b k M prior R event ⊆ space (tested b k M) :=
    Subset.trans sdiff_subset (allowed_subset _ _)
  obtain ⟨θ,hθ,Bad,hsub,hcount,hgood⟩ :=
    hs.conditioned hf hi he (by omega : 128*g+1+1 ≤ 128*g+2)
  have ho := hi hθ
  have hres (p : ℕ) (hp : p ∈ tested b k M) : θ p hp ∉ banned R p :=
    (mem_sdiff.mp (mem_pi.mp (mem_sdiff.mp hθ).1 p hp)).2
  have hev : event (extend θ prior) :=
    by_contra fun hn => (mem_sdiff.mp hθ).2 (mem_filter.mpr ⟨ho,hn⟩)
  refine ⟨extend θ prior, ⟨fun _ hp => extend_outside prior hp, ?_⟩, hev,
    I \ Bad,sdiff_subset,keep (enough hk) hsub hcount,?_⟩
  · intro p hq hpr hM
    have hp := mem_tested.mpr ⟨hpr,hq,hM⟩
    exact ⟨extend_bound prior ho hp, extend_reserves prior ho hres hp hpr⟩
  intro i hgi
  obtain ⟨hi',hB⟩ := mem_sdiff.mp hgi
  obtain ⟨pool,hpool,hweight,hpass⟩ := hgood i hi' hB
  refine ⟨pool,hpool,?_,?_⟩
  · unfold w at hweight
    rw [sum_const, nsmul_eq_mul, ← mul_assoc, ← div_eq_mul_inv,
      le_div_iff₀ (hc i hi'), one_mul] at hweight
    exact_mod_cast hweight
  intro j h
  exact ⟨((D i j).line k M).trial.passed θ, filter_subset .., hpass j h,
    fun v hv => ((Demand.pass_iff ho prior).mp hv).2⟩
end

section
/-- These data are fixed before choosing any additional residues. The
lattice box and its starting point may depend on the grid position. -/
structure Stock (ι : Type*) (s : ℕ) where
  pool : ι → Finset (Anchor s)
  base : ι → ℤ
  count : ι → ℕ

variable {ι : Type*} {I G : Finset ι} {U : Finset ℕ} {T : Stock ι s}

def expense (s R δ n h : ℕ) :=
  GridBatch.budget s R δ (16 * (2^s * (n * 2^bits s))) (n * (8*2^bits s) + h)

theorem expense_mono {n m : ℕ} (s R δ h : ℕ) (hn : n ≤ m) :
    expense s R δ n h ≤ expense s R δ m h := by
  have h1 := Nat.mul_le_mul_left 16
    (Nat.mul_le_mul_left (2^s) (Nat.mul_le_mul_right (2^bits s) hn))
  have h2 := Nat.add_le_add_right (Nat.mul_le_mul_right (8*2^bits s) hn) h
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl
    (Nat.mul_le_mul_right _ h1)) (Nat.mul_le_mul_right _ (Nat.add_le_add h1 h2)))
    (Nat.mul_le_mul_right _ h1)

def Stock.offers (T : Stock ι s) (S : Segment) (b k : ℕ) (K : Vec)
    (i : ι) (x : Anchor s) :=
  demand S b k s (T.count i) K (T.base i) x

def Stock.live (T : Stock ι s) (S : Segment) (b k M : ℕ) (K : Vec)
    (value : ℕ → ℕ) (i : ι) :=
  screened S b k s M K value (T.base i) (T.pool i)

def Stock.Thick (T : Stock ι s) (I : Finset ι) (q R δ h k t : ℕ) : Prop :=
  ∀ i ∈ I, 2 * 2^(advance k/t) * (expense s R δ I.card h * q^(dimension s)) <
    q * (T.pool i).card

def Stock.Enough (T : Stock ι s) (S : Segment) (G : Finset ι) (b k M t : ℕ) (K : Vec)
    (value : ℕ → ℕ) : Prop :=
  ∀ i ∈ G, (T.pool i).card * T.count i ≤ (2*2^(advance k/t)) *
    ∑ v ∈ range (T.count i), (T.live S b k M K value i v).card

theorem Stock.Thick.nonempty {h : ℕ} (ht : T.Thick I q R δ h k t)
    (i : ι) (hi : i ∈ I) : (T.pool i).Nonempty := by
  have hh := ht i hi
  apply card_pos.mp
  by_contra! he
  rw [show (T.pool i).card = 0 by omega, mul_zero] at hh
  omega

theorem Stock.sift (hs : S.Fits b k) (hb : 0 < b) (ht : 0 < t)
    (hk : beginAt b (charge s) ≤ k) (htk : 10*t*(128*charge s+1) ≤ k)
    (hm : ∀ p ≤ cut b k, p.Prime → p ∣ M) (prior : ℕ → ℕ)
    (reserve : Finset ℤ) (event : (ℕ → ℕ) → Prop)
    (hevent : Required b k M (charge s) prior reserve event)
    (hN : ∀ i ∈ I, 2^(3*advance k) ≤ T.count i)
    (hx : ∀ i ∈ I, (T.pool i).Nonempty) (K : Vec) :
    ∃ value, Protected b k M prior value reserve ∧ event value ∧
      ∃ G ⊆ I, (100*b-1)*I.card ≤ 100*b*G.card ∧
        T.Enough S G b k M t K value := by
  have hd (i : ι) (hi : i ∈ I) (x : Anchor s) (_ : x ∈ T.pool i) :
      (T.offers S b k K i x).Short k (charge s) := demand_short hs (hN i hi) K (T.base i) x
  obtain ⟨value,hv,hev,G,hsub,hkeep,hgood⟩ :=
    sources_under hb (charge_min s) hk hm prior reserve event hevent hx hd
  refine ⟨value,hv,hev,G,hsub,hkeep,?_⟩
  intro i hi
  obtain ⟨J,hJ,hc,hpass⟩ := hgood i hi
  exact double_count ht htk hJ hc hpass

theorem Stock.Enough.count {h : ℕ} {value : ℕ → ℕ}
    (he : T.Enough S G b k M t K value) (ht : T.Thick I q R δ h k t)
    (hgi : G ⊆ I) (hN : ∀ i ∈ I, 2^(3*advance k) ≤ T.count i)
    (i : ι) (hi : i ∈ G) :
    (range (T.count i)).card * (expense s R δ G.card h * q^(dimension s)) <
      q * ∑ v ∈ range (T.count i), (T.live S b k M K value i v).card := by
  rw [card_range]
  have hn := lt_of_lt_of_le (by positivity) (hN i (hgi hi))
  exact spend hn (lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (expense_mono s R δ h (card_le_card hgi)))) (ht i (hgi hi))) (he i hi)
end

section
variable {ι : Type*} {I G : Finset ι} {T : Stock ι s}
  {W : Finset (Anchor s)} {vol Q ρ : ℕ}
  {C : (diagram S s).GridChain W vol Q M ρ}
  {P : GN06.Reuse.Edge → ℤ → Prop} {B : ℕ → ℕ → ℤ → Prop}

/-- Preliminary box, front and geometric bounds. No new residues
or collision-free candidates need to be supplied here. -/
structure Stock.Fixed (T : Stock ι s) (I : Finset ι)
    (C : (diagram S s).GridChain W vol Q M ρ) (q R lower k : ℕ) : Prop where
  count : ∀ i ∈ I, 2^(3*advance k) ≤ T.count i
  lattice : ∀ i ∈ I, ∃ c, T.pool i ⊆ box M c (fun _ => q)
  front : ∀ i ∈ I, T.pool i ⊆ C.front (bits s)
  size : ∀ i ∈ I, ∀ v ∈ range (T.count i), ∀ x ∈ T.pool i,
    ∀ a ∈ words (bits s), ∀ u < dimension s,
      let z := vertices (diagram S s) C.weights (extendZero x) (shift M (T.base i) v) a u
      1 ≤ z ∧ z + (Layout.bound k : ℤ) ≤ (↑(R*lower) : ℤ)

theorem Stock.Enough.supply {h : ℕ} {value : ℕ → ℕ}
    (he : T.Enough S G b k M t C.weights value) (ht : T.Thick I q R δ h k t)
    (hgi : G ⊆ I) (hf : T.Fixed I C q R lower k)
    (hs : S.Fits b k) (hl : 0 < lower)
    (ha : (diagram S s).Admits W P B)
    (hh : ∀ e ∈ (diagram S s).edges, ∀ p, P e p → p.toNat.Prime ∧ lower ≤ p.toNat)
    (i : ι) (hi : i ∈ G) :
    GridBatch.Supply S s C.weights M q R lower δ
      (16 * (2^s * (G.card * 2^bits s))) (G.card * (8*2^bits s) + h)
      (range (T.count i)) (shift M (T.base i)) (T.live S b k M C.weights value i) := by
  obtain ⟨c,hc⟩ := hf.lattice i (hgi hi)
  have hsub (v : ℕ) : T.live S b k M C.weights value i v ⊆ T.pool i := filter_subset ..
  exact GridBatch.Supply.of_chain C hs hl ha hh ⟨c, fun v _ => (hsub v).trans hc⟩
    (fun v _ => (hsub v).trans (hf.front i (hgi hi)))
    (fun v hv x hx => hf.size i (hgi hi) v hv x (hsub v hx))
    (he.count ht hgi hf.count i hi)

/-- The pools actually handed to GridBatch.choose_many consist of points
in the common fine box passing both kinds of small-prime tests. -/
theorem common_supply {h : ℕ} (hs : S.Fits b k) (hb : 0 < b) (ht : 0 < t)
    (hk : beginAt b (charge s) ≤ k) (htk : 10*t*(128*charge s+1) ≤ k)
    (hm : ∀ p ≤ cut b k, p.Prime → p ∣ M) (prior : ℕ → ℕ)
    (reserve : Finset ℤ) (event : (ℕ → ℕ) → Prop)
    (hevent : Required b k M (charge s) prior reserve event)
    (hl : 0 < lower) (ha : (diagram S s).Admits W P B)
    (hh : ∀ e ∈ (diagram S s).edges, ∀ p, P e p → p.toNat.Prime ∧ lower ≤ p.toNat)
    (hf : T.Fixed I C q R lower k) (hd : T.Thick I q R δ h k t) :
    ∃ value, Protected b k M prior value reserve ∧ event value ∧
      ∃ G ⊆ I, (100*b-1)*I.card ≤ 100*b*G.card ∧
        T.Enough S G b k M t C.weights value ∧
        ∀ i ∈ G, GridBatch.Supply S s C.weights M q R lower δ
          (16 * (2^s * (G.card * 2^bits s))) (G.card * (8*2^bits s) + h)
          (range (T.count i)) (shift M (T.base i)) (T.live S b k M C.weights value i) := by
  obtain ⟨value,hv,hev,G,hsub,hkeep,he⟩ :=
    Stock.sift hs hb ht hk htk hm prior reserve event hevent hf.count hd.nonempty C.weights
  exact ⟨value,hv,hev,G,hsub,hkeep,he,he.supply hd hsub hf hs hl ha hh⟩

/-- All deterministic high-prime checks now take place on a population
that already satisfies the low-prime sieve for one common value function. -/
theorem choose_common (hs : S.Fits b k) (hb : 0 < b) (ht : 0 < t)
    (hk : beginAt b (charge s) ≤ k) (htk : 10*t*(128*charge s+1) ≤ k)
    (hm : ∀ p ≤ cut b k, p.Prime → p ∣ M) (prior : ℕ → ℕ)
    (reserve : Finset ℤ) (event : (ℕ → ℕ) → Prop)
    (hevent : Required b k M (charge s) prior reserve event)
    (hl : 0 < lower) (ha : (diagram S s).Admits W P B)
    (hh : ∀ e ∈ (diagram S s).edges, ∀ p, P e p → p.toNat.Prime ∧ lower ≤ p.toNat)
    (frame : GridBatch.Frame s C.weights M q lower) (U : Finset ℕ) (hu : ∀ u ∈ U, u ≤ R*lower)
    (hf : T.Fixed I C q R lower k) (hd : T.Thick I q R δ U.card k t) :
    ∃ value, Protected b k M prior value reserve ∧ event value ∧
      ∃ G ⊆ I, (100*b-1)*I.card ≤ 100*b*G.card ∧
        ∃ (X : ι → Anchor s) (Y : ι → ℤ),
          Chosen S s C.weights R lower δ U G X Y ∧
          ∀ i ∈ G, X i ∈ T.pool i ∧ X i ∈ C.front (bits s) ∧
            (∃ v ∈ range (T.count i), Y i = shift M (T.base i) v) ∧
            Screen S b k s M C.weights value (X i) (Y i) := by
  obtain ⟨value,hv,hev,G,hsub,hkeep,_,hsup⟩ :=
    common_supply hs hb ht hk htk hm prior reserve event hevent hl ha hh hf hd
  obtain ⟨X,Y,hc,hx⟩ := choose_many G (fun i => range (T.count i))
    (fun i => shift M (T.base i)) (T.live S b k M C.weights value) U hs frame hu hsup
  refine ⟨value,hv,hev,G,hsub,hkeep,X,Y,hc,?_⟩
  intro i hi
  obtain ⟨v,hv',hp,hy⟩ := hx i hi
  obtain ⟨hpool,hscreen⟩ := mem_screened.mp hp
  exact ⟨hpool,hf.front i (hsub hi) hpool,⟨v,hv',hy⟩,hy.symm ▸ hscreen⟩
end

section
/-- Reparameterization of the collision budget. X and Y are the
two window sizes. L and H are the previous source and terminal counts. -/
def shape (s X Y L H : ℕ) :=
  let B := 2^bits s
  let W := 16 * 2^s
  let n := dimension s
  W*(W*(B*B)) + W*(B*(B*((W+8)*X))) + n*(n*(B*Y)) +
    L*(W*B) + (L+H)*(W*(B*X)) + L*((W+8)*B)

theorem expense_eq (s R δ n h : ℕ) :
    expense s R δ n h = shape s (2*R+1) (2*δ+1)
      (16 * (2^s * (n * 2^bits s))) (n * (8*2^bits s) + h) := rfl

theorem shape_mono {x y l h x' y' l' h' : ℕ} (s : ℕ)
    (hx : x ≤ x') (hy : y ≤ y') (hl : l ≤ l') (hh : h ≤ h') :
    shape s x y l h ≤ shape s x' y' l' h' := by
  unfold shape
  dsimp only
  gcongr

theorem quadratic (a b c d e f m : ℕ) (hm : 0 < m) :
    a + b*m + c*m + d*m + e*(m*m) + f*m ≤ (a+b+c+d+e+f) * (m*m) := by
  have hm' : m ≤ m*m := Nat.le_mul_of_pos_left _ hm
  have ha : a ≤ a * (m*m) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hm hm)
  simp only [Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add ha (Nat.mul_le_mul_left b hm')) (Nat.mul_le_mul_left c hm'))
      (Nat.mul_le_mul_left d hm')) le_rfl) (Nat.mul_le_mul_left f hm')

theorem shape_inflate (s x y l h m : ℕ) (hm : 0 < m) :
    shape s (x*m) (y*m) (l*m) (h*m) ≤ shape s x y l h * (m*m) := by
  let B := 2^bits s
  let W := 16*2^s
  let n := dimension s
  exact le_trans (le_of_eq (by unfold shape; dsimp only [W,B,n]; ring))
    (quadratic (W*(W*(B*B))) (W*(B*(B*((W+8)*x)))) (n*(n*(B*y)))
      (l*(W*B)) ((l+h)*(W*(B*x))) (l*((W+8)*B)) m hm)

theorem expense_scale {m r d n h h₀ : ℕ} (s : ℕ) (hm : 0 < m)
    (hR : R ≤ r*m) (hδ : δ ≤ d*m) (hn : n ≤ m) (hh : h ≤ h₀*m) :
    expense s R δ n h ≤ expense s r d 1 h₀ * (m*m) := by
  rw [expense_eq, expense_eq]
  apply le_trans _ (shape_inflate _ _ _ _ _ _ hm)
  apply shape_mono
  · rw [Nat.add_mul, Nat.mul_assoc]
    omega
  · rw [Nat.add_mul, Nat.mul_assoc]
    omega
  · exact (Nat.mul_le_mul_left 16 (Nat.mul_le_mul_left (2^s)
      (Nat.mul_le_mul_right (2^bits s) hn))).trans_eq (by ring)
  · exact (Nat.add_le_add (Nat.mul_le_mul_right (8*2^bits s) hn) hh).trans_eq (by ring)

theorem room_of_scale {C cost j : ℕ}
    (hc : 4*C ≤ j) (he : cost ≤ C * (copies j*copies j))
    (hq : 2^(3*j) ≤ q) :
    2 * 2^(j/8) * cost * 2^(j/8) < q := by
  have hh : 2*C < 2^(j/2) :=
    lt_of_le_of_lt (by omega : 2*C ≤ j/2) Nat.lt_two_pow_self
  calc
    _ ≤ 2 * 2^(j/8) * (C * (copies j * copies j)) * 2^(j/8) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ he)
    _ = 2*C * 2^(j+j+j/8+j/8) := by
      unfold copies
      rw [pow_add, pow_add, pow_add]
      ring
    _ < 2^(j/2) * 2^(j+j+j/8+j/8) := Nat.mul_lt_mul_of_pos_right hh (by positivity)
    _ ≤ q := by
      rw [← pow_add]
      exact (Nat.pow_le_pow_right (by decide) (by omega : j/2 + (j+j+j/8+j/8) ≤ 3*j)).trans hq

variable {ι : Type*} {I : Finset ι} {T : Stock ι s}

theorem thick_of_density {C h : ℕ}
    (hc : 4*C ≤ advance k)
    (he : expense s R δ I.card h ≤ C * (copies (advance k) * copies (advance k)))
    (hq : 2^(3*advance k) ≤ q)
    (hd : ∀ i ∈ I, q^(dimension s) ≤ 2^(advance k/8) * (T.pool i).card) :
    T.Thick I q R δ h k 8 := by
  have hq' : 0 < q := lt_of_lt_of_le (by positivity) hq
  have hr := room_of_scale hc he hq
  intro i hi
  have hp : 0 < (T.pool i).card := by
    by_contra! h
    have ht := hd i hi
    rw [show (T.pool i).card = 0 by omega, mul_zero] at ht
    exact (not_lt_of_ge ht) (by positivity)
  rw [← Nat.mul_assoc]
  exact (Nat.mul_le_mul_left _ (hd i hi)).trans_lt
    (by rw [← Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_right hr hp)
end

section
/-- A single starting index suffices for the explicit stock density
and window parameters. The lower bounds are deliberately conservative. -/
def firstIndex (b s : ℕ) :=
  beginAt b (charge s) + 10*8*(128*charge s+1) + 4*expense s 4 1 1 4 + 8

theorem index_parts (h : firstIndex b s ≤ k) :
    8 ≤ k ∧ beginAt b (charge s) ≤ k ∧ 10*8*(128*charge s+1) ≤ k ∧
      4*expense s 4 1 1 4 ≤ advance k := by
  unfold firstIndex at h
  have hh := advance_ge (by omega : 4 ≤ k)
  omega

theorem separation_bound (hk : 8 ≤ k) :
    1000 * (scale k)^2 ≤ copies (advance k) := by
  have hm : 256 ≤ copies k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have he := Nat.mul_le_mul_left k hm
  calc
    _ ≤ 2^10 * (scale k)^2 := Nat.mul_le_mul_right _ (by decide)
    _ = 2^(10+4*k*2) := by rw [scale, ← pow_mul, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold advance Segments.cost; omega)

variable {ι : Type*} {I : Finset ι} {T : Stock ι s}

theorem thick_standard {h : ℕ} (hk : firstIndex b s ≤ k)
    (hn : I.card ≤ copies (advance k)) (h0 : h ≤ 4)
    (hr : R ≤ 4*copies (advance k)) (hd : δ ≤ 1000*(scale k)^2)
    (hq : 2^(3*advance k) ≤ q)
    (hp : ∀ i ∈ I, q^(dimension s) ≤ 2^(advance k/8) * (T.pool i).card) :
    T.Thick I q R δ h k 8 := by
  obtain ⟨hk',_,_,he⟩ := index_parts hk
  have hm : 0 < copies (advance k) := Nat.pow_pos (by decide)
  have hδ : δ ≤ 1 * copies (advance k) := by rw [one_mul]; exact hd.trans (separation_bound hk')
  have hu : h ≤ 4 * copies (advance k) := h0.trans (Nat.le_mul_of_pos_right _ hm)
  exact thick_of_density he (expense_scale s hm hr hδ hn hu) hq hp
end

end
end GN06.Translate.Supply
