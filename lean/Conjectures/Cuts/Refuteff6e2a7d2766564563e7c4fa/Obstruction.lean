import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.Centers
import Mathlib.Data.Fintype.Prod

/-!
Finite obstruction certificates for GN06. A block records all allowed
offsets at each depth, plus a finite set of source/label pairs. The last
layer needs no outgoing edge. Only bounded tests are required of the
data. The bridge to the frozen statement uses the original eight jumps.
-/

namespace GN06.Obstruction

open GN06.Centers

/-- The length b counts moves after the first jump with factor 3. -/
structure Block (b : ℕ) where
  layers : Fin (b + 1) → Finset ℕ
  edges : Finset (ℕ × ℕ)

variable {b d i j k n x y a p q r M Q u ell : ℕ} {B R L : Block b}
  {A : Block d} {P H : ℕ → ℕ → Prop}

namespace Block

def layer (B : Block b) (j : ℕ) : Finset ℕ :=
  if h : j ≤ b then B.layers ⟨j, by omega⟩ else ∅

def first (B : Block b) : Finset ℕ := B.layer 0
def last (B : Block b) : Finset ℕ := B.layer b

def Starts (B : Block b) : Prop := 2 ∈ B.first ∧ 4 ∈ B.first

def Closed (B : Block b) : Prop :=
  ∀ j : Fin b, ∀ a ∈ B.layer j.val, ∃ e ∈ B.edges, e.1 = a ∧
    a + (e.2 - 1) ∈ B.layer (j.val + 1) ∧ a + (e.2 + 1) ∈ B.layer (j.val + 1)

def Fits (B : Block b) (P : ℕ → ℕ → Prop) : Prop := ∀ e ∈ B.edges, P e.1 e.2

instance (B : Block b) : Decidable B.Starts := by unfold Starts; infer_instance
instance (B : Block b) : Decidable B.Closed := by unfold Closed; infer_instance
instance (B : Block b) [DecidableRel P] : Decidable (B.Fits P) := by unfold Fits; infer_instance

theorem Fits.mono (h : B.Fits P) (f : ∀ a p, P a p → H a p) : B.Fits H :=
  fun e he => f e.1 e.2 (h e he)

theorem Fits.both (hp : B.Fits P) (hh : B.Fits H) :
    B.Fits (fun a p => P a p ∧ H a p) := fun e he => ⟨hp e he, hh e he⟩

theorem Closed.step (hc : B.Closed) (hj : j < b) (ha : a ∈ B.layer j) :
    ∃ p, (a,p) ∈ B.edges ∧ a + (p-1) ∈ B.layer (j+1) ∧ a + (p+1) ∈ B.layer (j+1) := by
  obtain ⟨⟨a', p⟩, he, heq, hl, hr⟩ := hc ⟨j, hj⟩ a ha
  change a' = a at heq
  subst a'
  exact ⟨p, he, hl, hr⟩

theorem closed_of_step (h : ∀ j < b, ∀ a ∈ B.layer j,
    ∃ p, (a,p) ∈ B.edges ∧ a + (p-1) ∈ B.layer (j+1) ∧ a + (p+1) ∈ B.layer (j+1)) :
    B.Closed := by
  intro j a ha
  obtain ⟨p, he, h1, h2⟩ := h j j.isLt a ha
  exact ⟨(a,p), he, rfl, h1, h2⟩

theorem labeled (hs : B.Starts) (hc : B.Closed)
    (hf : B.Fits (fun a p => Label n (x+a) p)) :
    Labeled n x b (fun j a => a ∈ B.layer j) := by
  refine ⟨hs.1, hs.2, ?_⟩
  intro j hj a ha
  obtain ⟨p, he, h1, h2⟩ := hc.step hj ha
  have hp : Label n (x+a) p := hf (a,p) he
  have hp' := hp.1
  have hpos := Nat.minFac_pos (x+a)
  refine ⟨a+p, by rwa [Nat.add_sub_cancel_left], ?_⟩
  intro t ht
  rcases ht with h | h
  · rwa [show t = a+(p-1) by omega]
  · rwa [show t = a+(p+1) by omega]

/-! Composition operations on finite blocks. -/

def shift (B : Block b) (k : ℕ) : Block b where
  layers j := (B.layers j).image (k + ·)
  edges := B.edges.image (fun e => (k + e.1, e.2))

theorem layer_shift (B : Block b) (k j : ℕ) :
    (B.shift k).layer j = (B.layer j).image (k + ·) := by
  by_cases hj : j ≤ b <;> simp [layer, shift, hj]

theorem Closed.shift (hc : B.Closed) (k : ℕ) : (B.shift k).Closed := by
  apply closed_of_step
  intro j hj a ha
  rw [layer_shift] at ha
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨p, hp, h1, h2⟩ := hc.step hj ht
  refine ⟨p, Finset.mem_image_of_mem (fun e : ℕ × ℕ => (k + e.1, e.2)) hp, ?_, ?_⟩
  · rw [layer_shift, Nat.add_assoc]
    exact Finset.mem_image_of_mem _ h1
  · rw [layer_shift, Nat.add_assoc]
    exact Finset.mem_image_of_mem _ h2

theorem fits_shift : (B.shift k).Fits P ↔ B.Fits (fun a p => P (k+a) p) := by
  constructor
  · exact fun h e he => h _ (Finset.mem_image_of_mem _ he)
  · intro h e he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
    exact h f hf

def parallel (R L : Block b) : Block b where
  layers j := R.layers j ∪ L.layers j
  edges := R.edges ∪ L.edges

theorem layer_parallel (R L : Block b) (j : ℕ) :
    (R.parallel L).layer j = R.layer j ∪ L.layer j := by
  by_cases hj : j ≤ b <;> simp [layer, parallel, hj]

theorem Closed.parallel (hr : R.Closed) (hl : L.Closed) : (R.parallel L).Closed := by
  apply closed_of_step
  intro j hj a ha
  rw [layer_parallel] at ha
  rw [layer_parallel]
  rcases Finset.mem_union.mp ha with h | h
  · obtain ⟨p, he, h1, h2⟩ := hr.step hj h
    exact ⟨p, Finset.mem_union_left _ he, Finset.mem_union_left _ h1, Finset.mem_union_left _ h2⟩
  · obtain ⟨p, he, h1, h2⟩ := hl.step hj h
    exact ⟨p, Finset.mem_union_right _ he, Finset.mem_union_right _ h1, Finset.mem_union_right _ h2⟩

theorem fits_parallel : (R.parallel L).Fits P ↔ R.Fits P ∧ L.Fits P := by
  simp only [Fits, parallel, Finset.forall_mem_union]

/-- At the joining level retain the entire input layer of the next
block. It suffices for it to contain every exit of the previous block. -/
def chain (A : Block d) (B : Block b) : Block (d+b) where
  layers j := if j.val < d then A.layer j.val else B.layer (j.val-d)
  edges := A.edges ∪ B.edges

theorem layer_chain_left (hj : j < d) : (A.chain B).layer j = A.layer j := by
  simp [layer, chain, hj, show j ≤ d+b by omega, show j ≤ d by omega]

theorem layer_chain_right (hj : d ≤ j) (hu : j ≤ d+b) :
    (A.chain B).layer j = B.layer (j-d) := by
  simp [layer, chain, hu, Nat.not_lt.mpr hj, show j-d ≤ b by omega,
    show j ≤ b+d by omega]

theorem last_chain (A : Block d) (B : Block b) : (A.chain B).last = B.last := by
  rw [last, layer_chain_right (by omega) le_rfl, Nat.add_sub_cancel_left]
  rfl

theorem first_chain (hd : 0 < d) : (A.chain B).first = A.first := layer_chain_left hd

theorem Closed.chain (ha : A.Closed) (hb : B.Closed) (hjoin : A.last ⊆ B.first) :
    (A.chain B).Closed := by
  apply closed_of_step
  intro j hj a h
  by_cases hj' : j < d
  · rw [layer_chain_left hj'] at h
    obtain ⟨p, he, h1, h2⟩ := ha.step hj' h
    have hin : A.layer (j+1) ⊆ (A.chain B).layer (j+1) := by
      by_cases hj'' : j+1 < d
      · rw [layer_chain_left hj'']
      · rw [layer_chain_right (by omega) (by omega), show j+1 = d by omega, Nat.sub_self]
        exact hjoin
    exact ⟨p, Finset.mem_union_left _ he, hin h1, hin h2⟩
  · rw [layer_chain_right (by omega) hj.le] at h
    obtain ⟨p, he, h1, h2⟩ := hb.step (by omega) h
    rw [layer_chain_right (by omega) (by omega), show j+1-d = j-d+1 by omega]
    exact ⟨p, Finset.mem_union_right _ he, h1, h2⟩

theorem fits_chain : (A.chain B).Fits P ↔ A.Fits P ∧ B.Fits P := by
  simp only [Fits, chain, Finset.forall_mem_union]

/-- Each supplied pair is (source offset, label). The output set is
computed, including both signs of each jump. -/
def step (E : Finset (ℕ × ℕ)) : Block 1 where
  layers j := if j.val = 0 then E.image Prod.fst else
    E.image (fun e => e.1 + (e.2-1)) ∪ E.image (fun e => e.1 + (e.2+1))
  edges := E

theorem first_step (E : Finset (ℕ × ℕ)) : (step E).first = E.image Prod.fst := by
  simp [first, layer, step]

theorem last_step (E : Finset (ℕ × ℕ)) :
    (step E).last = E.image (fun e => e.1 + (e.2-1)) ∪ E.image (fun e => e.1 + (e.2+1)) := by
  simp [last, layer, step]

theorem closed_step (E : Finset (ℕ × ℕ)) : (step E).Closed := by
  apply closed_of_step
  intro j hj a ha
  have hj' : j = 0 := by omega
  subst j
  change a ∈ (step E).first at ha
  rw [first_step] at ha
  obtain ⟨⟨a,p⟩, hp, rfl⟩ := Finset.mem_image.mp ha
  refine ⟨p, hp, ?_, ?_⟩
  · change _ ∈ (step E).last
    rw [last_step]
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)
  · change _ ∈ (step E).last
    rw [last_step]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)

end Block

/-! Bounded arithmetic tests. All prime exclusions range over q < p.
For the decreasing direction the origin is n-x and the residue M-r. -/

def total (M ell : ℕ) : ℕ := 4 * M * ell
def origin (M r u : ℕ) : ℕ := r + M * u

def Frame (M ell r : ℕ) : Prop :=
  2 ∣ M ∧ 3 ∣ M ∧ r < M ∧ r % 2 = 1 ∧ 3 ∣ r ∧ 4096 ≤ M * ell

def Inside (M r a p : ℕ) : Prop :=
  p.Prime ∧ p ∣ M ∧ p ∣ r + a ∧
  ∀ q ∈ Finset.range p, q.Prime → q ∣ M → ¬ q ∣ r + a

def Outside (M n x a p : ℕ) : Prop :=
  ∀ q ∈ Finset.range p, q.Prime → ¬ q ∣ M → ¬ q ∣ x + a ∧ ¬ q ∣ n - (x + a)

def Size (M ell a _p : ℕ) : Prop := a % 2 = 0 ∧ a + 3 ≤ M * ell

def Ready (M ell r : ℕ) (B : Block b) : Prop :=
  B.Starts ∧ B.Closed ∧ B.Fits (Size M ell) ∧ B.Fits (Inside M r)

def Pass (M ell r u : ℕ) (R L : Block b) : Prop :=
  R.Fits (Outside M (total M ell) (origin M r u)) ∧
  L.Fits (Outside M (total M ell) (total M ell - origin M r u))

instance : Decidable (Frame M ell r) := by unfold Frame; infer_instance
instance : DecidableRel (Inside M r) := by
  intro a p
  unfold Inside
  infer_instance
instance : DecidableRel (Outside M n x) := by
  intro a p
  unfold Outside
  infer_instance
instance : DecidableRel (Size M ell) := by
  intro a p
  unfold Size
  infer_instance
instance : Decidable (Ready M ell r B) := by unfold Ready; infer_instance
instance : Decidable (Pass M ell r u R L) := by unfold Pass; infer_instance

theorem total_eq : total M ell = 4 * (M * ell) := Nat.mul_assoc _ _ _
theorem modulus_dvd : M ∣ total M ell :=
  dvd_mul_of_dvd_left (Nat.dvd_mul_left _ 4) ell
theorem origin_mod : origin M r u % M = r % M := Nat.add_mul_mod_self_left _ _ _

theorem Frame.bounds (h : Frame M ell r) (hu : ell ≤ u ∧ u < 2*ell) :
    16384 ≤ total M ell ∧ Even (total M ell) ∧
    Valid (total M ell) (origin M r u) ∧ M * ell ≤ origin M r u ∧
    origin M r u < 2 * (M * ell) ∧ Label (total M ell) (origin M r u) 3 := by
  obtain ⟨h2, h3, hr, ho, ht, hs⟩ := h
  have hres := origin_mod (M := M) (r := r) (u := u)
  have hx3 := (dvd_of_residue hres h3).mpr ht
  have hx2 : ¬ 2 ∣ origin M r u := fun he => by
    have := (dvd_of_residue hres h2).mp he
    omega
  have he : Even (total M ell) := by rw [total_eq, Nat.even_iff]; omega
  have hlo := Nat.mul_le_mul_left M hu.1
  have hhi := Nat.mul_le_mul_left M (show u + 1 ≤ 2 * ell by omega)
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm M 2] at hhi
  have ha : M * ell ≤ origin M r u := by unfold origin; omega
  have hb : origin M r u < 2 * (M * ell) := by unfold origin; omega
  have hv : Valid (total M ell) (origin M r u) := by unfold Valid; rw [total_eq]; omega
  exact ⟨by rw [total_eq]; omega, he, hv, ha, hb,
    (label_three_iff he hv).mpr ⟨h3.trans modulus_dvd, hx3⟩⟩

theorem inside_outside_iff :
    Inside M r a p ∧ Outside M n x a p ↔ Sift M n (r+a) (x+a) p := by
  simp only [Inside, Outside, Sift, Finset.mem_range]
  constructor
  · rintro ⟨⟨hp, hm, hr, hi⟩, ho⟩
    exact ⟨hp, hm, hr, fun q hq hlt => hi q hlt hq, fun q hq hlt => ho q hlt hq⟩
  · rintro ⟨hp, hm, hr, hi, ho⟩
    exact ⟨⟨hp, hm, hr, fun q hlt hq => hi q hq hlt⟩, fun q hlt hq => ho q hq hlt⟩

theorem spf_iff (hm : M ∣ n) (hx : x % M = r % M) (hv : Valid n (x+a)) :
    Inside M r a p ∧ Outside M n x a p ↔ p ∣ M ∧ Label n (x+a) p :=
  inside_outside_iff.trans (sift_iff hm hv (Nat.add_mod_eq_add_mod_right a hx))

theorem Ready.labeled (h : Ready M ell r B)
    (hx : Valid (total M ell) x) (hu : x ≤ 3 * (M * ell)) (hr : x % M = r % M)
    (ho : B.Fits (Outside M (total M ell) x)) :
    Labeled (total M ell) x b (fun j a => a ∈ B.layer j) := by
  obtain ⟨hs, hc, hsize, hi⟩ := h
  apply Block.labeled hs hc
  intro e he
  have hv : Valid (total M ell) (x+e.1) := by
    have ha := hsize e he
    unfold Size at ha
    unfold Valid at hx ⊢
    rw [total_eq]
    omega
  exact ((spf_iff modulus_dvd hr hv).mp ⟨hi e he, ho e he⟩).2

theorem both_fail (h : Frame M ell r) (hu : ell ≤ u ∧ u < 2*ell)
    (hr : Ready M ell r R) (hl : Ready M ell (M-r) L) (hp : Pass M ell r u R L) :
    ¬ Can (total M ell) true b (origin M r u) ∧
    ¬ Can (total M ell) false b (origin M r u) := by
  obtain ⟨hn, he, hv, hlo, hhi, h0⟩ := h.bounds hu
  have hres := mirror_residue modulus_dvd hv.le_n origin_mod h.2.2.1.le
  exact layers_fail (by omega) he hv h0
    (hr.labeled hv (by omega) origin_mod hp.1)
    (hl.labeled (hv.reflect he) (by rw [total_eq]; omega) hres hp.2)

theorem budget_iff (hn : 0 < n) : Nat.log 2 n ≤ b ↔ n < 2 ^ (b+1) :=
  (Nat.lt_succ_iff (m := Nat.log 2 n) (n := b)).symm.trans
    (Nat.log_lt_iff_lt_pow (by decide) hn.ne')

theorem refute_of_blocks (h : Frame M ell r) (hu : ell ≤ u ∧ u < 2*ell)
    (hr : Ready M ell r R) (hl : Ready M ell (M-r) L) (hp : Pass M ell r u R L)
    (hb : total M ell < 2 ^ (b+1)) : ¬ Frozen := by
  obtain ⟨hn, he, hv, _⟩ := h.bounds hu
  obtain ⟨h1, h2⟩ := both_fail h hu hr hl hp
  have hlog := (budget_iff (by omega : 0 < total M ell)).mpr hb
  exact GN06.refute hn he hv (fun hc => h1 (hc.mono hlog)) (fun hc => h2 (hc.mono hlog))

/-- If M = 2Q and a three-step entrance precedes d internal moves,
the exact bit condition is Q * ell < 2^(d+1). -/
theorem terminal_bits :
    total (2*Q) ell < 2 ^ (3+d+1) ↔ Q * ell < 2 ^ (d+1) := by
  rw [total_eq, Nat.mul_assoc, show 3+d+1 = 3+(d+1) by omega, pow_add]
  omega

theorem refute_terminal (h : Frame (2*Q) ell r) (hu : ell ≤ u ∧ u < 2*ell)
    {U V : Block (3+d)} (hr : Ready (2*Q) ell r U) (hl : Ready (2*Q) ell (2*Q-r) V)
    (hp : Pass (2*Q) ell r u U V) (hb : Q * ell < 2 ^ (d+1)) : ¬ Frozen :=
  refute_of_blocks h hu hr hl hp (terminal_bits.mpr hb)

/-- Raw data carry no correctness hypotheses. -/
structure Data where
  length : ℕ
  modulus : ℕ
  ell : ℕ
  residue : ℕ
  multiplier : ℕ
  right : Block length
  left : Block length

def Data.Valid (D : Data) : Prop :=
  Frame D.modulus D.ell D.residue ∧ D.ell ≤ D.multiplier ∧ D.multiplier < 2 * D.ell ∧
  Ready D.modulus D.ell D.residue D.right ∧
  Ready D.modulus D.ell (D.modulus - D.residue) D.left ∧
  Pass D.modulus D.ell D.residue D.multiplier D.right D.left ∧
  total D.modulus D.ell < 2 ^ (D.length + 1)

instance (D : Data) : Decidable D.Valid := by unfold Data.Valid; infer_instance

def Data.check (D : Data) : Bool := decide D.Valid

theorem Data.check_iff (D : Data) : D.check = true ↔ D.Valid := by
  rw [Data.check, decide_eq_true_eq]

theorem Data.refute {D : Data} (h : D.check = true) : ¬ Frozen := by
  obtain ⟨hf, hu, hu', hr, hl, hp, hb⟩ := D.check_iff.mp h
  exact refute_of_blocks hf ⟨hu, hu'⟩ hr hl hp hb

theorem refute_of_certificate (D : {D : Data // D.check = true}) : ¬ Frozen :=
  Data.refute D.property


/-! Finite families of transitions, including connecting graphs and
parallel translated copies. -/

def neighbor (c : ℕ) (s : Bool) : ℕ := if s then c+1 else c-1

namespace Block

variable {ι : Type*} [Fintype ι] {g f : ι → ℕ}

def links (g f : ι → ℕ) : Block 1 :=
  step (Finset.univ.image (fun i => (g i, f i - g i)))

theorem closed_links : (links g f).Closed := closed_step _

theorem mem_links_first : a ∈ (links g f).first ↔ ∃ i, g i = a := by
  simp [links, first_step, Finset.image_image]

theorem mem_links_last (hl : ∀ i, g i < f i) :
    a ∈ (links g f).last ↔ ∃ i s, neighbor (f i) s = a := by
  rw [links, last_step, Finset.mem_union, Finset.image_image, Finset.image_image]
  constructor
  · rintro (h | h)
    · obtain ⟨i, _, he⟩ := Finset.mem_image.mp h
      have := hl i
      refine ⟨i, false, ?_⟩
      simp only [Function.comp_apply, neighbor, Bool.false_eq_true, ite_false] at he ⊢
      omega
    · obtain ⟨i, _, he⟩ := Finset.mem_image.mp h
      have := hl i
      refine ⟨i, true, ?_⟩
      simp only [Function.comp_apply, neighbor, ite_true] at he ⊢
      omega
  · rintro ⟨i, s, rfl⟩
    have := hl i
    cases s with
    | false =>
      left
      refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
      simp only [Function.comp_apply, neighbor, Bool.false_eq_true, ite_false]
      omega
    | true =>
      right
      refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
      simp only [Function.comp_apply, neighbor, ite_true]
      omega

theorem fits_links : (links g f).Fits P ↔ ∀ i, P (g i) (f i - g i) := by
  simp [Fits, links, step]

theorem links_join {κ : Type*} [Fintype κ] {g' f' : κ → ℕ}
    (hl : ∀ i, g i < f i) (hj : ∀ i s, ∃ t, g' t = neighbor (f i) s) :
    (links g f).last ⊆ (links g' f').first := by
  intro a ha
  obtain ⟨i, s, rfl⟩ := (mem_links_last hl).mp ha
  exact mem_links_first.mpr (hj i s)

def copies (B : Block b) (g : ι → ℕ) : Block b where
  layers j := Finset.univ.biUnion (fun i => (B.shift (g i)).layers j)
  edges := Finset.univ.biUnion (fun i => (B.shift (g i)).edges)

theorem mem_copies_layer :
    a ∈ (B.copies g).layer j ↔ ∃ i, a ∈ (B.shift (g i)).layer j := by
  by_cases hj : j ≤ b <;> simp [layer, copies, hj]

theorem Closed.copies (hc : B.Closed) (g : ι → ℕ) : (B.copies g).Closed := by
  apply closed_of_step
  intro j hj a ha
  obtain ⟨i, hi⟩ := mem_copies_layer.mp ha
  obtain ⟨p, he, h1, h2⟩ := (hc.shift _).step hj hi
  exact ⟨p, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, he⟩,
    mem_copies_layer.mpr ⟨i, h1⟩, mem_copies_layer.mpr ⟨i, h2⟩⟩

theorem fits_copies : (B.copies g).Fits P ↔ ∀ i, B.Fits (fun a p => P (g i + a) p) := by
  constructor
  · intro h i
    apply fits_shift.mp
    intro e he
    exact h e (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, he⟩)
  · intro h e he
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he
    exact fits_shift.mpr (h i) e hi

def Entry (B : Block b) (c : ℕ) : Prop := ∀ s, neighbor c s ∈ B.first

instance {c : ℕ} : Decidable (B.Entry c) := by unfold Entry; infer_instance

theorem links_copies {c : ℕ} (hc : 0 < c) (he : B.Entry c)
    (hl : ∀ i, g i < f i + c) :
    (links g (fun i => f i + c)).last ⊆ (B.copies f).first := by
  intro a ha
  obtain ⟨i, s, rfl⟩ := (mem_links_last hl).mp ha
  apply mem_copies_layer.mpr
  refine ⟨i, ?_⟩
  rw [layer_shift]
  apply Finset.mem_image.mpr
  refine ⟨neighbor c s, he s, ?_⟩
  unfold neighbor
  split <;> omega

end Block

/-! The three entrance moves of the terminal construction. Each of
the two first offsets branches twice, producing eight translated
copies per direction. The two directions may use independent trees. -/

structure Tree where
  h : Bool → ℕ
  c : Bool × Bool → ℕ
  shift : (Bool × Bool) × Bool → ℕ

namespace Tree

def root (i : Bool) : ℕ := neighbor 3 i

def second (T : Tree) (i : Bool × Bool) : ℕ := neighbor (T.h i.1) i.2

def third (T : Tree) (i : (Bool × Bool) × Bool) : ℕ := neighbor (T.c i.1) i.2

def Ordered (T : Tree) (c : ℕ) : Prop :=
  (∀ i, root i < T.h i) ∧ (∀ i, T.second i < T.c i) ∧ (∀ i, T.third i < T.shift i + c)

instance {T : Tree} {c : ℕ} : Decidable (T.Ordered c) := by unfold Ordered; infer_instance

def bridge (T : Tree) (c : ℕ) : Block 3 :=
  ((Block.links root T.h).chain (Block.links T.second T.c)).chain
    (Block.links T.third (fun i => T.shift i + c))

def attach (T : Tree) (c : ℕ) (B : Block b) : Block (3+b) :=
  (T.bridge c).chain (B.copies T.shift)

theorem starts (T : Tree) (c : ℕ) (B : Block b) : (T.attach c B).Starts := by
  rw [Block.Starts, attach, Block.first_chain (by decide), bridge,
    Block.first_chain (by decide), Block.first_chain (by decide)]
  exact ⟨Block.mem_links_first.mpr ⟨false, rfl⟩, Block.mem_links_first.mpr ⟨true, rfl⟩⟩

theorem closed {T : Tree} {c : ℕ} (ht : T.Ordered c) (hc : 0 < c)
    (he : B.Entry c) (hb : B.Closed) : (T.attach c B).Closed := by
  obtain ⟨h1, h2, h3⟩ := ht
  unfold attach bridge
  refine Block.Closed.chain ?_ (hb.copies _) ?_
  · refine Block.Closed.chain ?_ Block.closed_links ?_
    · exact Block.closed_links.chain Block.closed_links
        (Block.links_join h1 (fun i s => ⟨(i,s), rfl⟩))
    · rw [Block.last_chain]
      exact Block.links_join h2 (fun i s => ⟨(i,s), rfl⟩)
  · rw [Block.last_chain]
    exact Block.links_copies hc he h3

theorem fits_bridge {T : Tree} {c : ℕ} :
    (T.bridge c).Fits P ↔
      (∀ i, P (root i) (T.h i - root i)) ∧
      (∀ i, P (T.second i) (T.c i - T.second i)) ∧
      ∀ i, P (T.third i) (T.shift i + c - T.third i) := by
  rw [bridge, Block.fits_chain, Block.fits_chain, Block.fits_links,
    Block.fits_links, Block.fits_links, and_assoc]

theorem fits_attach {T : Tree} {c : ℕ} :
    (T.attach c B).Fits P ↔ (T.bridge c).Fits P ∧
      ∀ i, B.Fits (fun a p => P (T.shift i + a) p) := by
  rw [attach, Block.fits_chain, Block.fits_copies]

end Tree

/-- The structural part of an attached tree is checked once, even
when many different values of the final multiplier are considered. -/
def Tree.Fixed (T : Tree) (c : ℕ) (B : Block b) (M ell r : ℕ) : Prop :=
  T.Ordered c ∧ (T.attach c B).Fits (Size M ell) ∧ (T.attach c B).Fits (Inside M r)

instance {T : Tree} {c : ℕ} : Decidable (T.Fixed c B M ell r) := by
  unfold Tree.Fixed
  infer_instance

theorem Tree.ready {T : Tree} {c : ℕ} (ht : T.Fixed c B M ell r)
    (hc : 0 < c) (he : B.Entry c) (hb : B.Closed) :
    Ready M ell r (T.attach c B) :=
  ⟨T.starts c B, Tree.closed ht.1 hc he hb, ht.2⟩

theorem refute_of_trees {T U : Tree} {c : ℕ} (hc : 0 < c) (he : B.Entry c) (hb : B.Closed)
    (h : Frame (2*Q) ell r) (hu : ell ≤ u ∧ u < 2*ell)
    (ht : T.Fixed c B (2*Q) ell r) (hv : U.Fixed c B (2*Q) ell (2*Q-r))
    (hp : Pass (2*Q) ell r u (T.attach c B) (U.attach c B))
    (hbits : Q * ell < 2 ^ (b+1)) : ¬ Frozen :=
  refute_terminal h hu (Tree.ready ht hc he hb) (Tree.ready hv hc he hb) hp hbits


/-! Integer offsets in a mathematical construction become ordinary
natural offsets in the reflected row. No truncated subtraction is used
to test a potentially negative expression r-a. -/

def side (inc : Bool) (m r : ℕ) : ℕ := if inc then r else m-r

def signed (inc : Bool) (a : ℕ) : ℤ := if inc then (a : ℤ) else -(a : ℤ)

def Avoid (n x : ℕ) (t : ℤ) (q : ℕ) : Prop :=
  ¬ (q : ℤ) ∣ (x : ℤ) + t ∧ ¬ (q : ℤ) ∣ (n : ℤ) - ((x : ℤ) + t)

def Protected (M n x K : ℕ) (S : Finset ℤ) : Prop :=
  ∀ t ∈ S, ∀ q ∈ Finset.range K, q.Prime → ¬ q ∣ M → Avoid n x t q

instance {t : ℤ} : Decidable (Avoid n x t q) := by unfold Avoid; infer_instance
instance {S : Finset ℤ} {K : ℕ} : Decidable (Protected M n x K S) := by
  unfold Protected
  infer_instance

theorem signed_dvd_iff {inc : Bool} (hr : r ≤ M) (hq : q ∣ M) :
    q ∣ side inc M r + a ↔ (q : ℤ) ∣ (r : ℤ) + signed inc a := by
  cases inc with
  | true =>
    simp only [side, signed, ite_true]
    rw [← Int.natCast_add, Int.natCast_dvd_natCast]
  | false =>
    have hd : (q : ℤ) ∣ (M : ℤ) := Int.natCast_dvd_natCast.mpr hq
    have he : ((side false M r + a : ℕ) : ℤ) =
        (M : ℤ) - ((r : ℤ) + signed false a) := by
      simp only [side, signed, Bool.false_eq_true, ite_false]
      omega
    rw [← Int.natCast_dvd_natCast, he]
    constructor
    · intro h
      have hh := Int.dvd_sub hd h
      simpa using hh
    · exact Int.dvd_sub hd

theorem inside_signed_iff {inc : Bool} (hr : r ≤ M) :
    Inside M (side inc M r) a p ↔
      p.Prime ∧ p ∣ M ∧ (p : ℤ) ∣ (r : ℤ) + signed inc a ∧
      ∀ q ∈ Finset.range p, q.Prime → q ∣ M → ¬ (q : ℤ) ∣ (r : ℤ) + signed inc a := by
  unfold Inside
  apply and_congr_right
  intro _
  apply and_congr_right
  intro hm
  rw [signed_dvd_iff hr hm]
  apply and_congr_right
  intro _
  constructor <;> intro h q hq hq' hM <;> specialize h q hq hq' hM
  · rwa [← signed_dvd_iff hr hM]
  · rwa [signed_dvd_iff hr hM]

theorem avoid_iff {inc : Bool} (hx : x ≤ n) (hy : side inc n x + a ≤ n) :
    Avoid n x (signed inc a) q ↔
     ¬ q ∣ side inc n x + a ∧ ¬ q ∣ n - (side inc n x + a) := by
  rw [Avoid, ← Int.natCast_dvd_natCast, ← Int.natCast_dvd_natCast]
  cases inc with
  | true =>
    simp only [side, signed, ite_true] at hy ⊢
    rw [Int.natCast_sub hy, Int.natCast_add]
  | false =>
    have h1 : ((side false n x + a : ℕ) : ℤ) =
        (n : ℤ) - ((x : ℤ) + signed false a) := by
      simp only [side, signed, Bool.false_eq_true, ite_false]
      omega
    have h2 : ((n - (side false n x + a) : ℕ) : ℤ) = (x : ℤ) + signed false a := by omega
    rw [h1, h2, and_comm]

theorem outside_signed_iff {inc : Bool} (hx : x ≤ n) (hy : side inc n x + a ≤ n) :
    Outside M n (side inc n x) a p ↔
      ∀ q ∈ Finset.range p, q.Prime → ¬ q ∣ M → Avoid n x (signed inc a) q := by
  simp only [Outside, avoid_iff hx hy]

theorem Protected.outside {inc : Bool} {K : ℕ} {S : Finset ℤ}
    (hs : Protected M n x K S) (hx : x ≤ n) (hy : side inc n x + a ≤ n)
    (hm : signed inc a ∈ S) (hp : p ≤ K) : Outside M n (side inc n x) a p := by
  apply (outside_signed_iff hx hy).mpr
  intro q hq
  exact hs _ hm q (Finset.mem_range.mpr ((Finset.mem_range.mp hq).trans_le hp))

theorem Frame.side_odd {inc : Bool} (h : Frame M ell r) : side inc M r % 2 = 1 := by
  obtain ⟨h2, _, hr, ho, _⟩ := h
  unfold side
  split <;> omega

theorem Frame.room {inc : Bool} (h : Frame M ell r) (hu : ell ≤ u ∧ u < 2*ell)
    (hs : Size M ell a p) : side inc (total M ell) (origin M r u) + a ≤ total M ell := by
  obtain ⟨_, _, _, hlo, hhi, _⟩ := h.bounds hu
  unfold Size at hs
  rw [total_eq]
  unfold side
  split <;> omega


/-! Sparse templates. Only designated offsets with large labels need
additional exclusions when the modulus changes. -/

theorem inside_gcd_iff :
    Inside M r a p ↔ Nat.gcd M (r+a) ≠ 1 ∧ (Nat.gcd M (r+a)).minFac = p := by
  constructor
  · rintro ⟨hp, hm, hr, hs⟩
    have hd := Nat.dvd_gcd hm hr
    have hg : Nat.gcd M (r+a) ≠ 1 := by
      intro h
      rw [h, Nat.dvd_one] at hd
      exact hp.ne_one hd
    refine ⟨hg, Nat.le_antisymm (Nat.minFac_le_of_dvd hp.two_le hd) ?_⟩
    apply le_of_not_gt
    intro h
    have hu := Nat.dvd_gcd_iff.mp (Nat.minFac_dvd (Nat.gcd M (r+a)))
    exact hs _ (Finset.mem_range.mpr h) (Nat.minFac_prime hg) hu.1 hu.2
  · rintro ⟨hg, rfl⟩
    have hu := Nat.dvd_gcd_iff.mp (Nat.minFac_dvd (Nat.gcd M (r+a)))
    refine ⟨Nat.minFac_prime hg, hu.1, hu.2, ?_⟩
    intro q hq hprime hM hr
    exact (Nat.not_le_of_lt (Finset.mem_range.mp hq))
      (Nat.minFac_le_of_dvd hprime.two_le (Nat.dvd_gcd hM hr))

/-- The old modulus may be its odd part. high only needs to contain
the sources with labels above cut. cap bounds all labels. -/
structure Template (b : ℕ) where
  block : Block b
  entrance : ℕ
  modulus : ℕ
  residue : ℕ
  cut : ℕ
  cap : ℕ
  high : Finset ℕ

namespace Template

variable {D : Template b}

/-- Each old source belongs to the indicated branch, with a local
least factor certified entirely on the old modulus. -/
def Source (D : Template b) (a p : ℕ) : Prop :=
  a % 2 = 0 ∧ Inside D.modulus D.residue a p ∧ p ≤ D.cap ∧
  (D.cut < p → a ∈ D.high)

def Valid (D : Template b) : Prop :=
  0 < D.entrance ∧ D.block.Entry D.entrance ∧ D.block.Closed ∧
  (∀ q ∈ Finset.range (D.cut+1), q.Prime → q ≠ 2 → q ∣ D.modulus) ∧
  D.block.Fits D.Source

def Moved (D : Template b) (M r k : ℕ) : Prop :=
  D.modulus ∣ M ∧ k % 2 = 0 ∧ (r+k) % D.modulus = D.residue % D.modulus ∧
  ∀ a ∈ D.high, ∀ q ∈ Finset.range D.cap, q.Prime → q ≠ 2 →
    q ∣ M → ¬ q ∣ D.modulus → ¬ q ∣ r + (k+a)

instance : DecidableRel D.Source := by intro a p; unfold Source; infer_instance
instance : Decidable D.Valid := by unfold Valid; infer_instance
instance : Decidable (D.Moved M r k) := by unfold Moved; infer_instance

theorem Valid.transport (h : D.Valid) (hm : D.Moved M r k) (hr : r % 2 = 1)
    (hs : D.Source a p) : Inside M r (k+a) p := by
  obtain ⟨_, _, _, hsmall, _⟩ := h
  obtain ⟨hd, hk, hres, hhigh⟩ := hm
  obtain ⟨he, ⟨hp, hpD, hpr, hqD⟩, hpc, hlarge⟩ := hs
  have hmod := Nat.add_mod_eq_add_mod_right a hres
  rw [Nat.add_assoc] at hmod
  refine ⟨hp, hpD.trans hd, (dvd_of_residue hmod hpD).mpr hpr, ?_⟩
  intro q hq hqp hqM
  by_cases hq2 : q = 2
  · subst q
    omega
  by_cases hqd : q ∣ D.modulus
  · exact fun hq' => hqD q hq hqp hqd ((dvd_of_residue hmod hqd).mp hq')
  have hlow : D.cut < q :=
    lt_of_not_ge (fun hle => hqd (hsmall q (Finset.mem_range.mpr (by omega)) hqp hq2))
  have hlt := Finset.mem_range.mp hq
  exact hhigh a (hlarge (by omega)) q (Finset.mem_range.mpr (by omega)) hqp hq2 hqM hqd

theorem Valid.outside (h : D.Valid) (hs : D.Source a p) (hd : D.modulus ∣ M)
    (h2 : 2 ∣ M) {inc : Bool} {S : Finset ℤ} (hx : x ≤ n)
    (hy : side inc n x + (k+a) ≤ n) (hprot : Protected M n x D.cap S)
    (hmem : a ∈ D.high → signed inc (k+a) ∈ S) :
    Outside M n (side inc n x) (k+a) p := by
  by_cases hlarge : D.cut < p
  · exact hprot.outside hx hy (hmem (hs.2.2.2 hlarge)) hs.2.2.1
  intro q hq hqp hqM
  have hq2 : q ≠ 2 := fun he => hqM (he.symm ▸ h2)
  have hlt := Finset.mem_range.mp hq
  exact (hqM ((h.2.2.2.1 q (Finset.mem_range.mpr (by omega)) hqp hq2).trans hd)).elim

end Template

variable {D : Template b} {T U : Tree} {W : ℕ} {inc : Bool}

/-- Only the three entrance moves are checked individually on the new
modulus. All translated internal labels are recovered by transport. -/
def Tree.Placed (T : Tree) (D : Template b) (M ell r W : ℕ) : Prop :=
  T.Ordered D.entrance ∧ (T.attach D.entrance D.block).Fits (Size M ell) ∧
  (T.bridge D.entrance).Fits (fun a p => p ≤ W ∧ Inside M r a p) ∧
  ∀ i, D.Moved M r (T.shift i)

instance : Decidable (T.Placed D M ell r W) := by unfold Tree.Placed; infer_instance

theorem Tree.Placed.fixed (h : T.Placed D M ell r W) (hd : D.Valid) (hr : r % 2 = 1) :
    T.Fixed D.entrance D.block M ell r := by
  obtain ⟨ht, hs, hf, hm⟩ := h
  refine ⟨ht, hs, Tree.fits_attach.mpr ⟨hf.mono (fun _ _ h => h.2), ?_⟩⟩
  intro i
  exact hd.2.2.2.2.mono (fun _ _ h => hd.transport (hm i) hr h)

def Tree.fresh (T : Tree) (c : ℕ) (inc : Bool) : Finset ℤ :=
  (T.bridge c).edges.image (fun e => signed inc e.1)

def Tree.old (T : Tree) (E : Finset ℕ) (inc : Bool) : Finset ℤ :=
  Finset.univ.biUnion (fun i => E.image (fun a => signed inc (T.shift i + a)))

def newSources (T U : Tree) (c : ℕ) : Finset ℤ :=
  T.fresh c true ∪ U.fresh c false

def oldSources (T U : Tree) (E : Finset ℕ) : Finset ℤ :=
  T.old E true ∪ U.old E false

def Survives (D : Template b) (T U : Tree) (M ell r u W : ℕ) : Prop :=
  Protected M (total M ell) (origin M r u) W (newSources T U D.entrance) ∧
  Protected M (total M ell) (origin M r u) D.cap (oldSources T U D.high)

instance : Decidable (Survives D T U M ell r u W) := by unfold Survives; infer_instance

theorem Tree.Placed.outside {S V : Finset ℤ} (ht : T.Placed D M ell (side inc M r) W)
    (hd : D.Valid) (hf : Frame M ell r) (hu : ell ≤ u ∧ u < 2*ell)
    (hs : T.fresh D.entrance inc ⊆ S) (hv : T.old D.high inc ⊆ V)
    (h1 : Protected M (total M ell) (origin M r u) W S)
    (h2 : Protected M (total M ell) (origin M r u) D.cap V) :
    (T.attach D.entrance D.block).Fits
      (Outside M (total M ell) (side inc (total M ell) (origin M r u))) := by
  obtain ⟨_, hsize, hnew, hm⟩ := ht
  obtain ⟨hs1, hs2⟩ := Tree.fits_attach.mp hsize
  have hx := (hf.bounds hu).2.2.1.le_n
  rw [Tree.fits_attach]
  constructor
  · intro e he
    exact h1.outside hx (hf.room hu (hs1 e he)) (hs (Finset.mem_image_of_mem _ he))
      (hnew e he).1
  · intro i e he
    apply hd.outside (hd.2.2.2.2 e he) (hm i).1 hf.1 hx (hf.room hu (hs2 i e he)) h2
    intro ha
    exact hv (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ ha⟩)

theorem Survives.pass (hs : Survives D T U M ell r u W)
    (hd : D.Valid) (hf : Frame M ell r) (hu : ell ≤ u ∧ u < 2*ell)
    (ht : T.Placed D M ell r W) (hv : U.Placed D M ell (M-r) W) :
    Pass M ell r u (T.attach D.entrance D.block) (U.attach D.entrance D.block) := by
  constructor
  · exact Tree.Placed.outside (inc := true) ht hd hf hu (fun _ h => Finset.mem_union_left _ h)
      (fun _ h => Finset.mem_union_left _ h) hs.1 hs.2
  · exact Tree.Placed.outside (inc := false) hv hd hf hu (fun _ h => Finset.mem_union_right _ h)
      (fun _ h => Finset.mem_union_right _ h) hs.1 hs.2

theorem sparse_terminal (hd : D.Valid) (hf : Frame (2*Q) ell r)
    (ht : T.Placed D (2*Q) ell r W) (hv : U.Placed D (2*Q) ell (2*Q-r) W)
    (hu : ell ≤ u ∧ u < 2*ell) (hs : Survives D T U (2*Q) ell r u W)
    (hb : Q * ell < 2 ^ (b+1)) : ¬ Frozen :=
  refute_of_trees hd.1 hd.2.1 hd.2.2.1 hf hu (ht.fixed hd hf.2.2.2.1)
    (hv.fixed hd (hf.side_odd (inc := false))) (hs.pass hd hf hu ht hv) hb

/-- Number of multipliers in the prescribed interval failing the two
different ranges of exclusions. -/
def rejected (D : Template b) (T U : Tree) (M ell r W : ℕ) : Finset ℕ :=
  (Finset.Ico ell (2*ell)).filter (fun u => ¬ Survives D T U M ell r u W)

theorem rejected_lt_iff :
    (rejected D T U M ell r W).card < ell ↔
      ∃ u, (ell ≤ u ∧ u < 2 * ell) ∧ Survives D T U M ell r u W := by
  let I := Finset.Ico ell (2*ell)
  let good := fun u => Survives D T U M ell r u W
  have hI : I.card = ell := by rw [show I = _ from rfl, Nat.card_Ico]; omega
  have hc : (I.filter good).card + (rejected D T U M ell r W).card = I.card :=
    Finset.card_filter_add_card_filter_not good
  have hi : (rejected D T U M ell r W).card < ell ↔ 0 < (I.filter good).card := by omega
  rw [hi, Finset.card_pos, Finset.Nonempty]
  simp only [Finset.mem_filter, I, Finset.mem_Ico, good]

theorem sparse_distance (hd : D.Valid) (hf : Frame M ell r)
    (ht : T.Placed D M ell r W) (hv : U.Placed D M ell (M-r) W)
    (hu : ell ≤ u ∧ u < 2*ell) (hs : Survives D T U M ell r u W) :
    16384 ≤ total M ell ∧ Even (total M ell) ∧
    Valid (total M ell) (origin M r u) ∧ M * ell ≤ origin M r u ∧
    origin M r u < 2 * (M * ell) ∧
    ¬ Can (total M ell) true (3+b) (origin M r u) ∧
    ¬ Can (total M ell) false (3+b) (origin M r u) := by
  obtain ⟨hn, he, hx, hlo, hhi, _⟩ := hf.bounds hu
  exact ⟨hn, he, hx, hlo, hhi, both_fail hf hu
    (Tree.ready (ht.fixed hd hf.2.2.2.1) hd.1 hd.2.1 hd.2.2.1)
    (Tree.ready (hv.fixed hd (hf.side_odd (inc := false))) hd.1 hd.2.1 hd.2.2.1)
    (hs.pass hd hf hu ht hv)⟩

theorem refute_of_count (hd : D.Valid) (hf : Frame (2*Q) ell r)
    (ht : T.Placed D (2*Q) ell r W) (hv : U.Placed D (2*Q) ell (2*Q-r) W)
    (hs : (rejected D T U (2*Q) ell r W).card < ell)
    (hb : Q * ell < 2 ^ (b+1)) : ¬ Frozen := by
  obtain ⟨u, hu, hw⟩ := rejected_lt_iff.mp hs
  exact sparse_terminal hd hf ht hv hu hw hb

end GN06.Obstruction
