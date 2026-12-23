import Mathlib
import Conjectures.TriangleLogSaving.Rg01
import Conjectures.TriangleLogSaving.Rg02
import Conjectures.TriangleLogSaving.Rg08.Count

/- RG08, structural part. Everything here is read off two verified
community modules. Rg01 (kanfanle233) gives the two 80-point relations
and the criterion for a labeling to have a full encoding. Rg02 (fyyyaug)
gives the two masks of a two-point row. The names D, q, cut, row, tag,
ker, decode come from Jr11.Transport (cyrofan), Jg11.Decoder and
Jg11.Forward (zzgtzsgm), By13 (carl-joseph-lee). -/
noncomputable section
namespace RG8
open Finset PhaseRows JR11Code JG11

def BijD (f : ℕ → ℕ) : Prop := D.image f = rowset ∧ Set.InjOn f (↑D : Set ℕ)

def EncM (f : ℕ → ℕ) (m : ℕ → Finset ℕ) : Prop :=
  BijD f ∧ (∀ i ∈ range 175, m i ∈ (range 169).powerset ∧
    (cut (m i) = (row i).image f ∨ cut (m i) = rowset \ (row i).image f)) ∧
  ((range 175).image m).card = 175

def Enc (f : ℕ → ℕ) : Prop := ∃ m, EncM f m

def rel : Finset (Finset ℕ) :=
  D.powerset.filter fun U => U.card = 80 ∧ ∀ i ∈ range 175, Even ((row i ∩ U).card)

set_option maxRecDepth 8192 in
lemma rg01 : rel.card = 2 ∧ ∃ g : ℕ → ℕ, (BijD g ∧ ∀ x ∈ D, ∀ y ∈ D, x < y → g x < g y) ∧
    ∀ f : ℕ → ℕ, BijD f →
      (Enc f ↔ rel.image (fun U => U.image f) = rel.image (fun U => U.image g)) := by
  have h := Conjectures.TriangleLogSaving.Rg01
  simp only [ite_not] at h
  obtain ⟨h1, g, hg, hall⟩ := h
  exact ⟨h1, g, hg, fun f hf => (hall f hf).1⟩


/-- The two relations, as bit sets of the two parity checks of Rg02. -/
def R1 : Finset ℕ := D.filter fun x => RGTwo.v1.testBit x
def R2 : Finset ℕ := D.filter fun x => (RGTwo.v0 ^^^ RGTwo.v1).testBit x

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
lemma relData : R1.card = 80 ∧ R2.card = 80 ∧ R1 ≠ R2 ∧
    (∀ i ∈ range 175, Even ((row i ∩ R1).card)) ∧
    (∀ i ∈ range 175, Even ((row i ∩ R2).card)) := by
  decide +kernel

lemma rel_eq : rel = {R1, R2} := by
  obtain ⟨c1, c2, hne, e1, e2⟩ := relData
  have m1 : R1 ∈ rel := mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), c1, e1⟩
  have m2 : R2 ∈ rel := mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), c2, e2⟩
  symm
  apply eq_of_subset_of_card_le
  · intro U hU
    rcases mem_insert.mp hU with rfl | hU
    · exact m1
    · rw [mem_singleton.mp hU]; exact m2
  · rw [rg01.1, card_pair hne]

lemma enc_iff {f : ℕ → ℕ} (hf : BijD f) :
    Enc f ↔ ({R1.image f, R2.image f} : Finset (Finset ℕ)) = {R1.image q, R2.image q} := by
  obtain ⟨-, g, hg, hall⟩ := rg01
  have hgq : ∀ x ∈ D, g x = q x := fun x hx => identify hg.1.1 hg.2 hx
  have i1 : R1.image g = R1.image q :=
    image_congr (fun x hx => hgq x (mem_filter.mp (mem_coe.mp hx)).1)
  have i2 : R2.image g = R2.image q :=
    image_congr (fun x hx => hgq x (mem_filter.mp (mem_coe.mp hx)).1)
  rw [hall f hf, rel_eq, image_insert, image_singleton, image_insert, image_singleton, i1, i2]

lemma pair_cases {α : Type*} [DecidableEq α] {a b c d : α}
    (h : ({a, b} : Finset α) = {c, d}) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have h' := congrArg (fun s : Finset α => (s : Set α)) h
  simp only [coe_pair] at h'
  exact Set.pair_eq_pair_iff.mp h'

def swp (k : ℕ) : ℕ := if k = 1 then 3 else if k = 3 then 1 else k

lemma code_eq (x : ℕ) : RGTwo.code x =
    if RGTwo.v1.testBit x = true then
      (if (RGTwo.v0 ^^^ RGTwo.v1).testBit x = true then 2 else 3)
    else (if (RGTwo.v0 ^^^ RGTwo.v1).testBit x = true then 1 else 0) := by
  unfold RGTwo.code
  rw [Nat.testBit_xor]
  cases RGTwo.v0.testBit x <;> cases RGTwo.v1.testBit x <;> simp

lemma bits_of_code {x y : ℕ} (h : RGTwo.code y = RGTwo.code x) :
    RGTwo.v1.testBit y = RGTwo.v1.testBit x ∧
    (RGTwo.v0 ^^^ RGTwo.v1).testBit y = (RGTwo.v0 ^^^ RGTwo.v1).testBit x := by
  rw [code_eq, code_eq] at h
  cases h1 : RGTwo.v1.testBit x <;> cases h2 : (RGTwo.v0 ^^^ RGTwo.v1).testBit x <;>
    cases h3 : RGTwo.v1.testBit y <;> cases h4 : (RGTwo.v0 ^^^ RGTwo.v1).testBit y <;>
    simp [h1, h2, h3, h4] at h ⊢

lemma mem_R1 {x : ℕ} (hx : x ∈ D) : x ∈ R1 ↔ RGTwo.v1.testBit x = true := by
  simp only [R1, mem_filter, hx, true_and]

lemma mem_R2 {x : ℕ} (hx : x ∈ D) : x ∈ R2 ↔ (RGTwo.v0 ^^^ RGTwo.v1).testBit x = true := by
  simp only [R2, mem_filter, hx, true_and]

lemma classMap {f : ℕ → ℕ} (hf : BijD f) (he : Enc f) :
    (∀ x ∈ D, ∀ y ∈ D, q y = f x → RGTwo.code y = RGTwo.code x) ∨
    (∀ x ∈ D, ∀ y ∈ D, q y = f x → RGTwo.code y = swp (RGTwo.code x)) := by
  have h := (enc_iff hf).mp he
  have mf : ∀ (R : Finset ℕ), R ⊆ D → ∀ x ∈ D, (f x ∈ R.image f ↔ x ∈ R) := by
    intro R hR x hx
    constructor
    · intro h'
      obtain ⟨x', hx', e⟩ := mem_image.mp h'
      rw [← hf.2 (hR hx') hx e]; exact hx'
    · exact mem_image_of_mem f
  have mq : ∀ (R : Finset ℕ), R ⊆ D → ∀ y ∈ D, (q y ∈ R.image q ↔ y ∈ R) := by
    intro R hR y hy
    constructor
    · intro h'
      obtain ⟨y', hy', e⟩ := mem_image.mp h'
      rw [← distinct (hR hy') hy e]; exact hy'
    · exact mem_image_of_mem q
  have s1 : R1 ⊆ D := filter_subset _ _
  have s2 : R2 ⊆ D := filter_subset _ _
  rcases pair_cases h with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · left
    intro x hx y hy hxy
    have t1 : y ∈ R1 ↔ x ∈ R1 := by rw [← mq R1 s1 y hy, ← mf R1 s1 x hx, hxy, e1]
    have t2 : y ∈ R2 ↔ x ∈ R2 := by rw [← mq R2 s2 y hy, ← mf R2 s2 x hx, hxy, e2]
    rw [mem_R1 hx, mem_R1 hy] at t1
    rw [mem_R2 hx, mem_R2 hy] at t2
    rw [code_eq x, code_eq y]
    simp only [t1, t2]
  · right
    intro x hx y hy hxy
    have t1 : y ∈ R2 ↔ x ∈ R1 := by rw [← mq R2 s2 y hy, ← mf R1 s1 x hx, hxy, e1]
    have t2 : y ∈ R1 ↔ x ∈ R2 := by rw [← mq R1 s1 y hy, ← mf R2 s2 x hx, hxy, e2]
    rw [mem_R1 hx, mem_R2 hy] at t1
    rw [mem_R2 hx, mem_R1 hy] at t2
    rw [code_eq x, code_eq y]
    simp only [t1, t2]
    cases RGTwo.v1.testBit x <;> cases (RGTwo.v0 ^^^ RGTwo.v1).testBit x <;> simp [swp]

lemma enc_comp {f κ : ℕ → ℕ} (hf : BijD f) (he : Enc f) (hκD : ∀ x ∈ D, κ x ∈ D)
    (hκi : Set.InjOn κ (↑D : Set ℕ))
    (hκc : ∀ x ∈ D, RGTwo.code (κ x) = RGTwo.code x) : Enc (f ∘ κ) := by
  have imD : D.image κ = D := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      exact hκD x hx
    · rw [card_image_of_injOn hκi]
  have im1 : R1.image κ = R1 := by
    have hs : R1 ⊆ D := filter_subset _ _
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      have hxD := hs hx
      rw [mem_R1 (hκD x hxD), (bits_of_code (hκc x hxD)).1]
      exact (mem_R1 hxD).mp hx
    · rw [card_image_of_injOn (hκi.mono (coe_subset.mpr hs))]
  have im2 : R2.image κ = R2 := by
    have hs : R2 ⊆ D := filter_subset _ _
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      have hxD := hs hx
      rw [mem_R2 (hκD x hxD), (bits_of_code (hκc x hxD)).2]
      exact (mem_R2 hxD).mp hx
    · rw [card_image_of_injOn (hκi.mono (coe_subset.mpr hs))]
  have hb : BijD (f ∘ κ) :=
    ⟨by rw [← image_image, imD]; exact hf.1, hf.2.comp hκi (fun x hx => hκD x hx)⟩
  rw [enc_iff hb, ← image_image, ← image_image, im1, im2]
  exact (enc_iff hf).mp he



/-- Labelings as in the statement. -/
abbrev Lab := Fin 171 → Fin 16814

def fn (a : Lab) (x : ℕ) : ℕ := if h : x < 171 then (a ⟨x, h⟩).val else 0

lemma fn_val (a : Lab) (x : Fin 171) : fn a x.val = (a x).val := by
  have h : x.val < 171 := x.isLt
  simp only [fn, h, ↓reduceDIte, Fin.eta]

lemma enc_bij {f : ℕ → ℕ} (he : Enc f) : BijD f := by
  obtain ⟨m, hm⟩ := he
  exact hm.1

lemma mem_D_val (x : Fin 171) : x.val ∈ D := mem_range.mpr x.isLt

lemma lt_of_mem_D {x : ℕ} (hx : x ∈ D) : x < 171 := mem_range.mp hx

lemma lab_inj {a : Lab} (ha : Enc (fn a)) : Function.Injective a := by
  intro x x' h
  have hb := enc_bij ha
  apply Fin.ext
  apply hb.2 (mem_coe.mpr (mem_D_val x)) (mem_coe.mpr (mem_D_val x'))
  rw [fn_val, fn_val, h]

def lift (κ : Equiv.Perm (Fin 171)) (x : ℕ) : ℕ :=
  if h : x < 171 then (κ ⟨x, h⟩).val else x

lemma lift_val (κ : Equiv.Perm (Fin 171)) {x : ℕ} (h : x < 171) :
    lift κ x = (κ ⟨x, h⟩).val := by
  simp only [lift, h, ↓reduceDIte]

lemma fn_comp (a : Lab) (κ : Equiv.Perm (Fin 171)) : fn (a ∘ ⇑κ) = fn a ∘ lift κ := by
  funext x
  by_cases h : x < 171
  · rw [Function.comp_apply, lift_val κ h, fn_val]
    simp only [fn, h, ↓reduceDIte, Function.comp_apply]
  · simp only [fn, lift, Function.comp_apply, h, ↓reduceDIte]

lemma pop_inv (κ : Equiv.Perm (Fin 171))
    (hκ : ∀ x, RGTwo.code (κ x).val = RGTwo.code x.val)
    (a : Lab) (ha : Enc (fn a)) : Enc (fn (a ∘ ⇑κ)) := by
  rw [fn_comp]
  refine enc_comp (enc_bij ha) ha ?_ ?_ ?_
  · intro x hx
    rw [lift_val κ (lt_of_mem_D hx)]
    exact mem_D_val _
  · intro x hx x' hx' e
    rw [lift_val κ (lt_of_mem_D (mem_coe.mp hx)), lift_val κ (lt_of_mem_D (mem_coe.mp hx'))] at e
    exact congrArg Fin.val (κ.injective (Fin.ext e))
  · intro x hx
    rw [lift_val κ (lt_of_mem_D hx)]
    exact hκ ⟨x, lt_of_mem_D hx⟩

lemma lab_class {a : Lab} (he : Enc (fn a)) : ∃ s : ℕ → ℕ, (s = id ∨ s = swp) ∧
    ∀ x : Fin 171, ∃ y ∈ D, q y = (a x).val ∧ RGTwo.code y = s (RGTwo.code x.val) := by
  have hb := enc_bij he
  have ex : ∀ x : Fin 171, ∃ y ∈ D, q y = (a x).val := by
    intro x
    have hx : (a x).val ∈ D.image q := by
      rw [imageQ, ← hb.1, ← fn_val]
      exact mem_image_of_mem _ (mem_D_val x)
    obtain ⟨y, hy, e⟩ := mem_image.mp hx
    exact ⟨y, hy, e⟩
  rcases classMap hb he with h | h
  · refine ⟨id, Or.inl rfl, fun x => ?_⟩
    obtain ⟨y, hy, e⟩ := ex x
    exact ⟨y, hy, e, h x.val (mem_D_val x) y hy (by rw [e, fn_val])⟩
  · refine ⟨swp, Or.inr rfl, fun x => ?_⟩
    obtain ⟨y, hy, e⟩ := ex x
    exact ⟨y, hy, e, h x.val (mem_D_val x) y hy (by rw [e, fn_val])⟩

/-- Some mask of the pair of endpoints y, z has at most 80 columns. -/
def gd (y z : ℕ) : Bool :=
  decide ((decode (tag y ^^^ tag z)).card ≤ 80) ||
    decide ((decode ((tag y ^^^ tag z) ^^^ ker)).card ≤ 80)

def g3 (u v w : Fin 16814) : Prop :=
  ∃ y1 ∈ D, ∃ y2 ∈ D, ∃ y3 ∈ D, q y1 = u.val ∧ q y2 = v.val ∧ q y3 = w.val ∧
    gd y1 y2 = true ∧ gd y1 y3 = true

lemma pair_gd {f : ℕ → ℕ} {m : ℕ → Finset ℕ} (hm : EncM f m)
    (hcap : ∀ i ∈ range 175, (m i).card ≤ 80) {i x x' y y' : ℕ} (hi : i ∈ range 175)
    (hr : row i = {x, x'}) (hy : y ∈ D) (hy' : y' ∈ D) (e : q y = f x) (e' : q y' = f x')
    (hne : y ≠ y') : gd y y' = true := by
  obtain ⟨hs, hc⟩ := hm.2.1 i hi
  rw [hr, image_insert, image_singleton, ← e, ← e'] at hc
  have h2 := RGTwo.twoCosts hy hy' hne (mem_powerset.mp hs) hc
  have hcard := hcap i hi
  unfold gd
  rcases h2 with h2 | h2
  · rw [h2] at hcard
    simp [hcard]
  · rw [h2] at hcard
    simp [hcard]

lemma good_g3 {a : Lab} {m : ℕ → Finset ℕ} (hm : EncM (fn a) m)
    (hcap : ∀ i ∈ range 175, (m i).card ≤ 80) {c l l' : Fin 171} {i1 i2 : ℕ}
    (hi1 : i1 ∈ range 175) (hi2 : i2 ∈ range 175) (hr1 : row i1 = {c.val, l.val})
    (hr2 : row i2 = {c.val, l'.val}) (hcl : c ≠ l) (hcl' : c ≠ l') :
    g3 (a c) (a l) (a l') := by
  have hp : Enc (fn a) := ⟨m, hm⟩
  obtain ⟨s, -, hmap⟩ := lab_class hp
  have hinj := lab_inj hp
  obtain ⟨y1, h1, e1, -⟩ := hmap c
  obtain ⟨y2, h2, e2, -⟩ := hmap l
  obtain ⟨y3, h3, e3, -⟩ := hmap l'
  have n12 : y1 ≠ y2 := by
    rintro rfl
    exact hcl (hinj (Fin.ext (e1.symm.trans e2)))
  have n13 : y1 ≠ y3 := by
    rintro rfl
    exact hcl' (hinj (Fin.ext (e1.symm.trans e3)))
  refine ⟨y1, h1, y2, h2, y3, h3, e1, e2, e3, ?_, ?_⟩
  · exact pair_gd hm hcap hi1 hr1 h1 h2 (by rw [e1, fn_val]) (by rw [e2, fn_val]) n12
  · exact pair_gd hm hcap hi2 hr2 h1 h3 (by rw [e1, fn_val]) (by rw [e3, fn_val]) n13

def cls (k : ℕ) : Finset ℕ := D.filter fun y => RGTwo.code y = k
def nb (k y : ℕ) : Finset ℕ := (cls k).filter fun z => z ≠ y ∧ gd y z = true
def chs (k : ℕ) : Finset (Σ _ : ℕ, ℕ × ℕ) := (cls k).sigma fun y => (nb k y).offDiag

lemma card_chs (k : ℕ) :
    (chs k).card = ∑ y ∈ cls k, ((nb k y).card * (nb k y).card - (nb k y).card) := by
  rw [chs, card_sigma]
  exact sum_congr rfl (fun y _ => offDiag_card _)

open scoped Classical in
lemma countB {b : Lab} (hb : Enc (fn b)) (k : ℕ) (F : Finset (Fin 171))
    (hF : ∀ x ∈ F, RGTwo.code x.val = k) :
    ((trip F).filter fun z => g3 (b z.1) (b z.2.1) (b z.2.2)).card ≤
      max (chs k).card (chs (swp k)).card := by
  obtain ⟨s, hs, hmap⟩ := lab_class hb
  have hinj := lab_inj hb
  have hk : (chs (s k)).card ≤ max (chs k).card (chs (swp k)).card := by
    rcases hs with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  refine le_trans ?_ hk
  choose y hyD hyq hyc using hmap
  have yinj : ∀ u v : Fin 171, y u = y v → u = v := by
    intro u v h
    apply hinj
    apply Fin.ext
    rw [← hyq u, ← hyq v, h]
  refine card_le_card_of_injOn
    (fun z => (⟨y z.1, (y z.2.1, y z.2.2)⟩ : Σ _ : ℕ, ℕ × ℕ)) ?_ ?_
  · intro z hz
    obtain ⟨hz1, hg⟩ := mem_filter.mp hz
    obtain ⟨m1, m2, m3, n12, n13, n23⟩ := mem_trip.mp hz1
    obtain ⟨y1, h1, y2, h2, y3, h3, e1, e2, e3, g12, g13⟩ := hg
    have t1 : y z.1 = y1 := distinct (hyD _) h1 ((hyq _).trans e1.symm)
    have t2 : y z.2.1 = y2 := distinct (hyD _) h2 ((hyq _).trans e2.symm)
    have t3 : y z.2.2 = y3 := distinct (hyD _) h3 ((hyq _).trans e3.symm)
    have c1 : y z.1 ∈ cls (s k) := mem_filter.mpr ⟨hyD _, by rw [hyc, hF _ m1]⟩
    have c2 : y z.2.1 ∈ cls (s k) := mem_filter.mpr ⟨hyD _, by rw [hyc, hF _ m2]⟩
    have c3 : y z.2.2 ∈ cls (s k) := mem_filter.mpr ⟨hyD _, by rw [hyc, hF _ m3]⟩
    have g12' : gd (y z.1) (y z.2.1) = true := by rw [t1, t2]; exact g12
    have g13' : gd (y z.1) (y z.2.2) = true := by rw [t1, t3]; exact g13
    refine mem_sigma.mpr ⟨c1, mem_offDiag.mpr ⟨?_, ?_, ?_⟩⟩
    · exact mem_filter.mpr ⟨c2, fun h => n12 (yinj _ _ h).symm, g12'⟩
    · exact mem_filter.mpr ⟨c3, fun h => n13 (yinj _ _ h).symm, g13'⟩
    · exact fun h => n23 (yinj _ _ h)
  · intro z _ z' _ h
    obtain ⟨z1, z2, z3⟩ := z
    obtain ⟨w1, w2, w3⟩ := z'
    simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    rw [yinj _ _ h1, yinj _ _ h2, yinj _ _ h3]

end RG8
end
