import Conjectures.TriangleLogSaving.Jr13.G284Jr13Certificates
import Conjectures.TriangleLogSaving.Jr13.G277Jr13RecoveryCore

/- SPDX-License-Identifier: Apache-2.0
   Structural proofs adapted from the community JE09 Scene, Support, Separated,
   LightRecovery and PairRecovery modules, goldbach-proofs commit
   cf84d48d5d1f055a50680fc29f5047e97f87b230. Finite hypotheses refer to JR13. -/

namespace JR13
open Finset Puncture
open TLS09 (Pos link atRow pull_row link_inj link_spare spare_iff)
open scoped Classical
noncomputable section

def light (L : Layout) (m d : Pos → ℝ) :=
  (diff L d).filter fun x => ¬ Half L m {x}

lemma Scene.nn {L : Layout} {e : Pos} {m d : Pos → ℝ} (h : Scene L e m d) :
    ∀ z ∈ pts L, 0 ≤ m z := h.nonnegative

lemma Scene.incl {L : Layout} {e : Pos} {m d : Pos → ℝ} (h : Scene L e m d) :
    diff L d ⊆ live L m := h.support

lemma Scene.bal {L : Layout} {e : Pos} {m d : Pos → ℝ} (h : Scene L e m d) :
    ∀ a ∈ active L e d, Half L m (region L a) := h.balanced

abbrev full := @Scene.balanced_union

lemma mass_pos {L : Layout} {e : Pos} {m d : Pos → ℝ} (h : Scene L e m d) :
    0 < ∑ z ∈ pts L, m z := h.mass_pos

variable [TableGeometry]

lemma private_meet {x : ℕ} (hx : x ∈ D) (e : ℕ) :
    ∃ r ∈ C x, 5 ≤ r ∧ r ≠ e ∧
      ∃ s ∈ C x, 5 ≤ s ∧ s ≠ e ∧ ∀ y ∈ R r, y ∈ R s → y = x :=
  TableGeometry.private_pair x hx e
section
lemma act_in (L e d) : active L e d ⊆ readers L := (filter_subset ..).trans (erase_subset ..)
lemma pos_in (L m) : live L m ⊆ pts L := filter_subset _ _
lemma supp_in (L d) : diff L d ⊆ pts L := filter_subset _ _
lemma light_in (L m d) : light L m d ⊆ diff L d := filter_subset _ _
end

section
variable {L : Layout} {e : Pos} {m d : Pos → ℝ}
lemma nested (h : Scene L e m d) {A B : Finset Pos}
    (hab : A ⊆ B) (hb : B ⊆ pts L) (h1 : Half L m A) (h2 : Half L m B)
    {x : Pos} (hx : x ∈ live L m) (hx' : x ∈ B) : x ∈ A := by
  apply h.vanish hab hb _ hx hx'
  unfold Half at h1 h2
  linarith

lemma tied (h : Scene L e m d) {a : Pos}
    (hi : Half L m (region L a)) (hp : Half L m (region L (tag a))) :
    score L d (tag a) = score L d a := by
  have sub := parent_region L a
  have eq : (∑ x ∈ region L a,d x) = ∑ x ∈ region L (tag a),d x := by
    apply sum_subset sub
    intro x hx hn
    by_contra hh
    have hl := h.incl (mem_filter.mpr ⟨region_sub L _ hx,hh⟩)
    exact hn (nested h sub (region_sub L _) hi hp hl hx)
  rw [score,score,eq]

set_option maxRecDepth 4096 in
lemma restrict_sum {B C : Finset Pos} (hb : B ⊆ pts L) (hc : diff L d ⊆ C) :
    ∑ x ∈ B ∩ C, d x = ∑ x ∈ B, d x :=
  sum_subset inter_subset_left fun _ hx hout => by_contra fun hn =>
    hout (mem_inter.mpr ⟨hx,hc (mem_filter.mpr ⟨hb hx,hn⟩)⟩)

lemma one_nonzero {B : Finset Pos} (hb : B ⊆ pts L) (hc : (B ∩ diff L d).card = 1) :
    ∑ x ∈ B, d x ≠ 0 := by
  obtain ⟨x,hx⟩ := card_eq_one.mp hc
  have h : x ∈ diff L d := (mem_inter.mp (show x ∈ B ∩ diff L d by rw [hx];simp)).2
  rw [← restrict_sum hb (Subset.rfl : diff L d ⊆ diff L d),hx,sum_singleton]
  exact (mem_filter.mp h).2

lemma iso_bal (h : Scene L e m d) (hz : total L d = 0) {i} (hi : i ∈ readers L)
    (hne : i ≠ e) (hc : (region L i ∩ diff L d).card = 1) : Half L m (region L i) := by
  apply h.bal
  refine mem_filter.mpr ⟨mem_erase.mpr ⟨hne,hi⟩,?_⟩
  have hn := one_nonzero (region_sub L i) hc
  simp [score,hz,hn]

lemma bright_unique (h : Scene L e m d) {x y} (hx : x ∈ diff L d) (hy : y ∈ diff L d)
    (u : Half L m {x}) (v : Half L m {y}) : x = y := by
  by_contra ne
  have hx' : ({x} : Finset Pos) ⊆ pts L := singleton_subset_iff.mpr (supp_in L d hx)
  have hy' : ({y} : Finset Pos) ⊆ pts L := singleton_subset_iff.mpr (supp_in L d hy)
  have hc := h.size.trans (card_le_card (full h hx' hy' u v (by simpa using ne)))
  simp [card_pair ne] at hc

lemma light_size (h : Scene L e m d) (hd : 3 ≤ (diff L d).card) :
    1 < (light L m d).card := by
  have hsub : light L m d ⊆ diff L d := filter_subset _ _
  have one : (diff L d \ light L m d).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    obtain ⟨hy,hm⟩ := mem_sdiff.mp hy
    exact bright_unique h hx hy (by_contra fun e => hn (mem_filter.mpr ⟨hx,e⟩))
      (by_contra fun e => hm (mem_filter.mpr ⟨hy,e⟩))
  have := card_sdiff_add_card_eq_card hsub
  omega

lemma expose_light (h : Scene L e m d) (hz : total L d = 0)
    {B : Finset Pos} (hs : live L m ⊆ B) (x) (hx : x ∈ light L m d)
    (i) (hi : i ∈ readers L) (he : region L i ∩ B = {x}) : i = e := by
  by_contra ne
  obtain ⟨hx,hl⟩ := mem_filter.mp hx
  have hr : x ∈ region L i := (mem_inter.mp (show x ∈ region L i ∩ B by rw [he];simp)).1
  have hh : region L i ∩ diff L d = {x} := by
    apply Subset.antisymm
    · rw [← he]
      exact inter_subset_inter Subset.rfl (h.incl.trans hs)
    · exact singleton_subset_iff.mpr (mem_inter.mpr ⟨hr,hx⟩)
  have bal := iso_bal h hz hi ne (by rw [hh,card_singleton])
  have hsum : ∑ y ∈ region L i ∩ B,m y = ∑ y ∈ region L i,m y := by
    refine sum_subset inter_subset_left fun y hy hout =>
      le_antisymm (le_of_not_gt fun hpos => ?_) (h.nn y (region_sub L i hy))
    exact hout (mem_inter.mpr ⟨hy,hs (mem_filter.mpr ⟨region_sub L i hy,hpos⟩)⟩)
  unfold Half at bal
  rw [← hsum,he] at bal
  exact hl bal

lemma no_bright (h : Scene L e m d) (hz : total L d = 0) (hc : 1 < (light L m d).card)
    {i} (hi : i ∈ readers L) (hne : i ≠ e) (one : (region L i ∩ light L m d).card = 1)
    {y} (hy : y ∈ diff L d) (hy' : Half L m {y}) (out : y ∉ region L i) : False := by
  have eq : region L i ∩ diff L d = region L i ∩ light L m d := by
    refine Subset.antisymm ?_ (inter_subset_inter Subset.rfl (filter_subset ..))
    intro z hz
    obtain ⟨hr,hd⟩ := mem_inter.mp hz
    exact mem_inter.mpr ⟨hr,mem_filter.mpr ⟨hd,fun u => out ((bright_unique h hd hy u hy') ▸ hr)⟩⟩
  have hh := iso_bal h hz hi hne (by rw [eq,one])
  have sub := full h (region_sub L i) (singleton_subset_iff.mpr (supp_in L d hy)) hh hy' (by simpa using out)
  have inc : light L m d ⊆ region L i := by
    intro z hz
    obtain ⟨hd,hn⟩ := mem_filter.mp hz
    rcases mem_union.mp (sub (h.incl hd)) with hr|hr
    · exact hr
    · rw [mem_singleton.mp hr] at hn
      exact (hn hy').elim
  rw [inter_eq_right.mpr inc] at one
  omega
lemma restrict_bal (h : Scene L e m d) {B : Finset Pos} (hs : live L m ⊆ B)
    {i} (hi : Half L m (region L i)) : Half L m (region L i ∩ B) := by
  have eq : ∑ y ∈ region L i ∩ B,m y = ∑ y ∈ region L i,m y := by
    refine sum_subset inter_subset_left fun y hy hout =>
      le_antisymm (le_of_not_gt fun hpos => ?_) (h.nn y (region_sub L i hy))
    exact hout (mem_inter.mpr ⟨hy,hs (mem_filter.mpr ⟨region_sub L i hy,hpos⟩)⟩)
  rw [Half,eq];exact hi


lemma clip (h : Scene L e m d) {a : Pos} (ha : Half L m (region L a)) :
    Half L m (region L a ∩ live L m) :=
  restrict_bal h Subset.rfl ha

lemma clip_sub (L : Layout) (a : Pos) (m : Pos → ℝ) :
    region L a ∩ live L m ⊆ pts L := inter_subset_left.trans (region_sub L _)

lemma together (h : Scene L e m d) {a b : Pos} (ha : Half L m (region L a))
    (hb : Half L m (region L b)) {x : Pos} (hx : x ∈ live L m)
    (hx1 : x ∉ region L a) (hx2 : x ∉ region L b) : touch L a b := by
  intro hd
  exact (mem_union.mp (full h (region_sub L a) (region_sub L b) ha hb hd hx)).elim hx1 hx2

lemma difference_ne {L : Layout} {d : Pos → ℝ} (hz : total L d = 0)
    (hd : (diff L d).Nonempty) : 2 ≤ (diff L d).card := by
  have hp := card_pos.mpr hd
  have hn : (diff L d).card ≠ 1 := by
    intro one
    exact one_nonzero (Subset.rfl : pts L ⊆ pts L)
      (by rw [inter_eq_right.mpr (supp_in L d),one]) hz
  omega
end

section
variable {L : Layout} {e a b x y z : Pos} {m d : Pos → ℝ} {i r s : ℕ}

lemma outside (h : r ≠ atRow i e) : link i r ≠ e := by
  intro he
  exact h ((pull_row i r).symm.trans (congrArg (atRow i) he))

lemma restricted_col (hx : x ∈ pts L) : a ∈ column x ↔ x ∈ region L a :=
  ⟨fun h => region_mem.mpr ⟨hx,h⟩,fun h => (region_mem.mp h).2⟩

lemma private_at (ha : 5 ≤ a.2) (hx : x ∈ region L a) : a.1 = x.1 :=
  ((spare_iff ha).mp (locate hx).1).1

lemma other_private (hx : x ∈ pts L) (hz : z ≠ x) (e : Pos) :
    ∃ a ∈ column x, a ≠ e ∧ 5 ≤ a.2 ∧ z ∉ region L a := by
  obtain ⟨r,hr,h5,he,t,ht,h5',he',hinter⟩ := private_meet (pt_mem hx) (atRow x.1 e)
  by_cases h : z ∈ region L (link x.1 r)
  · refine ⟨link x.1 t,mem_image_of_mem _ ht,outside he',by rw [link_spare h5']; exact h5',?_⟩
    intro h'
    obtain ⟨eq,hm⟩ := private_region h5 h
    exact hz (Prod.ext eq (hinter _ hm (private_region h5' h').2))
  · exact ⟨link x.1 r,mem_image_of_mem _ hr,outside he,by rw [link_spare h5]; exact h5,h⟩

def slice (i : ℕ) (A : Finset Pos) := D.filter (fun x => (i,x) ∈ A)

lemma slice_mem {A : Finset Pos} (hA : A ⊆ pts L) {u : ℕ} :
    u ∈ slice i A ↔ (i,u) ∈ A := by
  rw [slice,mem_filter]
  exact ⟨And.right,fun h => ⟨pt_mem (hA h),h⟩⟩

lemma sliced_inter {A : Finset Pos} (hA : A ⊆ pts L) (hr : r ∈ I)
    (h : ∀ z ∈ region L (link i r) ∩ A, z.1 = i) :
    region L (link i r) ∩ A = (R r ∩ slice i A).image (fun x => (i,x)) := by
  ext z
  constructor
  · intro hz
    have ee : (i,z.2) = z := Prod.ext (h z hz).symm rfl
    obtain ⟨hz1,hz2⟩ := mem_inter.mp hz
    rw [← ee] at hz1 hz2
    exact mem_image.mpr ⟨z.2,mem_inter.mpr ⟨(here (hA hz2) hr).mp hz1,
      (slice_mem hA).mpr hz2⟩,ee⟩
  · intro hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨hu1,hu2⟩ := mem_inter.mp hu
    have hm := (slice_mem hA).mp hu2
    exact mem_inter.mpr ⟨(here (hA hm) hr).mpr hu1,hm⟩

lemma sliced_one {A : Finset Pos} (hA : A ⊆ pts L) (hr : r ∈ I)
    (h : ∀ z ∈ region L (link i r) ∩ A, z.1 = i)
    (hu : (R r ∩ slice i A).card = 1) :
    link i r ∈ readers L ∧ (region L (link i r) ∩ A).card = 1 := by
  have he : (region L (link i r) ∩ A).card = 1 := by
    rw [sliced_inter hA hr h,card_image_of_injOn]
    · exact hu
    · exact fun _ _ _ _ he => congrArg Prod.snd he
  have hp := card_pos.mp (show 0 < (region L (link i r) ∩ A).card by omega)
  obtain ⟨z,hz⟩ := hp
  exact ⟨col_in (hA (mem_inter.mp hz).2) (region_mem.mp (mem_inter.mp hz).1).2,he⟩

lemma projected_live (hs : live L m ⊆ region L (tag a) ∪ region L (tag b)) (i : ℕ) :
    slice i (live L m) ⊆ R (atRow i (tag a)) ∪ R (atRow i (tag b)) := by
  intro u hu
  have hp := hs ((slice_mem (pos_in L m)).mp hu)
  exact mem_union.mpr ((mem_union.mp hp).imp projection projection)

lemma vacancy_zero (h : Scene L e m d) {a : Pos} (ha : a ∈ readers L)
    (he : a ≠ e) (hn : ∀ z ∈ region L a, z ∉ live L m) : total L d = 0 := by
  have hd : (∑ z ∈ region L a, d z) = 0 := by
    refine sum_eq_zero fun z hz => by_contra fun hn' => ?_
    exact hn _ hz (h.incl (mem_filter.mpr ⟨region_sub L _ hz,hn'⟩))
  have hm : (∑ z ∈ region L a, m z) = 0 := by
    refine sum_eq_zero fun z hz => le_antisymm ?_ (h.nn z (region_sub L _ hz))
    exact le_of_not_gt fun hu => hn _ hz (mem_filter.mpr ⟨region_sub _ _ hz,hu⟩)
  by_contra hne
  have hc := h.bal a (mem_filter.mpr ⟨mem_erase.mpr ⟨he,ha⟩,by simp [score,hd,hne]⟩)
  rw [Half,hm] at hc
  have hp : 0 < total L m := mass_pos h
  linarith only [hp,hc]

lemma solitary (h : Scene L e m d) (hz : total L d = 0) (hd : diff L d = {x,y})
    (ha : a ∈ column x) (he : a ≠ e) (hn : a ∉ column y) : Half L m (region L a) := by
  have hx := supp_in L d (show x ∈ diff L d by simp [hd])
  apply iso_bal h hz (col_in hx ha) he
  have hm := (restricted_col hx).mp ha
  have ho : y ∉ region L a := fun h' => hn (region_mem.mp h').2
  rw [hd,show region L a ∩ {x,y} = {x} from by
    ext z; simp only [mem_inter,mem_insert,mem_singleton]; grind,card_singleton]

lemma find_third (h : Scene L e m d) (x y : Pos) :
    ∃ z ∈ live L m, z ≠ x ∧ z ≠ y := by
  by_contra! hn
  have sub : live L m ⊆ ({x,y} : Finset Pos) := by
    intro z hz
    rw [mem_insert,mem_singleton]
    exact or_iff_not_imp_left.mpr (hn z hz)
  have hc := h.size.trans ((card_le_card sub).trans (card_insert_le ..))
  rw [card_singleton] at hc
  omega
end

section
variable {L : Layout} {x y z e a b c : Pos} {m d : Pos → ℝ}

lemma different_tiles (h : Scene L e m d) (hz : total L d = 0)
    (hd : diff L d = {x,y}) (hne : x.1 ≠ y.1) : False := by
  obtain ⟨z,hl,hzx,hzy⟩ := find_third h x y
  have hx := supp_in L d (show x ∈ diff L d by simp [hd])
  have hy := supp_in L d (show y ∈ diff L d by simp [hd])
  obtain ⟨a,ha,he,h5,hza⟩ := other_private hx hzx e
  obtain ⟨b,hb,hf,h6,hzb⟩ := other_private hy hzy e
  have ex := private_at h5 ((restricted_col hx).mp ha)
  have ey := private_at h6 ((restricted_col hy).mp hb)
  have hu := solitary h hz hd ha he
    (fun ht => hne (ex.symm.trans (private_at h5 ((restricted_col hy).mp ht))))
  rw [pair_comm] at hd
  have hv := solitary h hz hd hb hf
    (fun ht => hne ((private_at h6 ((restricted_col hx).mp ht)).symm.trans ey))
  obtain ⟨t,ht,ht'⟩ := touch_witness (together h hu hv hl hza hzb)
  exact hne (ex.symm.trans ((private_at h5 ht).trans ((private_at h6 ht').symm.trans ey)))

lemma free_labels (hx : x ∈ pts L) (hz : z ∈ pts L) (hne : z ≠ x) :
    ∃ p ∈ labels x, p ∉ labels z ∧ ∃ q ∈ labels x, q ∉ labels z ∧ p ≠ q := by
  have hc : (labels x ∩ labels z).card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    exact one_common hx hz hne.symm (mem_inter.mp hp).1 (mem_inter.mp hp).2
      (mem_inter.mp hq).1 (mem_inter.mp hq).2
  have h := card_sdiff_add_card_inter (labels x) (labels z)
  rw [label_count hx] at h
  obtain ⟨p,q,hp,hq,hn⟩ := one_lt_card_iff.mp
    (show 1 < (labels x \ labels z).card by omega)
  exact ⟨p,(mem_sdiff.mp hp).1,(mem_sdiff.mp hp).2,
    q,(mem_sdiff.mp hq).1,(mem_sdiff.mp hq).2,hn⟩

def lost (x e : Pos) := e ∈ labels x ∧ ∀ a ∈ column x, tag a = e → a = e

lemma usable (hx : x ∈ pts L) (hz : z ∈ pts L) (hne : z ≠ x) (he : ¬ lost x e) :
    ∃ a ∈ column x, a ≠ e ∧ z ∉ region L a ∧
      ∃ b ∈ column x, b ≠ e ∧ z ∉ region L b ∧ tag a ≠ tag b := by
  obtain ⟨p,hp,hp',q,hq,hq',hn⟩ := free_labels hx hz hne
  have choose (r : Pos) (hr : r ∈ labels x) (hr' : r ∉ labels z) :
      ∃ t ∈ column x, t ≠ e ∧ z ∉ region L t ∧ tag t = r := by
    obtain ⟨t,ht,hne',ht'⟩ : ∃ t ∈ column x, t ≠ e ∧ tag t = r := by
      by_cases h : r = e
      · subst r
        have hh : ¬ ∀ a ∈ column x, tag a = e → a = e := fun h' => he ⟨hr,h'⟩
        push Not at hh
        obtain ⟨t,ht,htag,ht'⟩ := hh
        exact ⟨t,ht,ht',htag⟩
      · exact ⟨r,label_col hr,h,label_eq hr⟩
    refine ⟨t,ht,hne',fun h => hr' ?_,ht'⟩
    rw [← ht']
    exact label_mem hz (region_mem.mp h).2
  obtain ⟨a,ha,he1,ha',hta⟩ := choose p hp hp'
  obtain ⟨b,hb,he2,hb',htb⟩ := choose q hq hq'
  exact ⟨a,ha,he1,ha',b,hb,he2,hb',by rwa [hta,htb]⟩

lemma small_cut (hx : x ∈ pts L) (hz : z ∈ pts L) (hne : z ≠ x) (he : lost x e) :
    ∃ a ∈ column x, a ≠ e ∧ z ∉ region L a ∧ (region L a).card ≤ 2 := by
  obtain ⟨p,hp,hp',q,hq,hq',hn⟩ := free_labels hx hz hne
  obtain ⟨r,hr,hr',hneq⟩ : ∃ r ∈ labels x, r ∉ labels z ∧ r ≠ e := by
    by_cases h : p = e
    · exact ⟨q,hq,hq',h ▸ hn.symm⟩
    · exact ⟨p,hp,hp',h⟩
  obtain ⟨a,ha,htag,_,hc⟩ := child_small hx he.1 he.2 hr hneq
  refine ⟨a,ha,fun h => hneq ?_,fun h => hr' ?_,hc⟩
  · exact htag.symm.trans ((congrArg tag h).trans (label_eq he.1))
  · rw [← htag]
    exact label_mem hz (region_mem.mp h).2

lemma labels_apart (hx : x ∈ pts L) (hy : y ∈ pts L) (hs : Disjoint (labels x) (labels y))
    (ha : a ∈ column x) (hb : b ∈ column y) : tag a ≠ tag b :=
  fun h => disjoint_left.mp hs (label_mem hx ha) (h.symm ▸ label_mem hy hb)

lemma column_miss (hx : x ∈ pts L) (hy : y ∈ pts L) (hs : Disjoint (labels x) (labels y))
    (ha : a ∈ column x) : a ∉ column y := fun h => labels_apart hx hy hs ha h rfl

lemma meet_from_support (h : Scene L e m d) (hz : total L d = 0) (hd : diff L d = {x,y})
    (hs : Disjoint (labels x) (labels y)) (hl : z ∈ live L m)
    (ha : a ∈ column x) (he : a ≠ e) (ho : z ∉ region L a)
    (hb : b ∈ column y) (hf : b ≠ e) (ho' : z ∉ region L b) : touch L a b := by
  have hx := supp_in L d (show x ∈ diff L d by simp [hd])
  have hy := supp_in L d (show y ∈ diff L d by simp [hd])
  have h1 := solitary h hz hd ha he (column_miss hx hy hs ha)
  rw [pair_comm] at hd
  exact together h h1 (solitary h hz hd hb hf (column_miss hy hx hs.symm hb)) hl ho ho'

lemma lost_case (h : Scene L e m d) (hz : total L d = 0) (hd : diff L d = {x,y})
    (hs : Disjoint (labels x) (labels y)) (hl : z ∈ live L m) (hx' : z ≠ x) (hy' : z ≠ y)
    (he : lost x e) : False := by
  have hx := supp_in L d (show x ∈ diff L d by simp [hd])
  have hy := supp_in L d (show y ∈ diff L d by simp [hd])
  have hfree : ¬lost y e := fun hu => disjoint_left.mp hs he.1 hu.1
  obtain ⟨a,ha,he1,ho,hc⟩ := small_cut hx (pos_in L m hl) hx' he
  obtain ⟨b,hb,he2,hp,c,ht,he3,hq,hne⟩ := usable hy (pos_in L m hl) hy' hfree
  have pair {w : Pos} := meet_from_support (b := w) h hz hd hs hl ha he1 ho
  obtain ⟨u,hu,hu'⟩ := touch_witness (pair hb he2 hp)
  obtain ⟨v,hv,hv'⟩ := touch_witness (pair ht he3 hq)
  have heq : u = v := by
    have hcard : ((region L a).erase x).card ≤ 1 := by
      rw [card_erase_of_mem ((restricted_col hx).mp ha)]
      omega
    apply card_le_one.mp hcard
    · refine mem_erase.mpr ⟨?_,hu⟩
      rintro rfl
      exact column_miss hy hx hs.symm hb (region_mem.mp hu').2
    · refine mem_erase.mpr ⟨?_,hv⟩
      rintro rfl
      exact column_miss hy hx hs.symm ht (region_mem.mp hv').2
  subst v
  have hne' : u ≠ y := fun hh => column_miss hx hy hs ha (hh ▸ (region_mem.mp hu).2)
  have hu0 := region_sub _ _ hu
  exact hne (one_common hu0 hy hne'
    (label_mem hu0 (region_mem.mp hu').2) (label_mem hy hb)
    (label_mem hu0 (region_mem.mp hv').2) (label_mem hy ht))

lemma no_shared_label (h : Scene L e m d) (hz : total L d = 0) (hd : diff L d = {x,y})
    (hs : Disjoint (labels x) (labels y)) : False := by
  obtain ⟨z,hl,hx',hy'⟩ := find_third h x y
  by_cases hlx : lost x e
  · exact lost_case h hz hd hs hl hx' hy' hlx
  by_cases hly : lost y e
  · rw [pair_comm] at hd
    exact lost_case h hz hd hs.symm hl hy' hx' hly
  have hx := supp_in L d (show x ∈ diff L d by simp [hd])
  have hy := supp_in L d (show y ∈ diff L d by simp [hd])
  obtain ⟨a,ha,he1,ho,b,hb,he2,hp,hab⟩ := usable hx (pos_in L m hl) hx' hlx
  obtain ⟨c,hc,he3,hq,t,ht,he4,hr,hct⟩ := usable hy (pos_in L m hl) hy' hly
  have pair {p q : Pos} := meet_from_support (a := p) (b := q) h hz hd hs hl
  exact no_clique (col_in hx ha) (col_in hx hb) (col_in hy hc) (col_in hy ht)
    (touch_of_mem ((restricted_col hx).mp ha) ((restricted_col hx).mp hb))
    (pair ha he1 ho hc he3 hq) (pair ha he1 ho ht he4 hr)
    (pair hb he2 hp hc he3 hq) (pair hb he2 hp ht he4 hr)
    (touch_of_mem ((restricted_col hy).mp hc) ((restricted_col hy).mp ht))
    hab (labels_apart hx hy hs ha hc) (labels_apart hx hy hs ha ht)
    (labels_apart hx hy hs hb hc) (labels_apart hx hy hs hb ht) hct
end
variable [DisjointCertificates]

abbrev vacancy := @DisjointCertificates.empty_reader
abbrev clash := @DisjointCertificates.boxed
abbrev pair_support := @DisjointCertificates.pair
section
variable {L : Layout} {e a b x y : Pos} {m d : Pos → ℝ}

lemma vacant (h : Scene L e m d) (ha : a ∈ readers L) (hb : b ∈ readers L)
    (hs : live L m ⊆ region L (tag a) ∪ region L (tag b)) : total L d = 0 := by
  obtain ⟨r,h5,hr,he,hd⟩ := vacancy (tag_projection ha 0) (tag_projection hb 0) (atRow 0 e)
  have hreader : link 0 r ∈ readers L :=
    link_mem_readers L.pos (hr.trans (by decide : 140 < 1133)) (.inl (hr.trans (by decide : 140 < 1124)))
  apply h.vacancy_zero (mem_erase.mpr ⟨outside he,hreader⟩)
  apply disjoint_left.mpr
  intro z hz hl
  obtain ⟨he',hm⟩ := private_region h5 hz
  have hc : z.2 ∈ slice 0 (live L m) := (slice_mem (pos_in L m)).mpr (by rwa [← he'])
  exact disjoint_left.mp hd hm (projected_live hs 0 hc)

lemma light_clash (h : Scene L e m d) (hz : total L d = 0)
    (hd : 3 ≤ (diff L d).card) (ha : a ∈ readers L) (hb : b ∈ readers L)
    (hne : a ≠ e) (hne' : b ≠ e)
    (one : (region L a ∩ light L m d).card = 1)
    (one' : (region L b ∩ light L m d).card = 1)
    (bad : Disjoint (region L a ∩ live L m) (region L b ∩ live L m)) : False := by
  classical
  have hc := light_size h hd
  have eq : diff L d = light L m d := by
    apply Subset.antisymm _ (light_in L m d)
    intro z hz'
    refine mem_filter.mpr ⟨hz',fun hu => ?_⟩
    by_cases he : z ∈ region L a
    · exact no_bright h hz hc hb hne' one' hz' hu (fun he' =>
        disjoint_left.mp bad (mem_inter.mpr ⟨he,h.incl hz'⟩) (mem_inter.mpr ⟨he',h.incl hz'⟩))
    · exact no_bright h hz hc ha hne one hz' hu he
  rw [← eq] at one one'
  have sub := full h (clip_sub L a m) (clip_sub L b m)
    (clip h (iso_bal h hz ha hne one)) (clip h (iso_bal h hz hb hne' one')) bad
  have cover : diff L d ⊆ (region L a ∩ diff L d) ∪ (region L b ∩ diff L d) := by
    intro z h'
    rcases mem_union.mp (sub (h.incl h')) with hu|hu
    · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hu).1,h'⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp hu).1,h'⟩)
  have := hd.trans ((card_le_card cover).trans (card_union_le ..))
  omega

lemma few_in_block (h : Scene L e m d) (hz : total L d = 0) (hd : 3 ≤ (diff L d).card)
    (ha : a ∈ readers L) (hb : b ∈ readers L)
    (hs : live L m ⊆ region L (tag a) ∪ region L (tag b)) (i : ℕ) :
    (slice i (light L m d)).card ≤ 1 := by
  by_contra! hc
  let B := R (atRow i (tag a)) ∪ R (atRow i (tag b))
  let A := slice i (light L m d)
  have sub := projected_live hs i
  have inner := (light_in L m d).trans (supp_in L d)
  have inc : A ⊆ slice i (live L m) :=
    fun _ hx => (slice_mem (pos_in L m)).mpr
      (h.incl (light_in L m d ((slice_mem inner).mp hx)))
  have exposed (x : ℕ) (hx : x ∈ A) (r : ℕ) (hr : r ∈ priv) (he : R r ∩ B = {x}) :
      r = atRow i e := by
    obtain ⟨hk,h5⟩ := private_iff.mp hr
    have hx' := (slice_mem inner).mp hx
    have hm : x ∈ R r := (mem_inter.mp (show x ∈ R r ∩ B by rw [he]; simp)).1
    have eq : R r ∩ slice i (live L m) = {x} :=
      Subset.antisymm (he ▸ inter_subset_inter Subset.rfl sub)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hm,inc hx⟩))
    have hh : region L (link i r) ∩ live L m = {(i,x)} := by
      rw [sliced_inter (pos_in L m) hk
        (fun _ hu => (private_region h5 (mem_inter.mp hu).1).1),eq,image_singleton]
    have hv := col_in (inner hx') (mem_image_of_mem (link i) (row_col hk hm).2)
    have he' := expose_light h hz Subset.rfl _ hx' _ hv hh
    rw [← he',pull_row]
  obtain ⟨r,hr,he,s,ht,he',h1,h2,h3⟩ :=
    clash (tag_projection ha i) (tag_projection hb i) (inc.trans sub) hc (atRow i e) exposed
  obtain ⟨hr',hr5⟩ := private_iff.mp hr
  obtain ⟨ht',ht5⟩ := private_iff.mp ht
  obtain ⟨hu,hv⟩ := sliced_one inner hr'
    (fun _ hh => (private_region hr5 (mem_inter.mp hh).1).1) h1
  obtain ⟨hu',hv'⟩ := sliced_one inner ht'
    (fun _ hh => (private_region ht5 (mem_inter.mp hh).1).1) h2
  refine light_clash h hz hd hu hu' (outside he) (outside he') hv hv' (disjoint_left.mpr ?_)
  intro z hz1 hz2
  obtain ⟨hrz,hl⟩ := mem_inter.mp hz1
  obtain ⟨heq,hrm⟩ := private_region hr5 hrz
  have hm : z.2 ∈ slice i (live L m) := (slice_mem (pos_in L m)).mpr (by rwa [← heq])
  exact disjoint_left.mp h3 (mem_inter.mpr ⟨hrm,sub hm⟩)
    (mem_inter.mpr ⟨(private_region ht5 (mem_inter.mp hz2).1).2,sub hm⟩)

lemma no_many (h : Scene L e m d) (hz : total L d = 0) (hd : 3 ≤ (diff L d).card)
    (ha : a ∈ readers L) (hb : b ∈ readers L)
    (hs : live L m ⊆ region L (tag a) ∪ region L (tag b)) : False := by
  have one := few_in_block h hz hd ha hb hs
  have sub := (light_in L m d).trans (supp_in L d)
  have eq {u v : Pos} (hu : u ∈ light L m d) (hv : v ∈ light L m d)
      (he : u.1 = v.1) : u = v := by
    apply Prod.ext he
    apply card_le_one.mp (one u.1)
    · exact (slice_mem sub).mpr hu
    · exact (slice_mem sub).mpr (by rwa [he])
  obtain ⟨x,y,hx,hy,hne⟩ := one_lt_card_iff.mp (light_size h hd)
  have separate {u v : Pos} (hu : u ∈ light L m d) (hn : v ≠ u) :
      ∃ r ∈ readers L, r ≠ e ∧ 5 ≤ r.2 ∧ r.1 = u.1 ∧
        (region L r ∩ light L m d).card = 1 := by
    obtain ⟨r,hr,he,h5,_⟩ := other_private (sub hu) hn e
    have hm := (restricted_col (sub hu)).mp hr
    have heq := private_at h5 hm
    refine ⟨r,col_in (sub hu) hr,he,h5,heq,card_eq_one.mpr ⟨u,?_⟩⟩
    apply Subset.antisymm _ (singleton_subset_iff.mpr (mem_inter.mpr ⟨hm,hu⟩))
    intro z hz'
    obtain ⟨hrz,hz'⟩ := mem_inter.mp hz'
    exact mem_singleton.mpr (eq hz' hu ((private_at h5 hrz).symm.trans heq))
  obtain ⟨r,hr,he,h5,hx',hc⟩ := separate hx hne.symm
  obtain ⟨s,ht,hf,h6,hy',hc'⟩ := separate hy hne
  refine light_clash h hz hd hr ht he hf hc hc' (disjoint_left.mpr ?_)
  intro z h1 h2
  have ex := private_at h5 (mem_inter.mp h1).1
  have ey := private_at h6 (mem_inter.mp h2).1
  exact hne (eq hx hy (hx'.symm.trans (ex.trans (ey.symm.trans hy'))))
end

section
variable {L : Layout} {e : Pos} {m d : Pos → ℝ}
variable {i x y : ℕ}

lemma same_tile_pair (h : Scene L e m d) (hz : total L d = 0)
    (hd : diff L d = {(i,x),(i,y)})
    (pc : PairCert x y (atRow i e)) : False := by
  have loc : slice i (diff L d) = {x,y} := by
    ext z
    rw [slice_mem (supp_in L d),hd]
    simp
  have hs (r) (hr : Single x y (atRow i e) r) : Half L m (region L (link i r)) := by
    have h1 (z) (h : z ∈ region L (link i r) ∩ diff L d) : z.1 = i := by
      have := (mem_inter.mp h).2
      rw [hd,mem_insert,mem_singleton] at this
      rcases this with rfl|rfl <;> rfl
    obtain ⟨hv,hc⟩ := sliced_one (supp_in L d) hr.1 h1 (by rw [loc]; exact hr.2.2)
    exact iso_bal h hz hv (outside hr.2.1) hc
  obtain ⟨r,hr,h5,t,ht,h5',hdj⟩ := pc.localize
  have hgi : Disjoint (region L (link i r)) (region L (link i t)) :=
    disjoint_left.mpr fun _ ha hb =>
      disjoint_left.mp hdj (private_region h5 ha).2 (private_region h5' hb).2
  have hall := full h (region_sub L _) (region_sub L _) (hs r hr) (hs t ht) hgi
  have here_all (z : Pos) (hl : z ∈ live L m) : (i,z.2) = z := by
    refine Prod.ext ?_ rfl
    rcases mem_union.mp (hall hl) with h'|h'
    · exact (private_region h5 h').1.symm
    · exact (private_region h5' h').1.symm
  have row {z : Pos} (hl : z ∈ live L m) {u : ℕ} (hu : u ∈ I) :
      z ∈ region L (link i u) ↔ z.2 ∈ R u := by
    have hh := here (show (i,z.2) ∈ pts L by rw [here_all z hl]; exact pos_in L m hl) hu
    rw [here_all z hl] at hh
    exact hh
  obtain ⟨z,hl,hx',hy'⟩ := find_third h (i,x) (i,y)
  have fit (u) (hu : Single x y (atRow i e) u) (v) (hv : Single x y (atRow i e) v) :
      fits z.2 (R u) (R v) := by
    have hm := clip h (hs u hu)
    have hn := clip h (hs v hv)
    have h1 (w) (hw : w ∈ region L (link i u) ∩ live L m) : w.2 ∈ R u :=
      (row (mem_inter.mp hw).2 hu.1).mp (mem_inter.mp hw).1
    have h2 (w) (hw : w ∈ region L (link i v) ∩ live L m) : w.2 ∈ R v :=
      (row (mem_inter.mp hw).2 hv.1).mp (mem_inter.mp hw).1
    constructor
    · intro hd'
      have ho := disjoint_left.mpr fun w hw hw' =>
        disjoint_left.mp hd' (h1 w hw) (h2 w hw')
      rcases mem_union.mp (full h (clip_sub ..) (clip_sub ..) hm hn ho hl) with hu'|hv'
      · exact mem_union_left _ (h1 z hu')
      · exact mem_union_right _ (h2 z hv')
    · intro hsub
      by_cases hz' : z.2 ∈ R v
      · right
        have sub : region L (link i u) ∩ live L m ⊆ region L (link i v) ∩ live L m := by
          intro w hw
          have h' := (mem_inter.mp hw).2
          exact mem_inter.mpr ⟨(row h' hv.1).mpr (hsub (h1 w hw)),h'⟩
        exact h1 z (nested h sub (clip_sub ..) hm hn hl
          (mem_inter.mpr ⟨(row hl hv.1).mpr hz',hl⟩))
      · exact .inl hz'
  have hz' := pc.restrict z.2 (pt_mem (pos_in L m hl)) fit
  rw [mem_insert,mem_singleton] at hz'
  rcases hz' with ex|ey
  · exact hx' ((here_all z hl).symm.trans (Prod.ext rfl ex))
  · exact hy' ((here_all z hl).symm.trans (Prod.ext rfl ey))

lemma no_two (h : Scene L e m d) (hz : total L d = 0) (hd : (diff L d).card = 2) : False := by
  obtain ⟨⟨i,x⟩,⟨j,y⟩,hne,hd'⟩ := card_eq_two.mp hd
  by_cases eq : i = j
  · subst j
    by_cases hs : Disjoint (labels (i,x)) (labels (i,y))
    · exact no_shared_label h hz hd' hs
    obtain ⟨a,hx',hy'⟩ := not_disjoint_iff.mp hs
    have hx := supp_in L d (show (i,x) ∈ diff L d by simp [hd'])
    have hy := supp_in L d (show (i,y) ∈ diff L d by simp [hd'])
    have ha : atRow i a ∈ parents x := (at_label hx').1
    have hb : atRow i a ∈ parents y := (at_label hy').1
    have hn : x ≠ y := fun he => hne (Prod.ext rfl he)
    have hr := (col_row (pt_mem hx) (mem_filter.mp ha).1).2
    have ht := (col_row (pt_mem hy) (mem_filter.mp hb).1).2
    exact same_tile_pair h hz hd' (pair_support (mem_filter.mp ha).2 hr ht hn _)
  · exact different_tiles h hz hd' eq
end

section
theorem recover_disjoint {L : Layout} {e a b : Pos} {m d : Pos → ℝ}
    (h : Scene L e m d) (ha : a ∈ active L e d) (hb : b ∈ active L e d)
    (hd : Disjoint (region L a) (region L b)) : ∀ z ∈ points L, d z = 0 := by
  have support : live L m ⊆ region L (tag a) ∪ region L (tag b) :=
    (full h (region_sub L a) (region_sub L b) (h.bal a ha) (h.bal b hb) hd).trans
      (union_subset_union (parent_region L a) (parent_region L b))
  have ha' := act_in L e d ha
  have hb' := act_in L e d hb
  have hz := vacant h ha' hb' support
  intro z hZ
  by_contra hn
  have hc := difference_ne hz ⟨z,mem_filter.mpr ⟨hZ,hn⟩⟩
  rcases hc.eq_or_lt with he|he
  · exact no_two h hz he.symm
  · exact no_many h hz he ha' hb' support
end

end
end JR13
