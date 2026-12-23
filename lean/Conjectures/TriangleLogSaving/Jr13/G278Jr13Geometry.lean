import Conjectures.TriangleLogSaving.Jr13.G277Jr13Chain
import Conjectures.TriangleLogSaving.Je09.Incidence

/- The reader-label arguments below adapt JE09 Chain and Incidence,
   goldbach-proofs commit cf84d48d5d1f055a50680fc29f5047e97f87b230. -/

namespace JR13

open Finset
open TLS09 (Pos link atRow pull_row link_inj link_spare spare_iff)

abbrev pts := points
def D : Finset ℕ := range 1129
def I : Finset ℕ := range 1133
abbrev R := row
abbrev C := localReaders
abbrev par := parent
def parents (x : ℕ) : Finset ℕ := (C x).filter fun r => r < 140
def tag (a : Pos) : Pos := link a.1 (par a.2)
def color (a : Pos) := TLS09.shade a.2
def labels (x : Pos) : Finset Pos := (parents x.2).image (link x.1)
abbrev near := TLS09.near
abbrev no_four := TLS09.no_four

class TableGeometry : Prop where
  parent_inter : ∀ x ∈ D, ∀ p ∈ parents x, ∀ q ∈ parents x, p ≠ q →
    ∀ y ∈ R p, y ∈ R q → y = x
  child_unique : ∀ x ∈ D, ∀ r ∈ C x, ∀ s ∈ C x,
    140 ≤ r → 140 ≤ s → par r = par s → r = s
  parent_colors : ∀ x ∈ D, ∀ p ∈ parents x, ∀ q ∈ parents x, p ≠ q →
    near (TLS09.shade p) (TLS09.shade q)
  small_child : ∀ x ∈ D, ∀ p ∈ parents x,
    (∀ r ∈ C x, par r = p → r = p) →
    ∀ q ∈ parents x, q ≠ p → ∃ r ∈ C x, par r = q ∧ 140 ≤ r ∧ (R r).card ≤ 2
  private_pair : ∀ x ∈ D, ∀ e : ℕ,
    ∃ r ∈ C x, 5 ≤ r ∧ r ≠ e ∧
      ∃ s ∈ C x, 5 ≤ s ∧ s ≠ e ∧ ∀ y ∈ R r, y ∈ R s → y = x

variable {L : Layout} {i r p : ℕ} {a b x y : Pos}

lemma pt_block (hx : x ∈ pts L) : x.1 < L.K := (point_iff.mp hx).1

lemma pt_mem (hx : x ∈ pts L) : x.2 ∈ D := by
  apply mem_range.mpr
  rcases (point_iff.mp hx).2 with h | ⟨_,h⟩ | ⟨_,h⟩
  · omega
  · have := (mem_tilePoints h).2
    omega
  · omega

lemma main_pt (hi : i < L.K) {x : ℕ} (hx : x < 1120) : (i,x) ∈ pts L :=
  point_iff.mpr ⟨hi,.inl hx⟩

lemma region_mem : x ∈ region L a ↔ x ∈ pts L ∧ a ∈ column x := mem_filter
lemma region_sub (L : Layout) (a : Pos) : region L a ⊆ pts L := filter_subset _ _
lemma col_in (hx : x ∈ pts L) (ha : a ∈ column x) : a ∈ readers L := column_subset_readers hx ha
lemma here {x : ℕ} (hx : (i,x) ∈ pts L) (hr : r ∈ I) :
    (i,x) ∈ region L (link i r) ↔ x ∈ R r := region_at hx (mem_range.mp hr)

lemma row_col {x : ℕ} (hr : r ∈ I) (hx : x ∈ R r) : x ∈ D ∧ r ∈ C x := by
  refine ⟨?_, mem_filter.mpr ⟨hr,hx⟩⟩
  apply mem_range.mpr
  rcases mem_union.mp hx with h | h
  · have := mem_basePart h
    omega
  rcases mem_union.mp h with h | h
  · have := (mem_tilePoints (tilePart_subset r h)).2
    omega
  · have := mem_singletonPart h
    omega

lemma col_row {x : ℕ} (_hx : x ∈ D) (hr : r ∈ C x) : r ∈ I ∧ x ∈ R r :=
  mem_filter.mp hr

lemma par_lt (hr : r ∈ I) : par r < 140 := by
  have hm := mem_range.mp hr
  by_cases hb : r < 1124
  · simp [parent,hb,TLS09.par_lt (show r ∈ TLS09.I from mem_range.mpr (by omega))]
  interval_cases r <;> decide +kernel

lemma parent_fixed (hr : r < 140) : par r = r := by
  have h : r < 1124 := by omega
  simp [parent,h,TLS09.parent_fixed hr]

private lemma decorated_child_subset (r : Fin 1124) (hr : 140 ≤ r.val) :
    tilePart r.val ⊆ tilePart (par r.val) := by
  cases hh : attachmentAt r.val with
  | none => simp [tilePart,localPair,hh]
  | some a =>
    have hfind := hh
    unfold attachmentAt at hfind
    have hmem := List.mem_of_find?_eq_some hfind
    have hhit : r.val = a.parentRow ∨ r.val = a.childRow := by
      have hp := List.find?_some hfind
      simpa only [Bool.or_eq_true,beq_iff_eq] using hp
    have hbound := r.isLt
    have hrs : r.val = 713 ∨ r.val = 793 ∨ r.val = 1052 ∨ r.val = 1092 := by
      simp only [attachments,List.mem_cons,List.not_mem_nil,or_false] at hmem
      rcases hmem with h|h|h|h|h|h|h|h|h|h|h|h <;>
        subst a <;> dsimp only at hhit <;> omega
    rcases hrs with h|h|h|h <;> rw [h] <;> decide +kernel

private lemma singleton_parent :
    ∀ r ∈ singletonRows, 1128 ∈ singletonPart (par r) := by
  decide +kernel

private lemma new_parent_subset :
    ∀ i : Fin 9, R (1124 + i.val) ⊆ R (par (1124 + i.val)) := by
  intro i
  fin_cases i <;> decide +kernel

lemma old_parent_nonempty {x : ℕ} (hr : r ∈ C x) : x ∈ R (par r) := by
  have hx := (mem_filter.mp hr).2
  have hI := (mem_filter.mp hr).1
  by_cases hb : r < 140
  · simpa [parent_fixed hb] using hx
  by_cases hOld : r < 1124
  · have hp : par r = TLS09.par r := by simp [parent,hOld]
    rw [hp]
    have hParent := TLS09.par_lt (show r ∈ TLS09.I from mem_range.mpr (by omega))
    have hpOld : TLS09.par r < 1124 := by omega
    rcases mem_union.mp hx with hBase | hRest
    · have hxlt := mem_basePart hBase
      refine (base_mem_row_iff hpOld hxlt).mpr (TLS09.parent_sup (mem_range.mpr (by omega)) ?_)
      exact (base_mem_row_iff hOld hxlt).mp hx
    rcases mem_union.mp hRest with hTile | hSingle
    · have hn : 140 ≤ r := Nat.le_of_not_gt hb
      have hm := decorated_child_subset ⟨r,hOld⟩ hn hTile
      rw [hp] at hm
      exact mem_union_right _ (mem_union_left _ hm)
    · have he : x = 1128 := mem_singletonPart hSingle
      subst x
      have hn : r ∈ singletonRows := by
        by_contra e
        simp [singletonPart,e] at hSingle
      have hm := singleton_parent r hn
      rw [hp] at hm
      exact mem_union_right _ (mem_union_right _ hm)
  · have hUpper : r < 1133 := mem_range.mp hI
    let i : Fin 9 := ⟨r - 1124, by omega⟩
    have hi : 1124 + i.val = r := by change 1124 + (r - 1124) = r; omega
    have hm := new_parent_subset i
    rw [hi] at hm
    exact hm hx

lemma par_in {x : ℕ} (hr : r ∈ C x) : par r ∈ parents x :=
  mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by
    have := par_lt (mem_filter.mp hr).1
    omega),old_parent_nonempty hr⟩,par_lt (mem_filter.mp hr).1⟩

lemma link_parent (i r : ℕ) : tag (link i r) = link i (par r) := by
  by_cases hr : 5 ≤ r
  · rw [link_spare hr]
    rfl
  · have hOld : r < 1124 := by omega
    have hLink := TLS09.link_lt (show r < 140 by omega) i
    simpa [tag,parent,hOld,show (link i r).2 < 1124 by omega,TLS09.tag] using TLS09.link_parent i r

lemma at_valid (ha : a ∈ readers L) (i : ℕ) : atRow i a ∈ I := by
  obtain ⟨j,r,_,hr,_,rfl⟩ := reader_rep ha
  apply mem_range.mpr
  unfold atRow link
  split_ifs <;> simp_all only <;> omega

lemma tag_valid (ha : a ∈ readers L) : tag a ∈ readers L := by
  obtain ⟨i,r,hi,hr,_,rfl⟩ := reader_rep ha
  have hp := par_lt (mem_range.mpr hr)
  rw [link_parent]
  exact link_mem_readers hi (by omega) (.inl (by omega))

lemma tag_small (ha : a ∈ readers L) : (tag a).2 < 140 := by
  obtain ⟨i,r,_,hr,_,rfl⟩ := reader_rep ha
  rw [link_parent]
  exact TLS09.link_lt (par_lt (mem_range.mpr hr)) i

lemma tag_fixed (ha : a ∈ readers L) (hs : a.2 < 140) : tag a = a := by
  obtain ⟨i,r,_,_,_,rfl⟩ := reader_rep ha
  have h : r < 140 := by
    by_cases h5 : 5 ≤ r
    · rwa [link_spare h5] at hs
    · omega
  rw [link_parent,parent_fixed h]

lemma tag_projection (ha : a ∈ readers L) (i : ℕ) : atRow i (tag a) < 140 := by
  unfold atRow
  split
  · decide
  · exact tag_small ha

lemma locate (hx : x ∈ region L a) :
    a = link x.1 (atRow x.1 a) ∧ atRow x.1 a ∈ C x.2 := by
  obtain ⟨he,hr,hm⟩ := column_iff.mp (region_mem.mp hx).2
  exact ⟨he,mem_filter.mpr ⟨mem_range.mpr hr,hm⟩⟩

lemma projection {x : ℕ} (hx : (i,x) ∈ region L a) : x ∈ R (atRow i a) :=
  (mem_filter.mp (locate hx).2).2

lemma parent_region (L : Layout) (a : Pos) : region L a ⊆ region L (tag a) := by
  intro z hz
  obtain ⟨hp,hc⟩ := region_mem.mp hz
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hc
  rw [link_parent]
  exact region_mem.mpr ⟨hp,mem_image_of_mem _ (mem_filter.mp (par_in hr)).1⟩

lemma private_region (h : 5 ≤ r) (hx : x ∈ region L (link i r)) :
    x.1 = i ∧ x.2 ∈ R r := by
  rw [link_spare h] at hx
  obtain ⟨he,hm⟩ := locate hx
  have hs := (spare_iff (show 5 ≤ (i,r).2 by exact h)).mp he
  rw [← hs.2] at hm
  exact ⟨hs.1.symm,(mem_filter.mp hm).2⟩

def touch (L : Layout) (a b : Pos) : Prop := ¬ Disjoint (region L a) (region L b)

lemma touch_witness (h : touch L a b) : ∃ x ∈ region L a, x ∈ region L b :=
  (not_disjoint_iff.mp h)

lemma touch_of_mem (hx : x ∈ region L a) (hy : x ∈ region L b) : touch L a b :=
  not_disjoint_iff.mpr ⟨x,hx,hy⟩

lemma touch.symm (h : touch L a b) : touch L b a := fun g => h g.symm

lemma touch.up (h : touch L a b) : touch L (tag a) (tag b) := by
  obtain ⟨z,hz,hw⟩ := touch_witness h
  exact touch_of_mem (parent_region _ _ hz) (parent_region _ _ hw)

lemma touch_at (h : touch L a b) (ha : 5 ≤ a.2) (hi : a.1 = i) :
    ∃ r ∈ I, b = link i r := by
  obtain ⟨z,hz,hw⟩ := touch_witness h
  obtain ⟨he,_⟩ := locate hz
  have eq : z.1 = i := ((spare_iff ha).mp he).1.symm.trans hi
  obtain ⟨hB,hC⟩ := locate hw
  rw [eq] at hB hC
  exact ⟨atRow i b,(mem_filter.mp hC).1,hB⟩

lemma label_mem (_hx : x ∈ pts L) (ha : a ∈ column x) : tag a ∈ labels x := by
  obtain ⟨r,hr,rfl⟩ := mem_image.mp ha
  rw [link_parent]
  exact mem_image_of_mem _ (par_in hr)

lemma label_col (ha : a ∈ labels x) : a ∈ column x := by
  obtain ⟨r,hr,rfl⟩ := mem_image.mp ha
  exact mem_image_of_mem _ (mem_filter.mp hr).1

lemma label_eq (ha : a ∈ labels x) : tag a = a := by
  obtain ⟨r,hr,rfl⟩ := mem_image.mp ha
  rw [link_parent,parent_fixed (mem_filter.mp hr).2]

lemma label_count (hx : x ∈ pts L) : (labels x).card = 3 := by
  have hD := mem_range.mp (pt_mem hx)
  rw [labels,card_image_of_injective _ (link_inj _)]
  have eq : parents x.2 = (range 140).filter (fun r => x.2 ∈ R r) := by
    apply Finset.ext
    intro r
    constructor
    · intro h
      obtain ⟨hc,hr⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr,(Finset.mem_filter.mp hc).2⟩
    · intro h
      obtain ⟨hr,hrow⟩ := Finset.mem_filter.mp h
      have h140 := Finset.mem_range.mp hr
      have h1133 := h140.trans (by decide : 140 < 1133)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h1133,hrow⟩,h140⟩
  rw [eq,parent_counts hD]

lemma at_label (ha : a ∈ labels x) : atRow x.1 a ∈ parents x.2 ∧ a = link x.1 (atRow x.1 a) := by
  obtain ⟨r,hr,rfl⟩ := mem_image.mp ha
  rw [pull_row]
  exact ⟨hr,rfl⟩

variable [geo : TableGeometry]

lemma label_colors (hx : x ∈ pts L) (ha : a ∈ labels x) (hb : b ∈ labels x)
    (hne : a ≠ b) : near (color a) (color b) := by
  obtain ⟨r,hr,rfl⟩ := mem_image.mp ha
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hb
  have he : r ≠ s := fun e => hne (congrArg _ e)
  change near (TLS09.color (link x.1 r)) (TLS09.color (link x.1 s))
  rw [TLS09.link_shade (mem_filter.mp hr).2,TLS09.link_shade (mem_filter.mp hs).2]
  exact geo.parent_colors x.2 (pt_mem hx) r hr s hs he

lemma touch.colors (h : touch L a b) (hne : tag a ≠ tag b) :
    near (color (tag a)) (color (tag b)) := by
  obtain ⟨x,hx,hy⟩ := touch_witness h
  have hp := region_sub _ _ hx
  exact label_colors hp (label_mem hp (region_mem.mp hx).2)
    (label_mem hp (region_mem.mp hy).2) hne

lemma port_tag (a : Pos) (h : a.2 < 5) : color (tag a) = 0 := by
  have hp : a.2 < 140 := by omega
  change TLS09.color (link a.1 (par a.2)) = 0
  rw [parent_fixed hp,TLS09.link_shade hp,TLS09.port_color h]

lemma private_side (h : touch L a b) (hne : tag a ≠ tag b) : 5 ≤ a.2 ∨ 5 ≤ b.2 := by
  by_contra! hn
  exact (h.colors hne).1 ((port_tag a hn.1).trans (port_tag b hn.2).symm)

lemma color_limit (ha : a ∈ readers L) : color (tag a) < 7 := TLS09.color_lt (tag_small ha)

lemma no_clique {c d : Pos} (ha : a ∈ readers L) (hb : b ∈ readers L)
    (hc : c ∈ readers L) (hd : d ∈ readers L)
    (hab : touch L a b) (hac : touch L a c) (had : touch L a d)
    (hbc : touch L b c) (hbd : touch L b d) (hcd : touch L c d)
    (ab : tag a ≠ tag b) (ac : tag a ≠ tag c) (ad : tag a ≠ tag d)
    (bc : tag b ≠ tag c) (bd : tag b ≠ tag d) (cd : tag c ≠ tag d) : False :=
  no_four ⟨_,color_limit ha⟩ ⟨_,color_limit hb⟩ ⟨_,color_limit hc⟩ ⟨_,color_limit hd⟩
    (hab.colors ab) (hac.colors ac) (had.colors ad) (hbc.colors bc) (hbd.colors bd) (hcd.colors cd)

lemma one_common (hx : x ∈ pts L) (hy : y ∈ pts L) (hne : x ≠ y)
    (ha : a ∈ labels x) (ha' : a ∈ labels y) (hb : b ∈ labels x) (hb' : b ∈ labels y) :
    a = b := by
  by_contra hn
  have hc : touch L a b :=
    touch_of_mem (region_mem.mpr ⟨hx,label_col ha⟩) (region_mem.mpr ⟨hx,label_col hb⟩)
  have ht : tag a ≠ tag b := by rwa [label_eq ha,label_eq hb]
  have same (t : Pos) (h : 5 ≤ t.2) (ht : t ∈ labels x) (ht' : t ∈ labels y) :
      x.1 = y.1 :=
    ((spare_iff h).mp (at_label ht).2).1.symm.trans ((spare_iff h).mp (at_label ht').2).1
  have he : x.1 = y.1 := by
    rcases private_side hc ht with h|h
    · exact same a h ha ha'
    · exact same b h hb hb'
  obtain ⟨hp,ea⟩ := at_label ha
  obtain ⟨hq,eb⟩ := at_label hb
  have hd : atRow x.1 a ≠ atRow x.1 b := fun h => hn (ea.trans ((congrArg (link x.1) h).trans eb.symm))
  have h1 := (mem_filter.mp (mem_filter.mp (at_label ha').1).1).2
  have h2 := (mem_filter.mp (mem_filter.mp (at_label hb').1).1).2
  rw [← he] at h1 h2
  exact hne (Prod.ext he (geo.parent_inter x.2 (pt_mem hx) _ hp _ hq hd _ h1 h2).symm)

lemma child_unique (h : touch L a b) (ha : 140 ≤ a.2) (hb : 140 ≤ b.2)
    (he : tag a = tag b) : a = b := by
  obtain ⟨x,hx,hy⟩ := touch_witness h
  obtain ⟨ea,h1⟩ := locate hx
  obtain ⟨eb,h2⟩ := locate hy
  have pa := (spare_iff (show 5 ≤ a.2 by omega)).mp ea
  have pb := (spare_iff (show 5 ≤ b.2 by omega)).mp eb
  have ht : par (atRow x.1 a) = par (atRow x.1 b) := by
    apply link_inj x.1
    rw [← link_parent,← link_parent,← ea,← eb,he]
  exact ea.trans ((congrArg (link x.1) (geo.child_unique x.2 (pt_mem (region_sub _ _ hx))
    _ h1 _ h2 (by omega) (by omega) ht)).trans eb.symm)

lemma child_small (hx : x ∈ pts L) (ha : a ∈ labels x)
    (h : ∀ t ∈ column x, tag t = a → t = a) (hb : b ∈ labels x)
    (hne : b ≠ a) : ∃ t ∈ column x, tag t = b ∧ t ≠ b ∧ (region L t).card ≤ 2 := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
  have hh (r : ℕ) (hr : r ∈ C x.2) (he : par r = p) : r = p := by
    apply link_inj x.1
    exact h _ (mem_image_of_mem _ hr) (by rw [link_parent,he])
  obtain ⟨r,hr,htag,hs,hc⟩ := geo.small_child x.2 (pt_mem hx) p hp hh q hq
    (fun e => hne (congrArg _ e))
  refine ⟨link x.1 r,mem_image_of_mem _ hr,by rw [link_parent,htag],?_,?_⟩
  · have hq' := (mem_filter.mp hq).2
    exact fun eq => (show r ≠ q by omega) (link_inj x.1 eq)
  · have sub : region L (link x.1 r) ⊆ (R r).image (fun y => (x.1,y)) := by
      intro z hz
      obtain ⟨h1,h2⟩ := private_region (by omega : 5 ≤ r) hz
      exact mem_image.mpr ⟨z.2,h2,Prod.ext h1.symm rfl⟩
    exact (card_le_card sub).trans (card_image_le.trans hc)

end JR13
