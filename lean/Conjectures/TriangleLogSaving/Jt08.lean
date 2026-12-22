import Conjectures.TriangleLogSaving.Mbr18

/- JT08. Combine the pulse construction and residue estimates of H12 with
   the smooth alternating modulation of Mbr18, both by nero-oss. Use fewer
   copies so that even the largest admissible progression spacing fits inside
   the shortest pulse. The correlation argument needs only a polynomial
   relation between the number of copies and the total length. -/

noncomputable section
namespace JT08
open TH TH.Band Finset
open scoped Classical

/- The residue count and pulse estimates below are adapted from
   nero-oss, Conjectures.TriangleLogSaving.H12, commit 200f87013
   (Apache-2.0). We retain the sum of absolute pulse errors to handle
   a different signed weight on each translated block. -/
private def ap (d r : ℕ) (J : Finset ℕ) := J.filter (fun j => j % d = r)

private theorem ap_prefix {d r : ℕ} (hr : r < d) (n : ℕ) :
    (ap d r (range (n+1))).card = (n + (d-r))/d := by
  have hd : 0 < d := by omega
  symm
  rw [← card_range ((n+(d-r))/d)]
  apply card_bij (fun i _ => r+i*d)
  · intro i hi
    have he := (Nat.le_div_iff_mul_le hd).mp
      (show i+1 ≤ (n+(d-r))/d from mem_range.mp hi)
    rw [Nat.succ_mul] at he
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by simp [Nat.mod_eq_of_lt hr]⟩
  · intro i _ j _ h
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
  · intro x hx
    obtain ⟨hx,hxr⟩ := mem_filter.mp hx
    have h1 := mem_range.mp hx
    have h2 := Nat.mod_add_div x d
    rw [hxr,Nat.mul_comm] at h2
    refine ⟨x/d,mem_range.mpr ?_,h2⟩
    change x/d+1 ≤ _
    rw [Nat.le_div_iff_mul_le hd,Nat.succ_mul]
    omega

private theorem ap_count {d r : ℕ} (hr : r < d) {l v : ℕ} (hv : l ≤ v) :
    let c := (ap d r (Ioc l v)).card
    c*d ≤ v-l+d ∧ v-l ≤ c*d+d := by
  have hU : ap d r (range (l+1)) ∪ ap d r (Ioc l v) = ap d r (range (v+1)) := by
    ext x
    simp only [ap,mem_union,mem_filter,mem_range,mem_Ioc]
    omega
  have hD : Disjoint (ap d r (range (l+1))) (ap d r (Ioc l v)) := by
    rw [disjoint_left]
    intro x hx hy
    simp only [ap,mem_filter,mem_range,mem_Ioc] at hx hy
    omega
  have hc := (card_union_of_disjoint hD).symm.trans (congrArg card hU)
  rw [ap_prefix hr,ap_prefix hr] at hc
  have hm := congrArg (· * d) hc
  dsimp only at hm ⊢
  rw [Nat.add_mul] at hm
  have ha (n : ℕ) : n+(d-r) < (n+(d-r))/d*d + d ∧ (n+(d-r))/d*d ≤ n+(d-r) := by
    have he := Nat.mod_add_div (n+(d-r)) d
    rw [Nat.mul_comm] at he
    have := Nat.mod_lt (n+(d-r)) (by omega : 0 < d)
    omega
  have h1 := ha l
  have h2 := ha v
  omega

private theorem ap_close {d r : ℕ} (hr : r < d) {l c v : ℕ}
    (h₁ : l ≤ c) (h₂ : c ≤ v) (he : c-l = v-c) :
    |((ap d r (Ioc l c)).card : ℝ) - (ap d r (Ioc c v)).card| ≤ 2 := by
  have hl := ap_count hr h₁
  have hu := ap_count hr h₂
  dsimp only at hl hu
  have hd : 0 < d := by omega
  have ha : (ap d r (Ioc l c)).card ≤ (ap d r (Ioc c v)).card + 2 := by
    apply Nat.le_of_mul_le_mul_right _ hd
    rw [Nat.add_mul,Nat.two_mul]
    omega
  have hb : (ap d r (Ioc c v)).card ≤ (ap d r (Ioc l c)).card + 2 := by
    apply Nat.le_of_mul_le_mul_right _ hd
    rw [Nat.add_mul,Nat.two_mul]
    omega
  rw [abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add]
    exact_mod_cast hb
  · rw [sub_le_iff_le_add']
    exact_mod_cast ha

private def spanAP (p : Pulse) := Ioc (p.c-p.w) (p.c+p.w)

private theorem ap_live {p : Pulse} (hp : p.w ≤ p.c) {x : ℕ} :
    x ∈ spanAP p ↔ live p x := by
  simp only [spanAP,mem_Ioc,live]
  omega

private theorem ap_whole {d r : ℕ} (hr : r < d)
    {p : Pulse} (hp : p.w ≤ p.c) (ha : 0 ≤ p.a)
    {J : Finset ℕ} (hJ : spanAP p ⊆ J) :
    |∑ x ∈ ap d r J, slope p x| ≤ 2*p.a := by
  let L := ap d r (Ioc (p.c-p.w) p.c)
  let R := ap d r (Ioc p.c (p.c+p.w))
  have he : L ∪ R = ap d r (spanAP p) := by
    ext x
    simp only [L,R,ap,spanAP,mem_union,mem_filter,mem_Ioc]
    omega
  have hd : Disjoint L R := by
    rw [disjoint_left]
    intro x hx hy
    simp only [L,R,ap,mem_filter,mem_Ioc] at hx hy
    omega
  have hrw : (∑ x ∈ ap d r J, slope p x) = ∑ x ∈ ap d r (spanAP p), slope p x := by
    symm
    apply sum_subset (filter_subset_filter _ hJ)
    intro x hx hn
    by_contra hne
    exact hn (mem_filter.mpr ⟨(ap_live hp).mpr (live_slope hne),(mem_filter.mp hx).2⟩)
  have hL : (∑ x ∈ L, slope p x) = ∑ _x ∈ L, p.a := by
    apply sum_congr rfl
    intro x hx
    have := mem_Ioc.mp (mem_filter.mp hx).1
    exact slope_up (by omega) (by omega) (by omega)
  have hR : (∑ x ∈ R, slope p x) = ∑ _x ∈ R, -p.a := by
    apply sum_congr rfl
    intro x hx
    have := mem_Ioc.mp (mem_filter.mp hx).1
    exact slope_down (by omega) (by omega)
  have hcount : |(L.card:ℝ) - R.card| ≤ 2 :=
    ap_close hr (Nat.sub_le _ _) (Nat.le_add_right _ _) (by omega)
  rw [hrw, ← he, sum_union hd,hL,hR,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    mul_neg,← sub_eq_add_neg,← sub_mul,abs_mul,abs_of_nonneg ha]
  exact mul_le_mul_of_nonneg_right hcount ha

private theorem ap_part {d r l v : ℕ} (hr : r < d) (hl : 1 ≤ l) (hv : l ≤ v)
    {p : Pulse} (hp : p.w ≤ p.c) (ha : 0 ≤ p.a) {M : ℝ} (hM : 0 ≤ M)
    (hw : p.a ^ 2 * (p.w : ℝ) ≤ M^2) :
    |∑ x ∈ ap d r (Icc l v), slope p x| ≤
      2 * Real.sqrt (1 + ((Icc l v).card:ℝ)/d) * M := by
  let D := ap d r (Icc l v) ∩ spanAP p
  have hd : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hn : D.card*d ≤ (Icc l v).card + d := by
    have hJ : Icc l v = Ioc (l-1) v := by
      ext x
      simp only [mem_Icc,mem_Ioc]
      omega
    refine (Nat.mul_le_mul_right d (card_le_card inter_subset_left)).trans ?_
    rw [hJ,Nat.card_Ioc]
    exact (ap_count hr (show l-1 ≤ v by omega)).1
  have hD : (D.card:ℝ) ≤ 1 + ((Icc l v).card:ℝ)/d := by
    rw [add_comm, ← sub_le_iff_le_add, le_div_iff₀ hd, sub_mul, one_mul, sub_le_iff_le_add]
    exact_mod_cast hn
  have hC : (D.card:ℝ) ≤ 2*p.w := by
    have hspan : (spanAP p).card ≤ 2*p.w := by rw [spanAP,Nat.card_Ioc]; omega
    exact_mod_cast (card_le_card inter_subset_right).trans hspan
  have he : (∑ x ∈ ap d r (Icc l v), slope p x) = ∑ x ∈ D, slope p x := by
    symm
    apply sum_subset inter_subset_left
    intro x hx hn
    by_contra hne
    exact hn (mem_inter.mpr ⟨hx,(ap_live hp).mpr (live_slope hne)⟩)
  rw [he]
  calc
    _ ≤ ∑ _x ∈ D, p.a := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      apply sum_le_sum
      intro x hx
      have hlive := (ap_live hp).mp (mem_inter.mp hx).2
      have hx1 := (mem_Icc.mp (mem_filter.mp (mem_inter.mp hx).1).1).1
      rcases le_or_gt x p.c with h|h
      · rw [slope_up (hl.trans hx1) hlive.1 h,abs_of_nonneg ha]
      · rw [slope_down h hlive.2,abs_neg,abs_of_nonneg ha]
    _ = (D.card:ℝ)*p.a := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      let R := 1 + ((Icc l v).card:ℝ)/d
      have hR : 0 ≤ R := by unfold R; positivity
      apply le_of_sq_le_sq _ (by positivity)
      change _ ≤ (2 * Real.sqrt R * M)^2
      calc
        _ = D.card * (D.card:ℝ) * p.a^2 := by ring
        _ ≤ R * (2 * p.w) * p.a^2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul hD hC (Nat.cast_nonneg _) hR) (sq_nonneg _)
        _ = 2 * R * (p.a^2 * p.w) := by ring
        _ ≤ 2 * R * M^2 := mul_le_mul_of_nonneg_left hw (by positivity)
        _ ≤ _ := by
          rw [mul_pow,mul_pow,Real.sq_sqrt hR]
          nlinarith [show 0 ≤ R * M^2 by positivity]

private theorem ap_ratio {k w n d : ℝ} (hk : 0 ≤ k) (hw : 0 < w) (hd : 0 < d)
    (hn : 0 ≤ n) (h1 : k*w ≤ n) (h2 : n*d ≤ w^3) :
    k / Real.sqrt w ≤ Real.sqrt (1+n/d) := by
  have hb : k^2*d ≤ n*w := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hw)
    calc
      _ = (k*w)^2*d := by ring
      _ ≤ n^2*d := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h1 _) hd.le
      _ = n*(n*d) := by ring
      _ ≤ n*w^3 := mul_le_mul_of_nonneg_left h2 hn
      _ = _ := by ring
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [div_pow,Real.sq_sqrt hw.le,Real.sq_sqrt (by positivity)]
  apply le_trans _ (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1))
  exact (div_le_div_iff₀ hw hd).mpr hb

private theorem ap_full_bound {ι : Type} {s T : Finset ι} {p : ι → Pulse}
    {N W : ℕ} {M : ℝ} (L : Layout N s p) (hW : 1 ≤ W) (hM : 0 ≤ M)
    (hw : ∀ b ∈ s, W ≤ (p b).w)
    (ha : ∀ b ∈ s, (p b).a ^ 2 * ((p b).w : ℝ) ≤ M^2)
    {d r : ℕ} (hd : 1 ≤ d) (hb : N*d ≤ W^3) (hr : r < d)
    {J : Finset ℕ} (hJ : J.card ≤ N)
    (hT : T ⊆ s) (hfull : ∀ b ∈ T, spanAP (p b) ⊆ J) :
    (∑ b ∈ T, |∑ x ∈ ap d r J, slope (p b) x|) ≤
      2 * Real.sqrt (1+(J.card:ℝ)/d) * M := by
  have hsep : Set.PairwiseDisjoint (↑T : Set ι) (fun b => spanAP (p b)) := by
    intro i hi j hj hne
    apply disjoint_left.mpr
    intro x hx hy
    exact hne (L.sep _ (hT hi) _ (hT hj) _
      ((ap_live (L.box _ (hT hi)).1).mp hx) ((ap_live (L.box _ (hT hj)).1).mp hy))
  have hcount : T.card * W ≤ J.card := by
    calc
      _ = ∑ _b ∈ T, W := by rw [sum_const,smul_eq_mul]
      _ ≤ ∑ b ∈ T, (spanAP (p b)).card := by
        apply sum_le_sum
        intro b hbt
        have hle := hw b (hT hbt)
        rw [spanAP,Nat.card_Ioc]
        omega
      _ = (T.biUnion fun b => spanAP (p b)).card := (card_biUnion hsep).symm
      _ ≤ _ := card_le_card (by
        intro x hx
        obtain ⟨b,hbt,hy⟩ := mem_biUnion.mp hx
        exact hfull b hbt hy)
  have hw' : (0 : ℝ) < W := by exact_mod_cast hW
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hmul : J.card*d ≤ W^3 := (Nat.mul_le_mul_right d hJ).trans hb
  have hr' : (T.card:ℝ) / Real.sqrt W ≤ Real.sqrt (1+(J.card:ℝ)/d) :=
    ap_ratio (Nat.cast_nonneg _) hw' hd' (Nat.cast_nonneg _)
      (by exact_mod_cast hcount) (by exact_mod_cast hmul)
  calc
    _ ≤ ∑ _b ∈ T, 2 * (M / Real.sqrt W) := by
      apply sum_le_sum
      intro b hb'
      have hbs := hT hb'
      refine (ap_whole hr (L.box _ hbs).1 (L.amp _ hbs).1 (hfull _ hb')).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply (le_div_iff₀ (Real.sqrt_pos.mpr hw')).mpr
      apply le_of_sq_le_sq _ hM
      rw [mul_pow,Real.sq_sqrt hw'.le]
      apply le_trans _ (ha b hbs)
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hw b hbs) (sq_nonneg _)
    _ = 2 * ((T.card:ℝ) / Real.sqrt W) * M := by rw [sum_const,nsmul_eq_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr' (by norm_num)) hM

theorem weighted_ap_bound {ι : Type} {s : Finset ι} {p : ι → Pulse} {N W : ℕ} {M : ℝ}
    (L : Layout N s p) (hW : 1 ≤ W) (hM : 0 ≤ M) (hw : ∀ b ∈ s, W ≤ (p b).w)
    (ha : ∀ b ∈ s, (p b).a ^ 2 * ((p b).w : ℝ) ≤ M^2)
    (z : ι → ℝ) (hz : ∀ b ∈ s, |z b| ≤ 1) {d r l v : ℕ}
    (hd : 1 ≤ d) (hb : N*d ≤ W^3) (hr : r < d)
    (hl : 1 ≤ l) (hv : l ≤ v) (hn : v ≤ N) :
    let J := Finset.Icc l v
    |∑ j ∈ J.filter (fun j => j % d = r), (∑ b ∈ s, z b * slope (p b) j)| ≤
      16 * Real.sqrt (1+(J.card:ℝ)/d) * M := by
  intro J
  let T := s.filter fun b => spanAP (p b) ⊆ J
  let E (x : ℕ) := s.filter fun b => live (p b) x
  let B := (E l ∪ E v) \ T
  let F (b : ι) := ∑ x ∈ ap d r J, slope (p b) x
  let R := Real.sqrt (1 + (J.card:ℝ)/d)
  have ht : T ⊆ s := filter_subset _ _
  have he (x : ℕ) : (E x).card ≤ 1 := by
    rw [card_le_one]
    intro b h₁ c h₂
    obtain ⟨hb',h₁'⟩ := mem_filter.mp h₁
    obtain ⟨hc',h₂'⟩ := mem_filter.mp h₂
    exact L.sep b hb' c hc' x h₁' h₂'
  have hB : B ⊆ s :=
    sdiff_subset.trans (union_subset (filter_subset _ _) (filter_subset _ _))
  have hBc : B.card ≤ 2 :=
    (card_le_card sdiff_subset).trans ((card_union_le _ _).trans (Nat.add_le_add (he l) (he v)))
  have hrestrict : (∑ b ∈ s, |F b|) = ∑ b ∈ T ∪ B, |F b| := by
    symm
    apply sum_subset (union_subset ht hB)
    intro b hbs hn'
    apply abs_eq_zero.mpr
    apply sum_eq_zero
    intro x hx
    by_contra hx'
    have hxJ := mem_Icc.mp (mem_filter.mp hx).1
    have hlive := live_slope hx'
    apply hn'
    by_cases hfull : b ∈ T
    · exact mem_union.mpr (.inl hfull)
    refine mem_union.mpr (.inr (mem_sdiff.mpr ⟨?_,hfull⟩))
    have he' : live (p b) l ∨ live (p b) v := by
      by_contra! hneg
      apply hfull
      refine mem_filter.mpr ⟨hbs,?_⟩
      intro y hy
      have hy' := (ap_live (L.box b hbs).1).mp hy
      unfold live at hlive hy' hneg
      exact mem_Icc.mpr (by omega)
    exact mem_union.mpr (he'.imp (fun h => mem_filter.mpr ⟨hbs,h⟩)
      (fun h => mem_filter.mpr ⟨hbs,h⟩))
  have hTsum : (∑ b ∈ T, |F b|) ≤ 2*R*M :=
    ap_full_bound L hW hM hw ha hd hb hr (J:=J) (by rw [Nat.card_Icc]; omega)
      ht (fun b hbt => (mem_filter.mp hbt).2)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hBsum : (∑ b ∈ B, |F b|) ≤ 2*(2*R*M) := by
    calc
      _ ≤ ∑ _b ∈ B, 2*R*M := by
        apply sum_le_sum
        intro b hbb
        have hbs := hB hbb
        exact ap_part hr hl hv (L.box b hbs).1 (L.amp b hbs).1 hM (ha b hbs)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hBc) (by positivity)
  rw [sum_comm]
  simp only [← mul_sum]
  change |∑ b ∈ s, z b * F b| ≤ 16*R*M
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans (b := ∑ b ∈ s, |F b|)
  · apply sum_le_sum
    intro b hb
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hz b hb)
  rw [hrestrict,sum_union (show Disjoint T B from disjoint_sdiff_self_right)]
  nlinarith only [hTsum,hBsum, mul_nonneg hR hM]

end JT08
end

noncomputable section
namespace JT08
open TH TH.Band Finset
open scoped Classical

private def apShift (t : ℕ) (q : Pulse) : Pulse :=
  ⟨t + q.c, q.w, q.a⟩

private theorem apShift_live {j L x : ℕ} {q : Pulse}
    (hq : q.w ≤ q.c ∧ q.c + q.w ≤ L) (hx : live (apShift (j*L) q) x) :
    j*L < x ∧ x ≤ (j+1)*L ∧ live q (x-j*L) := by
  simp only [live, apShift] at hx ⊢
  rw [Nat.succ_mul]
  omega

private theorem apTile_unique {j k L x : ℕ}
    (hj : j*L < x) (hj' : x ≤ (j+1)*L)
    (hk : k*L < x) (hk' : x ≤ (k+1)*L) : j = k := by
  rcases lt_trichotomy j k with h | h | h
  · exact False.elim ((not_lt_of_ge (hj'.trans (Nat.mul_le_mul_right L h))) hk)
  · exact h
  · exact False.elim ((not_lt_of_ge (hk'.trans (Nat.mul_le_mul_right L h))) hj)

private theorem apShift_slope (q : Pulse) (t i : ℕ) (hi : 1 ≤ i) :
    slope (apShift t q) (t+i) = slope q i := by
  have h : Nat.dist (t+q.c) (t+i) = Nat.dist q.c i := by unfold Nat.dist; omega
  have h' : Nat.dist (t+q.c) (t+i-1) = Nat.dist q.c (i-1) := by unfold Nat.dist; omega
  simp only [TH.slope,TH.ht,apShift,h,h']

theorem tiled_layout {m K : ℕ} (hm : 6 ≤ m) (hK : 1 ≤ K) (c : Seq)
    (hc : ∀ j < K, |c j| ≤ 1) :
    ∃ (s : Finset (ℕ × Addr)) (p : ℕ × Addr → Pulse) (z : ℕ × Addr → ℝ),
      Layout (K*lengthN m) s p ∧
      (∀ b ∈ s, width m 0 ≤ (p b).w) ∧
      (∀ b ∈ s, (p b).a ^ 2 * ((p b).w : ℝ) ≤ ((m:ℝ)^2)^2) ∧
      (∀ b ∈ s, |z b| ≤ 1) ∧
      (∀ x ∈ Icc 1 (K*lengthN m),
        tile (lengthN m) c (base m) x = ∑ b ∈ s, z b * slope (p b) x) := by
  let L := lengthN m
  have hL : 0 < L := lt_of_lt_of_le (by decide : 0 < 4) (len_ge hm)
  have h0 := tents_layout (show 1 ≤ m by omega)
  let p : ℕ × Addr → Pulse := fun b => apShift (b.1*L) (tents m b.2)
  refine ⟨range K ×ˢ allAddr m, p, fun b => c b.1, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · rintro ⟨j,b⟩ hb
      obtain ⟨hj,hb⟩ := mem_product.mp hb
      have hbox := h0.box b hb
      change (tents m b).w ≤ j*L + (tents m b).c ∧
        j*L + (tents m b).c + (tents m b).w ≤ K*L
      have hstep : (j+1)*L ≤ K*L := Nat.mul_le_mul_right L (mem_range.mp hj)
      rw [Nat.succ_mul] at hstep
      change (tents m b).w ≤ (tents m b).c ∧ (tents m b).c + (tents m b).w ≤ L at hbox
      omega
    · rintro ⟨j,b⟩ hb
      exact h0.amp b (mem_product.mp hb).2
    · rintro ⟨j,b⟩ hb ⟨k,d⟩ hd x hx hy
      have hb' := (mem_product.mp hb).2
      have hd' := (mem_product.mp hd).2
      obtain ⟨hj,hj',hbx⟩ := apShift_live (j:=j) (h0.box b hb') hx
      obtain ⟨hk,hk',hdx⟩ := apShift_live (j:=k) (h0.box d hd') hy
      have hjk := apTile_unique hj hj' hk hk'
      subst k
      exact Prod.ext rfl (h0.sep b hb' d hd' _ hbx hdx)
  · intro b _
    exact width_min m b.2.1.1
  · intro b _
    exact (amp_sq m b.2.1.1).le
  · intro b hb
    exact hc _ (mem_range.mp (mem_product.mp hb).1)
  · intro x hx
    obtain ⟨hx₁,hx₂⟩ := mem_Icc.mp hx
    change x ≤ K*L at hx₂
    let j := (x-1)/L
    let i := (x-1) % L+1
    have hj : j < K := (Nat.div_lt_iff_lt_mul hL).mpr
      ((Nat.sub_le_sub_right hx₂ 1).trans_lt (Nat.sub_lt (Nat.mul_pos hK hL) (by decide)))
    have hi : i ∈ Icc 1 L := mem_Icc.mpr ⟨by unfold i; omega, Nat.mod_lt _ hL⟩
    have he : x = j*L+i := by
      have he' := Nat.div_add_mod (x-1) L
      unfold j i
      rw [Nat.mul_comm ((x-1)/L)]
      omega
    change tile L c (base m) x = _
    rw [he, tile_apply hi, sum_product, sum_eq_single_of_mem j (mem_range.mpr hj)]
    · rw [base,sheet,mul_sum]
      apply sum_congr rfl
      intro b _
      change c j * slope (tents m b) i = c j * slope (apShift (j*L) (tents m b)) (j*L+i)
      rw [apShift_slope _ _ _ (mem_Icc.mp hi).1]
    · intro k _ hne
      apply sum_eq_zero
      intro b hb
      have hz : slope (apShift (k*L) (tents m b)) (j*L+i) = 0 := by
        by_contra hn
        obtain ⟨hk,hk',_⟩ := apShift_live (j:=k) (h0.box b hb) (live_slope hn)
        have hji := mem_Icc.mp hi
        apply hne
        apply apTile_unique (L:=L) hk hk'
        · omega
        · rw [Nat.succ_mul]; omega
      exact mul_eq_zero_of_right _ hz

end JT08
end

noncomputable section
namespace JT08
open TH TH.Band Finset
open scoped Classical

/- Generalization of nero-oss, Mbr18, commit 69b89b1e7 (Apache-2.0).
   The number 4T of modulated blocks is independent of their length L. -/
theorem grid2 {L T i k : ℕ} (ht : 1 ≤ T) (hl : 1 ≤ L) (hi : i ∈ Icc 1 L) (hk : k < 4*T*L) (s d : ℕ) :
    |(∑ j ∈ range (4*T), ((2*((j*L+i:ℕ):ℝ)+k)/(2*((4*T*L:ℕ):ℝ)))^s *
        (U T j * U T (j+d))) -
     (∑ j ∈ range (4*T), ((2*((j*L+i:ℕ):ℝ)+k)/(2*((4*T*L:ℕ):ℝ)))^s *
        (V T j * V T (j+d)))| ≤
      2 * (4*(T:ℝ)) * (3/4:ℝ)^T * (rad s)^s := by
  have hN : 0 < ((4*T*L:ℕ):ℝ) := by positivity
  have hn : L ≤ 4*T*L := Nat.le_mul_of_pos_left _ (by omega)
  let x (j : ℕ) := (2*((j*L+i:ℕ):ℝ)+k)/(2*((4*T*L:ℕ):ℝ))
  let b : ℝ := (2*L)/(2*((4*T*L:ℕ):ℝ))
  have hb : |b| ≤ 1 := by
    unfold b
    rw [abs_of_nonneg (by positivity),div_le_one (by positivity)]
    gcongr
  apply row_bound (x:=x) hb
  · intro j
    unfold x b
    rw [← add_div]
    congr 1
    push_cast
    ring
  · intro j hj
    have hu : j*L+i ≤ 4*T*L := by
      apply le_trans _ (Nat.mul_le_mul_right L hj)
      rw [Nat.succ_mul]
      exact Nat.add_le_add_left (mem_Icc.mp hi).2 _
    have hu' : ((j*L+i:ℕ):ℝ) ≤ ((4*T*L:ℕ):ℝ) := by exact_mod_cast hu
    have hk' : (k:ℝ) < ((4*T*L:ℕ):ℝ) := by exact_mod_cast hk
    unfold x
    rw [abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
    linarith only [hu',hk',hN]

theorem corr2 {L T : ℕ} (ht : 1 ≤ T) {a : Seq} (hl : 1 ≤ L) (ha : Good a L 16)
    (s k : ℕ) (hk : k < 4*T*L) :
    |RC (tile L (U T) a) (4*T*L) s k - RC (tile L (V T) a) (4*T*L) s k| ≤
      2 * (4*(T:ℝ)) * (3/4:ℝ)^T * (rad s)^s := by
  let E := 2 * (4*(T:ℝ)) * (3/4:ℝ)^T * (rad s)^s
  have hE : 0 ≤ E := by unfold E rad; positivity
  have hN : 0 < ((4*T*L:ℕ):ℝ) := by positivity
  rw [tile_RC hl (fun j hj => (UV_zero hj).1),tile_RC hl (fun j hj => (UV_zero hj).2),
    ← sub_div,abs_div,abs_of_pos hN,div_le_iff₀ hN,← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans (b:=∑ _i ∈ Icc 1 L, E)
  · apply sum_le_sum
    intro i hi
    rw [← sub_mul,abs_mul,abs_mul]
    have hd : (i+k-1) % L+1 ∈ Icc 1 L := mem_Icc.mpr
      ⟨by omega, Nat.succ_le_of_lt (Nat.mod_lt _ hl)⟩
    apply (mul_le_of_le_one_right (abs_nonneg _)
      ((mul_le_of_le_one_right (abs_nonneg _) (ha.2.1 _ hd)).trans (ha.2.1 i hi))).trans
    exact grid2 ht hl hi hk s _
  · rw [sum_const,Nat.card_Icc,nsmul_eq_mul,mul_comm]
    apply mul_le_mul_of_nonneg_left _ hE
    exact_mod_cast (show L+1-1 ≤ 4*T*L by
      rw [Nat.add_sub_cancel]
      exact Nat.le_mul_of_pos_left _ (by omega))

end JT08
end

noncomputable section
namespace JT08
open TH TH.Band Finset
open scoped Classical

/- Use 4*2^m modulated copies of a balanced block of length 32 m² 2^(12m).
   Its shortest tent has width 2^(7m). The entire sample thus fits below the
   square of this width, while the number of copies still dominates a fixed
   positive power of the sample length. -/

def copies (m : ℕ) := 2^m
def size (m : ℕ) := 4 * copies m * lengthN m
def left (m : ℕ) := tile (lengthN m) (U (copies m)) (base m)
def right (m : ℕ) := tile (lengthN m) (V (copies m)) (base m)

theorem copies_pos (m : ℕ) : 1 ≤ copies m := by change 0 < (2:ℕ)^m; positivity

theorem size_mono : StrictMono size := by
  intro m n h
  apply Nat.mul_lt_mul_of_le_of_lt
  · unfold copies
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h.le)
  · exact increasing h
  · have h₁ := copies_pos m; have h₂ := copies_pos n
    omega

theorem block_le (m : ℕ) : lengthN m ≤ size m :=
  Nat.le_mul_of_pos_left _ (by have := copies_pos m; omega)

theorem room {m : ℕ} (hm : 16 ≤ m) : 128*m^2 ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ (2:ℕ) m]
    nlinarith [Nat.mul_le_mul_right m hm]

theorem size_bound {m : ℕ} (hm : 16 ≤ m) :
    size m ≤ 2^(14*m) := by
  unfold size copies lengthN period
  calc
    _ = 128*m^2 * 2^m * 2^(12*m) := by ring
    _ ≤ 2^m * 2^m * 2^(12*m) := by gcongr; exact room hm
    _ = _ := by rw [← pow_add, ← pow_add, show m+m+12*m = 14*m by omega]

theorem room_AP {m d : ℕ} (hm : 16 ≤ m) (hd : d^2 ≤ size m) :
    size m*d ≤ width m 0 ^ 3 := by
  have he : size m ≤ width m 0 ^ 2 := by
    rw [width,Nat.add_zero,← pow_mul,show 7*m*2=14*m by omega]
    exact size_bound hm
  have hd' : d ≤ width m 0 := by
    by_contra! h
    exact (not_lt_of_ge (hd.trans he)) (Nat.pow_lt_pow_left h (by decide))
  rw [show (3:ℕ)=2+1 by rfl,pow_succ]
  exact Nat.mul_le_mul he hd'

theorem log_size {m : ℕ} (hm : 16 ≤ m) :
    m ≤ Real.log (size m) ∧ Real.log (size m) ≤ 14*(m:ℝ) := by
  have hl : 0 < (lengthN m : ℝ) := by
    exact_mod_cast (show 0 < lengthN m by have := len_ge (show 6 ≤ m by omega); omega)
  have hs : (lengthN m:ℝ) ≤ size m := by exact_mod_cast block_le m
  refine ⟨(log_bounds (show 6 ≤ m by omega)).1.trans (Real.log_le_log hl hs),?_⟩
  have he := Real.log_le_log (hl.trans_le hs)
    (show (size m:ℝ) ≤ 2^(14*m) by exact_mod_cast size_bound hm)
  rw [Real.log_pow,Nat.cast_mul,Nat.cast_ofNat] at he
  exact he.trans (mul_le_of_le_one_right (by positivity) hi_log2)

theorem peak {m : ℕ} (hm : 16 ≤ m) :
    1/(128*14^3) * (size m : ℝ) * Real.log (size m)^3 ≤
    |total (size m) (left m) - total (size m) (right m)| := by
  have hg := base_ok (show 6 ≤ m by omega)
  have hp := repeated_peak (show 1 ≤ m by omega)
  have h0 : 0 < lengthN m := by have := len_ge (show 6 ≤ m by omega); omega
  have hlog : 0 ≤ Real.log (size m) := (Nat.cast_nonneg m).trans (log_size hm).1
  have hu := (log_size hm).2
  rw [left,right,total_eq,total_eq,abs_sub_comm]
  unfold size at *
  rw [tile_S h0 hg.2.2, tile_S h0 hg.2.2, ← sub_mul]
  calc
    _ ≤ 1/(128*14^3)*((4*copies m*lengthN m:ℕ):ℝ) * (14*(m:ℝ))^3 := by gcongr
    _ = (4*(copies m:ℝ)) * ((m:ℝ)^3 * lengthN m / 128) := by push_cast; ring
    _ ≤ _ := (mul_le_mul (mirror (copies m)) hp (by positivity)
      (le_trans (by positivity) (mirror (copies m)))).trans (le_abs_self _)

theorem rapid (s D : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ m : ℕ, 16 ≤ m → ∀ k < size m,
      |RC (left m) (size m) s k - RC (right m) (size m) s k| ≤ M / (size m:ℝ)^D := by
  obtain ⟨M,hM,hb⟩ := Rdecay s (14*D)
  refine ⟨M,hM,?_⟩
  intro m hm k hk
  have hl : 1 ≤ lengthN m := by have := len_ge (show 6 ≤ m by omega); omega
  apply le_trans (corr2 (copies_pos m) hl (base_ok (by omega)) s k hk)
  apply le_trans (hb _ (copies_pos m))
  have hs : 0 < (size m:ℝ) := by exact_mod_cast (show 0 < size m from hl.trans (block_le m))
  apply div_le_div_of_nonneg_left hM.le (by positivity)
  rw [pow_mul]
  apply pow_le_pow_left₀ hs.le
  have he : size m ≤ copies m ^ 14 := by
    rw [copies,← pow_mul, Nat.mul_comm m]
    exact size_bound hm
  exact_mod_cast he.trans (Nat.pow_le_pow_left
    (Nat.le_mul_of_pos_left _ (show 0 < 4 * copies m by have := copies_pos m; omega)) 14)

end JT08
end

noncomputable section
namespace JT08
open TH TH.Band Finset
open scoped Classical

def admissible (N : ℕ) (a : Seq) : Prop :=
 (∀ i ∈ Icc 1 N, |a i| ≤ 1) ∧ (∑ i ∈ Icc 1 N, a i) = 0 ∧
 (∀ d r l v : ℕ, 1 ≤ d → d^2 ≤ N → r < d → 1 ≤ l → l ≤ v → v ≤ N →
   let J := Icc l v
   |∑ j ∈ J.filter (fun j => j % d = r), a j| ≤
     256*Real.sqrt (1+(J.card:ℝ)/d)*Real.log N^2) ∧
 ∀ h ∈ Icc 1 N,
 (∑ x ∈ Icc 1 (N+h), (∑ j ∈ range h,
   if x-j ∈ Icc 1 N then a (x-j) else 0)^2) ≤
 256*h*N*(Real.log (2*(N:ℝ)/h))^2

theorem admissible_tile {m : ℕ} (hm : 16 ≤ m) (c : Seq) (hc : ∀ j < 4*copies m, |c j| ≤ 1) :
    admissible (size m) (tile (lengthN m) c (base m)) := by
  have h6 : 6 ≤ m := by omega
  have hL : 1 ≤ lengthN m := by have := len_ge h6; omega
  have hK : 1 ≤ 4*copies m := by have := copies_pos m; omega
  have hg := valid_of_good (tile_good hL hK (base_ok h6) hc)
  refine ⟨hg.1,hg.2.1,?_,hg.2.2⟩
  intro d r l v hd hb hr hl hv hn J
  obtain ⟨s,p,z,L,hw,ha,hz,he⟩ := tiled_layout h6 hK c hc
  have eq :
      (∑ j ∈ J.filter (fun j => j % d = r), tile (lengthN m) c (base m) j) =
      ∑ j ∈ J.filter (fun j => j % d = r), (∑ b ∈ s, z b * slope (p b) j) := by
    apply sum_congr rfl
    intro j hj
    have hj' := mem_Icc.mp (mem_filter.mp hj).1
    exact he j (mem_Icc.mpr ⟨hl.trans hj'.1,hj'.2.trans hn⟩)
  rw [eq]
  apply le_trans (weighted_ap_bound L (width_pos m 0) (sq_nonneg (m:ℝ))
    hw ha z hz hd (room_AP hm hb) hr hl hv hn)
  have hlog := (log_size hm).1
  gcongr
  · norm_num

theorem families :
    ∃ t : ℕ → ℕ, StrictMono t ∧ ∃ a b : ℕ → Seq,
    (∀ n, 3 ≤ t n ∧ admissible (t n) (a n) ∧ admissible (t n) (b n) ∧
      1/(128*14^3)*(t n:ℝ)*Real.log (t n)^3 ≤
        |total (t n) (a n) - total (t n) (b n)|) ∧
    ∀ s D : ℕ, 1 ≤ D → ∃ M : ℝ, 0 < M ∧ ∀ n, ∀ k < t n,
      |RC (a n) (t n) s k - RC (b n) (t n) s k| ≤ M/(t n:ℝ)^D := by
  refine ⟨fun n => size (n+16),fun _ _ h => size_mono (Nat.add_lt_add_right h 16),
    fun n => left (n+16),fun n => right (n+16),?_,?_⟩
  · intro n
    have h : 16 ≤ n+16 := by omega
    refine ⟨?_, admissible_tile h _ (fun j _ => (UV_bound _ j).1),
      admissible_tile h _ (fun j _ => (UV_bound _ j).2), peak h⟩
    exact le_trans (by decide : 3 ≤ 4)
      ((len_ge (by omega : 6 ≤ n+16)).trans (block_le _))
  · intro s D _
    obtain ⟨M,hM,h⟩ := rapid s D
    exact ⟨M,hM,fun n k hk => h _ (by omega : 16 ≤ n+16) k hk⟩

end JT08
end

theorem Conjectures.TriangleLogSaving.Jt08 : (open scoped Classical in
let ok := fun (B : ℝ) (N : ℕ) (a : ℕ → ℝ) =>
 (∀ i ∈ Finset.Icc 1 N, |a i| ≤ 1) ∧ (∑ i ∈ Finset.Icc 1 N, a i) = 0 ∧
 (∀ d r l v : ℕ, 1 ≤ d → d^2 ≤ N → r < d → 1 ≤ l → l ≤ v → v ≤ N →
   let J := Finset.Icc l v
   |∑ j ∈ J.filter (fun j => j % d = r), a j| ≤
     B*Real.sqrt (1+(J.card:ℝ)/d)*Real.log N^2) ∧
 ∀ h ∈ Finset.Icc 1 N,
 (∑ x ∈ Finset.Icc 1 (N+h), (∑ j ∈ Finset.range h,
   if x-j ∈ Finset.Icc 1 N then a (x-j) else 0)^2) ≤
 B*h*N*(Real.log (2*(N:ℝ)/h))^2
let S := fun (N : ℕ) (a : ℕ → ℝ) =>
 ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 (N-i), a i * a j
let C := fun (N : ℕ) (a : ℕ → ℝ) (s k : ℕ) =>
 (∑ i ∈ Finset.Icc 1 (N-k), ((2*(i:ℝ)+k)/(2*N))^s * a i * a (i+k))/(N:ℝ)
∃ B c : ℝ, 0 < B ∧ 0 < c ∧ ∃ t : ℕ → ℕ, StrictMono t ∧ ∃ a b : ℕ → ℕ → ℝ,
 (∀ n, 3 ≤ t n ∧ ok B (t n) (a n) ∧ ok B (t n) (b n) ∧
  c*(t n:ℝ)*(Real.log (t n))^3 ≤ |S (t n) (a n)-S (t n) (b n)|) ∧
 ∀ s D : ℕ, 1 ≤ D → ∃ M : ℝ, 0 < M ∧ ∀ n, ∀ k < t n,
 |C (t n) (a n) s k-C (t n) (b n) s k| ≤ M/(t n:ℝ)^D) := by
  exact ⟨256, 1/(128*14^3), by norm_num, by norm_num, JT08.families⟩
