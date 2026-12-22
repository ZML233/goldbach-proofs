import Conjectures.TriangleLogSaving.J05.Packets

namespace JFive
open Finset
open scoped Classical
noncomputable section

lemma bundle_card (i b) : (bundle i b).card ≤ 2 := by
  unfold bundle
  split
  · exact (card_insert_le _ _).trans (by simp)
  · simp

lemma four_rows {n : ℕ} (hn : 951 ≤ n) (rk : rankTest n) (d : ℕ → ℝ)
    {i j k e : ℕ} (hi : i < n+4) (hj : j < n+4) (hk : k < n+4)
    (ij : kind i < kind j) (jk : kind j < kind k)
    (p : matched n i j) (q : matched n i k) (r : matched n j k)
    (b : ℕ → Bool) (bd : ∀ a, b a = true → 179 ≤ a)
    (eq : ∀ a, b a = true → read n a d = read n (par a) d)
    (cover : ∀ a < n+4, a ≠ e → read n a d ≠ 0 →
      a ∈ (bundle i (b i) ∪ bundle j (b j) ∪ bundle k (b k))) :
    ∀ a < n+4, read n a d = 0 := by
  let X := bundle i (b i)
  let Y := bundle j (b j)
  let Z := bundle k (b k)
  let U := X ∪ Y ∪ Z
  have XY : Disjoint X Y := bundle_sep p.1 _ _
  have XZ : Disjoint (X ∪ Y) Z := disjoint_union_left.mpr ⟨bundle_sep q.1 _ _,bundle_sep r.1 _ _⟩
  have us : U ⊆ range (n+4) :=
    union_subset (union_subset (bundle_sub hn hi _) (bundle_sub hn hj _)) (bundle_sub hn hk _)
  obtain ⟨f,hf,hfo,hf'⟩ : ∃ f < n+4, f ∉ U ∧
      ∀ a < n+4, a ∉ U → read n a d ≠ 0 → a = f := by
    by_cases ex : ∃ a < n+4, a ∉ U ∧ read n a d ≠ 0
    · obtain ⟨a,ha,an,da⟩ := ex
      have ae : a = e := by_contra fun h => an (cover a ha h da)
      exact ⟨a,ha,an,fun u hu un du => (show u = e from by_contra
        fun z => un (cover u hu z du)).trans ae.symm⟩
    have ns : ¬ range (n+4) ⊆ U := by
      intro sub
      have le := card_le_card sub
      rw [card_range] at le
      have a : U.card ≤ (X ∪ Y).card + Z.card := card_union_le _ _
      have c := card_union_le X Y
      have x : X.card ≤ 2 := bundle_card _ _
      have y : Y.card ≤ 2 := bundle_card _ _
      have z : Z.card ≤ 2 := bundle_card _ _
      omega
    obtain ⟨a,ha,an⟩ := not_subset.mp ns
    exact ⟨a,mem_range.mp ha,an,fun u hu un du => (ex ⟨u,hu,un,du⟩).elim⟩
  have fo : f ∉ X ∧ f ∉ Y ∧ f ∉ Z := by
    simp only [U,mem_union,not_or] at hfo
    exact ⟨hfo.1.1,hfo.1.2,hfo.2⟩
  have fr := rk i j k hi hj hk ij jk p q r _ _ _ (bd i) (bd j) (bd k)
    f hf fo.1 fo.2.1 fo.2.2
  have van := fr (read n i d) (read n j d) (read n k d) (read n f d) (by
    intro l
    have main : ∑ a ∈ insert f U, packetSum n d l a = 0 := by
      refine Eq.trans (sum_subset (insert_subset (mem_range.mpr hf) us) ?_)
        (check_equation (by omega) d l)
      intro a ha out
      simp only [mem_insert,not_or] at out
      have z : read n a d = 0 := by_contra (fun h => out.1 (hf' a (mem_range.mp ha) out.2 h))
      simp [packetSum,z]
    rw [sum_insert hfo] at main
    unfold U at main
    rw [sum_union XZ,sum_union XY] at main
    unfold X Y Z at main
    rw [sum_packet _ _ _ _ _ (bd i) (eq i),sum_packet _ _ _ _ _ (bd j) (eq j),
      sum_packet _ _ _ _ _ (bd k) (eq k)] at main
    unfold packetSum at main
    linarith)
  have inner (a u : ℕ) (h : u ∈ bundle a (b a)) (ha : read n a d = 0) : read n u d = 0 := by
    rcases bundle_mem h with rfl|⟨hb,rfl⟩
    · exact ha
    exact (eq a hb).symm.trans ha
  intro u hu
  by_contra bad
  by_cases inside : u ∈ U
  · rcases mem_union.mp inside with ij'|k'
    · rcases mem_union.mp ij' with i'|j'
      · exact bad (inner _ _ i' van.1)
      · exact bad (inner _ _ j' van.2.1)
    exact bad (inner _ _ k' van.2.2.1)
  exact bad ((hf' u hu inside bad).symm ▸ van.2.2.2)

lemma dense_zero {n e : ℕ} {m d : ℕ → ℝ} (hn : 951 ≤ n) (rk : rankTest n)
    (s : Signals n e m d)
    (overlap : ∀ i < n+4, ∀ j < n+4, balanced n m i → balanced n m j →
      ¬Disjoint (row n i) (row n j)) :
    ∀ x < n, d x = 0 := by
  let D := ((range (n+4)).erase e).filter fun i => read n i d ≠ 0
  have db (a : ℕ) (ha : a ∈ D) : a < n+4 ∧ balanced n m a := by
    obtain ⟨u,hv⟩ := mem_filter.mp ha
    obtain ⟨ne,bd⟩ := mem_erase.mp u
    have lt := mem_range.mp bd
    exact ⟨lt,(s.eqs a lt ne).resolve_left hv⟩
  have both (a b) (ha : a ∈ D) (hb : b ∈ D) : meet n a b := by
    obtain ⟨la,ba⟩ := db _ ha
    obtain ⟨lb,bb⟩ := db _ hb
    obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp (overlap a la b lb ba bb)
    exact ⟨x,(hit.mp hx).1,(hit.mp hx).2,(hit.mp hy).2⟩
  let S := D.filter (fun i => ∀ j ∈ D, par i = par j → j ≤ i)
  have inj : Set.InjOn par (S : Set ℕ) := by
    intro a ha b hb h
    obtain ⟨a1,a2⟩ := mem_filter.mp ha
    obtain ⟨b1,b2⟩ := mem_filter.mp hb
    exact le_antisymm (b2 a a1 h.symm) (a2 b b1 h)
  obtain ⟨R,sr,rc,rb,ra,ri⟩ := make_three hn S
    (fun i hi => (db i (mem_filter.mp hi).1).1)
    (fun i hi j hj => both _ _ (mem_filter.mp hi).1 (mem_filter.mp hj).1) inj
  let comb := fun a => decide (a ∈ S ∧ 179 ≤ a ∧ par a ∈ D)
  have bd (a) (h : comb a = true) : 179 ≤ a := (of_decide_eq_true h).2.1
  have eq (a) (h : comb a = true) : read n a d = read n (par a) d := by
    obtain ⟨ha,_,pa⟩ := of_decide_eq_true h
    exact same_read s (inside n _) (db _ (mem_filter.mp ha).1).2 (db _ pa).2
  have assign (a) (ha : a ∈ D) : ∃ r ∈ R, a ∈ bundle r (comb r) := by
    let L := D.filter fun i => par i = par a
    have haL : a ∈ L := mem_filter.mpr ⟨ha,rfl⟩
    let z := L.max' ⟨a,haL⟩
    have hz : z ∈ L := L.max'_mem _
    obtain ⟨zd,pa⟩ := mem_filter.mp hz
    have az : a ≤ z := L.le_max' _ haL
    have zs : z ∈ S := mem_filter.mpr ⟨zd,fun j hj h =>
      L.le_max' _ (mem_filter.mpr ⟨hj,h.symm.trans pa⟩)⟩
    refine ⟨z,sr zs,?_⟩
    by_cases e : a = z
    · exact e.symm ▸ self_bundle z (comb z)
    have al : a < 179 := by
      by_contra! l
      obtain ⟨x,_,ax,zx⟩ := both _ _ ha zd
      exact e (child_unique l (by omega) ax zx pa.symm)
    rw [par_top al] at pa
    have zl : 179 ≤ z := by
      by_contra! h
      exact e (pa.symm.trans (par_top h))
    have co : comb z = true := decide_eq_true ⟨zs,zl,pa.symm ▸ ha⟩
    rw [bundle,co,ite_eq_left rfl,pa]
    simp
  obtain ⟨i,j,k,t,ij,jk,p,q,r⟩ := form_three rc ra ri
  subst R
  simp only [mem_insert,mem_singleton] at rb
  apply injective_table hn
  apply four_rows hn rk d (e:=e) (i:=i) (j:=j) (k:=k)
    (rb _ (by simp)) (rb _ (by simp)) (rb _ (by simp)) ij jk p q r comb bd eq
  intro a ha ne bad
  obtain ⟨u,hu,hv⟩ := assign a (mem_filter.mpr ⟨mem_erase.mpr ⟨ne,mem_range.mpr ha⟩,bad⟩)
  simp only [mem_insert,mem_singleton] at hu
  simp only [mem_union]
  rcases hu with rfl|rfl|rfl <;> tauto

end
open Finset

theorem recover_of_rank {n : ℕ} (hn : 951 ≤ n) (rk : rankTest n)
    {e : ℕ} (w v : ℕ → ℝ)
    (hw : (∀ x ∈ range n, 0 ≤ w x) ∧ 3 ≤ ((range n).filter fun x => 0 < w x).card)
    (hv : (∀ x ∈ range n, 0 ≤ v x) ∧ 3 ≤ ((range n).filter fun x => 0 < v x).card)
    (he : ∀ i < n+4, i ≠ e → read n i w ^ 2 = read n i v ^ 2) :
    ∀ x ∈ range n, w x = v x := by
  let m := w+v
  let d := w-v
  have s : Signals n e m d := by
    constructor
    · exact fun x hx => add_nonneg (hw.1 x (mem_range.mpr hx)) (hv.1 x (mem_range.mpr hx))
    · intro x hx ne
      have a := hw.1 x (mem_range.mpr hx)
      have b := hv.1 x (mem_range.mpr hx)
      change w x - v x ≠ 0 at ne
      change 0 < w x + v x
      rcases ne.lt_or_gt with h|h <;> linarith
    · apply hw.2.trans
      apply card_le_card
      intro x hx
      obtain ⟨u,t⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨u,add_pos_of_pos_of_nonneg t (hv.1 _ u)⟩
    intro i hi ne
    have h := sq_eq_sq_iff_eq_or_eq_neg.mp (he i hi ne)
    simp only [d,m,balanced,read,mass,Pi.add_apply,Pi.sub_apply,sum_add_distrib,sum_sub_distrib] at h ⊢
    rcases h with h|h
    · left; linarith
    · right; linarith
  have zero : ∀ x < n, d x = 0 := by
    by_cases dense : ∀ i < n+4, ∀ j < n+4, balanced n m i → balanced n m j →
        ¬ Disjoint (row n i) (row n j)
    · exact dense_zero hn rk s dense
    push Not at dense
    obtain ⟨i,hi,j,hj,a,b,c⟩ := dense
    exact sparse_zero s (sparse_all hn) (sep_all hn) (fun i _ => inside _ i) hi hj a b c
  intro x hx
  exact sub_eq_zero.mp (zero x (mem_range.mp hx))
end JFive
