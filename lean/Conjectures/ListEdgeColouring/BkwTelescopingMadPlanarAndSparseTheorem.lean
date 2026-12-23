import Mathlib
import Conjectures.ListEdgeColouring.BkwBipartiteLocalDegreeList

/- SPDX-License-Identifier: Apache-2.0
The list extension argument for a minimal bad edge set and the incidence count
are adapted from the community proofs DegreeFiveLocalSumAndBipartitePeel and
DegreeFiveMadFourElimination in goldbach-proofs (ListEdgeColouring).
Here the peeling is repeated within each degree layer. Each obstructing vertex
is charged once per layer, with a triangular total bounded by its degree excess. -/
open Finset
namespace LayerCounting

lemma stepBound (t u : ℕ) (h : 1 ≤ t) (hu : t ≤ u) :
    t.choose 2 + (u - t) ≤ u.choose 2 := by
  induction u, hu using Nat.le_induction with
  | base => simp
  | succ u a ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    change t.choose 2 + (u+1-t) ≤ u + u.choose 2
    omega

lemma creditSum (m d k : ℕ) (h : d ≤ k) :
    (∑ i ∈ range m, (i + d - k - 1)) = (m+d-k-1).choose 2 := by
  induction m with
  | zero => simp [Nat.sub_eq_zero_of_le h]
  | succ m ih =>
    rw [sum_range_succ,ih]
    by_cases h0 : m+d ≤ k
    · rw [show m.succ + d - k - 1 = 0 by omega,show m+d-k-1 = 0 by omega]
      simp
    rw [show m.succ + d - k - 1 = (m+d-k-1)+1 by omega, Nat.choose_succ_succ,
      Nat.choose_one_right, add_comm]

lemma balance (m d k D : ℕ) (h : d ≤ D) (g : D ≤ k) (_a : 2*m-3 ≤ k)
    (b : (D+m-k-1).choose 2 ≤ D-m) :
    m + (∑ i ∈ range m, (i + d - k - 1)) ≤
      d + (∑ i ∈ range m, if d ≤ i then 1 else 0) := by
  have eq : (range m).filter (fun i => d ≤ i) = Ico d m := by
    ext i
    simp [and_comm]
  rw [creditSum m d k (by omega),← sum_filter,eq,sum_const,smul_eq_mul,mul_one,Nat.card_Ico]
  by_cases hg : m+d-k-1 ≤ 1
  · rw [Nat.choose_eq_zero_of_lt (show m+d-k-1 < 2 by omega)]
    omega
  have := stepBound (m+d-k-1) (D+m-k-1) (by omega) (by omega)
  omega

lemma aggregate {V : Type} (A : Finset V) (d : V → ℕ) (m k D : ℕ)
    (h : ∀ x, d x ≤ D) (g : D ≤ k) (a : 2*m-3 ≤ k)
    (b : (D+m-k-1).choose 2 ≤ D-m)
    (layers : ∀ i ∈ range m, (A.filter fun v => d v ≤ i).card ≤
      ∑ y ∈ A, (i+d y-k-1)) :
    m*A.card ≤ ∑ v ∈ A, d v := by
  have h1 := sum_le_sum (s := A) (fun v _ => balance m (d v) k D (h v) g a b)
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm A.card m,sum_add_distrib,
    sum_comm (s := A) (t := range m),sum_comm (s := A) (t := range m)] at h1
  have h2 := sum_le_sum layers
  simp only [card_filter] at h2
  omega

lemma charge {V : Type} (A : Finset V) (w : V → ℕ) (X : Finset V)
    (r : V → V → Prop) [DecidableRel r]
    (cut : ∀ U ⊆ X, U.Nonempty → ∃ y ∈ A,
      (U.filter (r y)).Nonempty ∧ (U.filter (r y)).card ≤ w y) :
    X.card ≤ ∑ y ∈ A, w y := by
  classical
  suffices aux : ∀ B ⊆ A, ∀ U ⊆ X,
      (∀ y ∈ A, y ∉ B → ∀ x ∈ U, ¬ r y x) → U.card ≤ ∑ y ∈ B, w y from
    aux _ (Subset.refl A) _ (Subset.refl X) (by intro y hy no; exact (no hy).elim)
  intro B
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    intro hb U hu skip
    rcases U.eq_empty_or_nonempty with rfl|hne
    · simp
    obtain ⟨y,hy,⟨x,hx⟩,hw⟩ := cut U hu hne
    have hB : y ∈ B := by
      by_contra no
      exact skip y hy no x (mem_filter.mp hx).1 (mem_filter.mp hx).2
    have h' := ih (B.erase y) (erase_ssubset hB) ((erase_subset _ _).trans hb)
      (U.filter fun v => ¬ r y v) ((filter_subset _ _).trans hu) (by
        intro z hz no v hv
        by_cases e : z = y
        · exact e.symm ▸ (mem_filter.mp hv).2
        · exact skip z hz (fun h => no (mem_erase.mpr ⟨e,h⟩)) v (mem_filter.mp hv).1)
    rw [← add_sum_erase B w hB,← card_filter_add_card_filter_not (r y)]
    exact Nat.add_le_add hw h'

end LayerCounting

set_option maxHeartbeats 3500000 in
theorem Conjectures.ListEdgeColouring.BkwTelescopingMadPlanarAndSparseTheorem : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Lists : Type := E → Finset ℕ
    let Color : Type := E → ℕ
    let Loop : Prop := ∀ e, ¬ (ends e).IsDiag
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Proper : SetE → Color → Prop := fun S c => ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f
    let Fits : SetE → Lists → Color → Prop := fun S L c => Proper S c ∧ ∀ e ∈ S, c e ∈ L e
    let Sol : SetE → Lists → Prop := fun S L => ∃ c, Fits S L c
    let Exact : SetE → ℕ → Lists → Prop := fun S k L => ∀ e ∈ S, (L e).card = k
    let Star : SetE → V → SetE := fun S v => S.filter (fun e => v ∈ ends e)
    let DegBound : SetE → ℕ → Prop := fun S k => ∀ v : V, (Star S v).card ≤ k
    let ActV : SetE → Finset V := fun S => S.biUnion (fun e => (ends e).toFinset)
    let MadLt : SetE → ℕ → Prop := fun S M =>
      ∀ T ⊆ S, T.Nonempty → 2 * T.card < M * (ActV T).card
    (Loop →
      (∀ (S : SetE) (L : Lists) (M Δ k : ℕ),
        3 ≤ M → M ≤ Δ → Δ ≤ k → 2 * M - 3 ≤ k →
        Nat.choose (Δ + M - k - 1) 2 ≤ Δ - M →
        DegBound S Δ → MadLt S M → Exact S k L → Sol S L) ∧
      (∀ (S : SetE) (L : Lists) (Δ : ℕ),
        DegBound S Δ → MadLt S 6 →
        (12 ≤ Δ → Exact S (Δ + 1) L → Sol S L) ∧
        (16 ≤ Δ → Exact S Δ L → Sol S L)) ∧
      (∀ (S : SetE) (L : Lists) (Δ : ℕ),
        DegBound S Δ → MadLt S 4 →
        (5 ≤ Δ → Exact S (Δ + 1) L → Sol S L) ∧
        (7 ≤ Δ → Exact S Δ L → Sol S L)) ∧
      (∀ (S : SetE) (L : Lists) (Δ : ℕ),
        DegBound S Δ → MadLt S 3 →
        (3 ≤ Δ → Exact S (Δ + 1) L → Sol S L) ∧
        (4 ≤ Δ → Exact S Δ L → Sol S L)))) := by
  classical
  intro V E _ ends SetE Lists Color Loop Adj Proper Fits Sol Exact Star DegBound ActV MadLt hloop
  have main (S₀ : SetE) (L : Lists) (M Δ k : ℕ)
      (hM : 3 ≤ M) (hMD : M ≤ Δ) (hD : Δ ≤ k) (hk : 2*M-3 ≤ k)
      (hc : (Δ+M-k-1).choose 2 ≤ Δ-M)
      (deg : DegBound S₀ Δ) (sparse : MadLt S₀ M) (lists : Exact S₀ k L) :
      Sol S₀ L := by
    by_contra no
    have bad : ∃ n : ℕ, ∃ S : Finset E, S ⊆ S₀ ∧ ¬ Sol S L ∧ S.card = n :=
      ⟨_, S₀, Finset.Subset.refl _, no, rfl⟩
    obtain ⟨S, sub, hbad, size⟩ := Nat.find_spec bad
    have hmin : ∀ R ⊆ S, R.card < S.card → Sol R L := by
      intro R hr lt
      by_contra n
      have h := Nat.find_min' bad ⟨R, hr.trans sub, n, rfl⟩
      omega
    have degree : DegBound S Δ := fun v =>
      (Finset.card_le_card (show Star S v ⊆ Star S₀ v from
        Finset.filter_subset_filter _ sub)).trans (deg v)
    have hexact : Exact S k L := fun e he => lists e (sub he)
    have hneS : S.Nonempty := by
      by_contra! empty
      apply hbad
      refine ⟨fun _ => 0, ?_, ?_⟩
      · intro e he; exact (Finset.notMem_empty e (empty ▸ he)).elim
      · intro e he; exact (Finset.notMem_empty e (empty ▸ he)).elim
    let Bip : SetE → Prop := fun S => ∃ p : V → Bool, ∀ e ∈ S, ∀ u ∈ ends e, ∀ v ∈ ends e, u ≠ v → p u ≠ p v
    let BKWRed : SetE → Prop := fun S =>
      ∃ F ⊆ S, F.Nonempty ∧ Bip F ∧
        ∀ e ∈ F, ∀ u v, ends e = s(u, v) →
          (Star S u).card + (Star (S \ F) v).card ≤ k ∧
          (Star S v).card + (Star (S \ F) u).card ≤ k
    have active {e : E} {v : V} (he : e ∈ S) (hv : v ∈ ends e) : v ∈ ActV S :=
      Finset.mem_biUnion.mpr ⟨e, he, Sym2.mem_toFinset.mpr hv⟩
    have glue (F : SetE) (c d : Color) (hc : Fits (S \ F) L c) (hd : Fits F L d)
        (hcross : ∀ e ∈ F, ∀ f ∈ S \ F, Adj e f → d e ≠ c f) : False := by
      apply hbad
      refine ⟨fun e => if e ∈ F then d e else c e, ?_, ?_⟩
      · intro e he f hf hef
        dsimp only
        split <;> split
        · exact hd.1 e ‹_› f ‹_› hef
        · exact hcross e ‹_› f (Finset.mem_sdiff.mpr ⟨hf, ‹_›⟩) hef
        · obtain ⟨hne, v, he', hf'⟩ := hef
          exact Ne.symm (hcross f ‹_› e (Finset.mem_sdiff.mpr ⟨he, ‹_›⟩)
            ⟨hne.symm, v, hf', he'⟩)
        · exact hc.1 e (Finset.mem_sdiff.mpr ⟨he, ‹_›⟩) f
            (Finset.mem_sdiff.mpr ⟨hf, ‹_›⟩) hef
      · intro e he
        dsimp only
        split
        · exact hd.2 e ‹_›
        · exact hc.2 e (Finset.mem_sdiff.mpr ⟨he, ‹_›⟩)
    have outside (F : SetE) (hF : F ⊆ S) (hne : F.Nonempty) : Sol (S \ F) L := by
      apply hmin _ Finset.sdiff_subset
      have h := Finset.card_sdiff_add_card_eq_card hF
      have hp := Finset.card_pos.mpr hne
      omega
    have splitStar (F : SetE) (hF : F ⊆ S) (x : V) :
        (Star (S \ F) x).card + (Star F x).card = (Star S x).card := by
      have sub : Star F x ⊆ Star S x := by
        intro e he
        exact Finset.mem_filter.mpr ⟨hF (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2⟩
      have eq : Star (S \ F) x = Star S x \ Star F x := by
        ext e
        constructor
        · intro he
          obtain ⟨hes, hev⟩ := Finset.mem_filter.mp he
          obtain ⟨hs, hf⟩ := Finset.mem_sdiff.mp hes
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hs, hev⟩,
            fun h => hf (Finset.mem_filter.mp h).1⟩
        · intro he
          obtain ⟨hes, hef⟩ := Finset.mem_sdiff.mp he
          obtain ⟨hs, hev⟩ := Finset.mem_filter.mp hes
          exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hs,
            fun h => hef (Finset.mem_filter.mpr ⟨h, hev⟩)⟩, hev⟩
      rw [eq, Finset.card_sdiff_add_card_eq_card sub]
    have irreducible : ¬ BKWRed S := by
      rintro ⟨F, hF, hne, hbip, hbound⟩
      obtain ⟨c, hc⟩ := outside F hF hne
      let forbidden (e : E) := ((S \ F).filter (fun f => Adj e f)).image c
      let Mx : Lists := fun e => L e \ forbidden e
      have hM (e : E) (he : e ∈ F) (r t : V) (hrt : ends e = s(r, t)) :
          max (Star F r).card (Star F t).card ≤ (Mx e).card := by
        have bound : (forbidden e).card ≤ (Star (S \ F) r).card + (Star (S \ F) t).card := by
          refine Finset.card_image_le.trans (le_trans (Finset.card_le_card ?_)
            (Finset.card_union_le (Star (S \ F) r) (Star (S \ F) t)))
          intro f hf
          obtain ⟨hf', _, x, hx, hx'⟩ := Finset.mem_filter.mp hf
          rw [hrt] at hx
          rcases Sym2.mem_iff.mp hx with rfl | rfl
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hf', hx'⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf', hx'⟩)
        apply le_trans _ (Finset.le_card_sdiff (forbidden e) (L e))
        rw [hexact e (hF he)]
        obtain ⟨h1, h2⟩ := hbound e he r t hrt
        have h3 := splitStar F hF r
        have h4 := splitStar F hF t
        omega
      obtain ⟨d, hd, hd'⟩ := Conjectures.ListEdgeColouring.BkwBipartiteLocalDegreeList
        V E ends hloop F Mx hbip hM
      apply glue F c d hc ⟨hd, fun e he => (Finset.mem_sdiff.mp (hd' e he)).1⟩
      intro e he f hf hef heq
      exact (Finset.mem_sdiff.mp (hd' e he)).2
        (Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨hf, hef⟩, heq.symm⟩)
    have endpoint : ∀ e ∈ S, ∀ r t, ends e = s(r,t) →
        k+2 ≤ (Star S r).card + (Star S t).card := by
      intro e he r t hrt
      by_contra hsmall
      apply irreducible
      have hsub : ({e} : SetE) ⊆ S := Finset.singleton_subset_iff.mpr he
      refine ⟨{e}, hsub, Finset.singleton_nonempty e, ?_, ?_⟩
      · refine ⟨fun z => decide (z = r), ?_⟩
        intro f hf i hi j hj hne
        have ef := Finset.mem_singleton.mp hf
        subst f
        rw [hrt] at hi hj
        rcases Sym2.mem_iff.mp hi with hi | hi <;> rcases Sym2.mem_iff.mp hj with hj | hj
        · exact (hne (hi.trans hj.symm)).elim
        · have hn : j ≠ r := fun h => hne (hi.trans h.symm)
          simp [hi, hn]
        · have hn : i ≠ r := fun h => hne (h.trans hj.symm)
          simp [hj, hn]
        · exact (hne (hi.trans hj.symm)).elim
      · intro f hf x y hxy
        have ef := Finset.mem_singleton.mp hf
        subst f
        have hx := splitStar {e} hsub x
        have hy := splitStar {e} hsub y
        have hx' : 0 < (Star {e} x).card := Finset.card_pos.mpr
          ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self e, hxy.symm ▸ Sym2.mem_mk_left x y⟩⟩
        have hy' : 0 < (Star {e} y).card := Finset.card_pos.mpr
          ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self e, hxy.symm ▸ Sym2.mem_mk_right x y⟩⟩
        rcases Sym2.eq_iff.mp (hrt.symm.trans hxy) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have incidences (T : Finset E) (U : Finset V) :
        ∑ v ∈ U, (Star T v).card = ∑ e ∈ T, (U.filter (fun v => v ∈ ends e)).card := by
      simp only [Star, Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
    let d (v : V) := (Star S v).card
    have degrees : (∑ v ∈ ActV S, d v) = 2 * S.card := by
      refine (incidences S (ActV S)).trans ?_
      calc
        _ = ∑ _e ∈ S, (2 : ℕ) := by
          refine Finset.sum_congr rfl fun e he => ?_
          have h : (ActV S).filter (fun v => v ∈ ends e) = (ends e).toFinset := by
            ext v
            rw [Finset.mem_filter, Sym2.mem_toFinset]
            exact ⟨And.right, fun hv => ⟨active he hv, hv⟩⟩
          rw [h, Sym2.card_toFinset_of_not_isDiag _ (hloop e)]
        _ = 2 * S.card := by simp [Nat.mul_comm]
    have layers (i : ℕ) (hi : i ∈ range M) :
        ((ActV S).filter fun v => d v ≤ i).card ≤
        ∑ y ∈ ActV S, (i+d y-k-1) := by
      have il := mem_range.mp hi
      let R := fun y x : V => ∃ e ∈ S, ends e = s(x,y)
      apply LayerCounting.charge (ActV S) (fun y => i+d y-k-1) _ R
      intro U hu hU
      have low {x : V} (hx : x ∈ U) : d x ≤ i := (mem_filter.mp (hu hx)).2
      have apart {x y : V} (hx : x ∈ U) (hr : R y x) : y ∉ U := by
        intro hy
        obtain ⟨e,he,eq⟩ := hr
        have hh : k+2 ≤ d x + d y := endpoint e he x y eq
        have := low hx
        have := low hy
        omega
      let F := S.filter fun e => ∃ x ∈ U, x ∈ ends e
      have subF : F ⊆ S := filter_subset _ _
      have neF : F.Nonempty := by
        obtain ⟨x,hx⟩ := hU
        obtain ⟨e,he,h⟩ := mem_biUnion.mp (mem_filter.mp (hu hx)).1
        exact ⟨e,mem_filter.mpr ⟨he,x,hx,Sym2.mem_toFinset.mp h⟩⟩
      have sides {e : E} (he : e ∈ F) {u v : V} (eq : ends e = s(u,v)) :
          (u ∈ U ∧ v ∉ U) ∨ (v ∈ U ∧ u ∉ U) := by
        obtain ⟨hes,x,hx,hxe⟩ := mem_filter.mp he
        rw [eq,Sym2.mem_iff] at hxe
        rcases hxe with rfl|rfl
        · exact .inl ⟨hx,apart hx ⟨e,hes,eq⟩⟩
        · exact .inr ⟨hx,apart hx ⟨e,hes,eq.trans (Sym2.eq_swap ..)⟩⟩
      by_contra noCut
      apply irreducible
      refine ⟨F,subF,neF,?_,?_⟩
      · refine ⟨fun x => decide (x ∈ U),?_⟩
        intro e he u h1 v h2 ne
        have h := sides he ((Sym2.mem_and_mem_iff ne).mp ⟨h1,h2⟩)
        rcases h with ⟨hu',hv'⟩|⟨hv',hu'⟩ <;> simp [hu',hv']
      have ok (x y : V) (hx : x ∈ U) (hr : R y x) :
          (Star S x).card + (Star (S \ F) y).card ≤ k ∧
          (Star S y).card + (Star (S \ F) x).card ≤ k := by
        obtain ⟨e,he,eq⟩ := hr
        have hy : y ∈ ActV S := active he (eq.symm ▸ Sym2.mem_mk_right x y)
        have touch : (U.filter (R y)).Nonempty :=
          ⟨x,mem_filter.mpr ⟨hx,e,he,eq⟩⟩
        have ht : i+d y-k-1 < (U.filter (R y)).card :=
          lt_of_not_ge (fun h => noCut ⟨y,hy,touch,h⟩)
        have cnt : (U.filter (R y)).card ≤ (Star F y).card := by
          have edge (z : V) (hz : z ∈ U.filter (R y)) :
              ∃ f ∈ Star F y, ends f = s(z,y) := by
            obtain ⟨hz',f,hf,heq⟩ := mem_filter.mp hz
            exact ⟨f,mem_filter.mpr ⟨mem_filter.mpr ⟨hf,z,hz',heq.symm ▸
              Sym2.mem_mk_left z y⟩,heq.symm ▸ Sym2.mem_mk_right z y⟩,heq⟩
          choose f hf hf' using edge
          apply card_le_card_of_injOn (fun z => if h : z ∈ U.filter (R y) then f z h else e)
          · intro z hz
            change _ ∈ Star F y
            dsimp only
            rw [dite_eq_left (show z ∈ U.filter (R y) from hz)]
            exact hf z hz
          · intro z hz w hw hzw
            dsimp only at hzw
            rw [dite_eq_left (show z ∈ U.filter (R y) from hz),
                dite_eq_left (show w ∈ U.filter (R y) from hw)] at hzw
            have same := (hf' z hz).symm.trans ((congrArg ends hzw).trans (hf' w hw))
            rcases Sym2.eq_iff.mp same with ⟨a,_⟩|⟨a,b⟩
            · exact a
            · exact a.trans b
        have zero : Star (S \ F) x = ∅ := by
          apply eq_empty_of_forall_notMem
          intro f hf
          obtain ⟨hs,hxf⟩ := mem_filter.mp hf
          obtain ⟨hs',nf⟩ := mem_sdiff.mp hs
          exact nf (mem_filter.mpr ⟨hs',x,hx,hxf⟩)
        have lx := low hx
        have sy := splitStar F subF y
        have dy : d y ≤ Δ := degree y
        rw [zero,card_empty]
        unfold d at lx dy ht
        omega
      intro e he u v eq
      rcases sides he eq with h|h
      · exact ok u v h.1 ⟨e,subF he,eq⟩
      · exact (ok v u h.1 ⟨e,subF he,eq.trans (Sym2.eq_swap ..)⟩).symm
    have bound := LayerCounting.aggregate (ActV S) d M k Δ degree hD hk hc layers
    rw [degrees] at bound
    exact (sparse S sub hneS).not_ge bound
  refine ⟨main,?_,?_,?_⟩
  · intro S L Δ deg sparse
    constructor
    · intro h ex
      refine main S L 6 Δ (Δ+1) (by omega) (by omega) (by omega) (by omega) ?_ deg sparse ex
      rw [show Δ+6-(Δ+1)-1 = 4 by omega]
      norm_num [Nat.choose] <;> omega
    · intro h ex
      refine main S L 6 Δ Δ (by omega) (by omega) le_rfl (by omega) ?_ deg sparse ex
      rw [show Δ+6-Δ-1 = 5 by omega]
      norm_num [Nat.choose] <;> omega
  · intro S L Δ deg sparse
    constructor
    · intro h ex
      refine main S L 4 Δ (Δ+1) (by omega) (by omega) (by omega) (by omega) ?_ deg sparse ex
      rw [show Δ+4-(Δ+1)-1 = 2 by omega]
      norm_num [Nat.choose] <;> omega
    · intro h ex
      refine main S L 4 Δ Δ (by omega) (by omega) le_rfl (by omega) ?_ deg sparse ex
      rw [show Δ+4-Δ-1 = 3 by omega]
      norm_num [Nat.choose] <;> omega
  · intro S L Δ deg sparse
    constructor
    · intro h ex
      refine main S L 3 Δ (Δ+1) (by omega) (by omega) (by omega) (by omega) ?_ deg sparse ex
      rw [show Δ+3-(Δ+1)-1 = 1 by omega]
      norm_num [Nat.choose] <;> omega
    · intro h ex
      refine main S L 3 Δ Δ (by omega) (by omega) le_rfl (by omega) ?_ deg sparse ex
      rw [show Δ+3-Δ-1 = 2 by omega]
      norm_num [Nat.choose] <;> omega
