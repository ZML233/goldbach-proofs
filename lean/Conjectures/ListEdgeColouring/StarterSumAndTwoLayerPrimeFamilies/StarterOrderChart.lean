import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.StarterSigns

open scoped Classical BigOperators
open Finset

namespace StarterResearch

theorem cross_mono_chart
    {V W E F : Type} [Fintype E] {n N : ℕ}
    (g : E→Sym2 V) (h : F→Sym2 W) (o : Fin n ↪ V) (O : Fin N ↪ W)
    (eMap : E ↪ F) (f : Fin n → Fin N) (hf : StrictMono f)
    (hl : LecCross.Loop g) (ho : univ.map o = LecCross.Act g univ)
    (hChart : ∀ e i j, g e = s(o i,o j) → h (eMap e) = s(O (f i),O (f j)))
    (P : Finset E) :
    LecCross.Cross h O (P.map eMap) ↔ LecCross.Cross g o P := by
  constructor
  · rintro ⟨a,b,c,d,hab,hbc,hcd,e,he,z,hz,hE,hZ⟩
    obtain ⟨e',he',rfl⟩ := mem_map.mp he
    obtain ⟨z',hz',rfl⟩ := mem_map.mp hz
    obtain ⟨i,k,hik,hI⟩ := LecCross.bd hl ho (mem_univ e')
    obtain ⟨j,l,hjl,hJ⟩ := LecCross.bd hl ho (mem_univ z')
    obtain ⟨ha,hc⟩ := LecCross.ord_inj (hab.trans hbc) (hf hik) (hE.symm.trans (hChart _ _ _ hI))
    obtain ⟨hb,hd⟩ := LecCross.ord_inj (hbc.trans hcd) (hf hjl) (hZ.symm.trans (hChart _ _ _ hJ))
    rw [ha,hb] at hab
    rw [hb,hc] at hbc
    rw [hc,hd] at hcd
    exact ⟨i,j,k,l,hf.lt_iff_lt.mp hab,hf.lt_iff_lt.mp hbc,hf.lt_iff_lt.mp hcd,e',he',z',hz',hI,hJ⟩
  · rintro ⟨a,b,c,d,hab,hbc,hcd,e,he,z,hz,hE,hZ⟩
    exact ⟨f a,f b,f c,f d,hf hab,hf hbc,hf hcd,eMap e,mem_map.mpr ⟨e,he,rfl⟩,
      eMap z,mem_map.mpr ⟨z,hz,rfl⟩,hChart _ _ _ hE,hChart _ _ _ hZ⟩

theorem ms_mono_chart
    {V W E F : Type} [Fintype E] {n N : ℕ}
    (g : E→Sym2 V) (h : F→Sym2 W) (o : Fin n ↪ V) (O : Fin N ↪ W)
    (eMap : E ↪ F) (f : Fin n → Fin N) (hf : StrictMono f)
    (hl : LecCross.Loop g) (ho : univ.map o = LecCross.Act g univ)
    (hChart : ∀ e i j, g e = s(o i,o j) → h (eMap e) = s(O (f i),O (f j)))
    (P : Finset E) :
    LecCross.MS h O (P.map eMap) = LecCross.MS g o P := by
  unfold LecCross.MS
  exact congrArg (fun k : ℕ => (-1 : ℤ)^k)
    (powerset_filter_map_card P eMap 2 (LecCross.Cross h O) (LecCross.Cross g o)
      (cross_mono_chart g h o O eMap f hf hl ho hChart))

theorem ms_rotate_last_to_first
    {V E : Type} {n : ℕ} (hn : Odd n) (g : E→Sym2 V) (S M : Finset E)
    (o : Fin (n+1) ↪ V) (hl : LecCross.Loop g) (ho : univ.map o = LecCross.Act g S)
    (hm : LecCross.PM g S M) :
    LecCross.MS g ((finRotate (n+1))⁻¹.toEmbedding.trans o) M = LecCross.MS g o M := by
  let π := finRotate (n+1)
  let j₀ := Fin.last n
  have hI (e : E) (he : e∈M) : LecCross.Inv g o π e ↔ o j₀∈g e := by
    obtain ⟨i,j,hij,hE⟩ := LecCross.bd hl ho (hm.1 he)
    rw [LecCross.inv_eq g o π hij hE,hE,Sym2.mem_iff]
    have hi : i ≠ j₀ := by
      intro h
      rw [h] at hij
      exact (Fin.le_last j).not_gt hij
    have hI : o j₀ ≠ o i := o.injective.ne hi.symm
    simp only [hI,false_or,o.injective.eq_iff]
    change (finRotate (n+1) j).val < (finRotate (n+1) i).val ↔ j₀ = j
    rw [coe_finRotate_of_ne_last hi]
    by_cases hj : j = j₀
    · rw [hj]
      simp [j₀,finRotate_last]
    · rw [coe_finRotate_of_ne_last hj]
      have hh : i.val<j.val := hij
      have hk : j₀ ≠ j := Ne.symm hj
      simp [hk]
      omega
  have hF : M.filter (LecCross.Inv g o π) = LecCross.Star g M (o j₀) :=
    Finset.filter_congr hI
  have hSC : (LecCross.Star g M (o j₀)).card = 1 :=
    LecCross.star_single hm (LecCross.active ho j₀)
  have hR : (Equiv.Perm.sign π : ℤ) = -1 := by
    have hQ : Equiv.Perm.sign π = -1 := by
      change Equiv.Perm.sign (finRotate (n+1)) = -1
      rw [sign_finRotate,Nat.add_sub_cancel,Odd.neg_one_pow hn]
    simp [hQ]
  rw [LecCross.ms_move hl ho π hm,hR,LecCross.σ,hF,hSC]
  ring


end StarterResearch
