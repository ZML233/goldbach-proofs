import Mathlib
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Trails
import Mathlib.Data.Finset.Sort
import Conjectures.AntimagicGraphs.RegularGraphsComplete.Euler
import Conjectures.AntimagicGraphs.UniformSubdivisionsRegularAndHighMinDeg

namespace BoxAG
open UniformAG SimpleGraph Finset
variable {W V : Type}
def xe (z : W × Sym2 V) : Sym2 (W × V) := z.2.map fun v => (z.1,v)
def ye (z : V × Sym2 W) : Sym2 (W × V) := z.2.map fun w => (w,z.1)

theorem xe_inj : Function.Injective (@xe W V) := by
  rintro ⟨w,e⟩ ⟨u,f⟩ h
  induction e using Sym2.inductionOn with
  | _ a b =>
    induction f using Sym2.inductionOn with
    | _ c d =>
      simp only [xe,Sym2.map_mk,Sym2.eq_iff,Prod.mk.injEq] at h ⊢
      tauto

theorem ye_inj : Function.Injective (@ye W V) := by
  rintro ⟨w,e⟩ ⟨u,f⟩ h
  induction e using Sym2.inductionOn with
  | _ a b =>
    induction f using Sym2.inductionOn with
    | _ c d =>
      simp only [ye,Sym2.map_mk,Sym2.eq_iff,Prod.mk.injEq] at h ⊢
      tauto

theorem apart {G : SimpleGraph V} (w : W) (v : V) {e : Sym2 V} (he : e ∈ G.edgeSet)
    (f : Sym2 W) : xe (w,e) ≠ ye (v,f) := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    have ne : a ≠ b := (show G.Adj a b from he).ne
    induction f using Sym2.inductionOn with
    | _ c d =>
      simp only [xe,ye,Sym2.map_mk,Ne,Sym2.eq_iff,Prod.mk.injEq]
      grind

theorem full (H : SimpleGraph W) (G : SimpleGraph V) [Fintype W] [Fintype V]
    [DecidableEq W] [DecidableEq V] [DecidableRel H.Adj] [DecidableRel G.Adj]
    [DecidableRel (H.boxProd G).Adj] :
    (H.boxProd G).edgeFinset = (univ ×ˢ G.edgeFinset).image xe ∪
       (univ ×ˢ H.edgeFinset).image ye := by
  ext e
  constructor
  · intro he
    induction e using Sym2.inductionOn with
    | _ a b =>
      rcases a with ⟨w,v⟩
      rcases b with ⟨u,t⟩
      have adj : (H.boxProd G).Adj (w,v) (u,t) := mem_edgeFinset.mp he
      simp only [boxProd_adj] at adj
      rcases adj with ⟨h,rfl⟩|⟨h,rfl⟩
      · exact mem_union_right _ (mem_image.mpr ⟨(v,s(w,u)),mem_product.mpr
          ⟨mem_univ _,mem_edgeFinset.mpr h⟩,rfl⟩)
      · exact mem_union_left _ (mem_image.mpr ⟨(w,s(v,t)),mem_product.mpr
          ⟨mem_univ _,mem_edgeFinset.mpr h⟩,rfl⟩)
  · intro he
    rcases mem_union.mp he with h|h
    · obtain ⟨⟨w,x⟩,hx,rfl⟩ := mem_image.mp h
      have a := mem_edgeFinset.mp (mem_product.mp hx).2
      apply mem_edgeFinset.mpr
      induction x using Sym2.inductionOn with
      | _ i j => exact boxProd_adj_right.mpr a
    · obtain ⟨⟨v,x⟩,hx,rfl⟩ := mem_image.mp h
      have a := mem_edgeFinset.mp (mem_product.mp hx).2
      apply mem_edgeFinset.mpr
      induction x using Sym2.inductionOn with
      | _ i j => exact boxProd_adj_left.mpr a

theorem around (H : SimpleGraph W) (G : SimpleGraph V) [Fintype W] [Fintype V]
    [DecidableEq W] [DecidableEq V] [DecidableRel H.Adj] [DecidableRel G.Adj]
    [DecidableRel (H.boxProd G).Adj] (w : W) (v : V) :
    (H.boxProd G).incidenceFinset (w,v) =
      (G.incidenceFinset v).image (fun e => xe (w,e)) ∪
      (H.incidenceFinset w).image (fun e => ye (v,e)) := by
  ext e
  rw [mem_incidenceFinset]
  change (e ∈ (H.boxProd G).edgeSet ∧ (w,v) ∈ e) ↔ _
  rw [← mem_edgeFinset, full]
  constructor
  · rintro ⟨he,hm⟩
    rcases mem_union.mp he with h|h
    · obtain ⟨⟨a,x⟩,hx,rfl⟩ := mem_image.mp h
      obtain ⟨t,ht,eq⟩ := Sym2.mem_map.mp hm
      change (a,t) = (w,v) at eq
      cases eq
      exact mem_union_left _ (mem_image.mpr ⟨x,mem_incidenceFinset.mpr
        ⟨mem_edgeFinset.mp (mem_product.mp hx).2,ht⟩,rfl⟩)
    · obtain ⟨⟨a,x⟩,hx,rfl⟩ := mem_image.mp h
      obtain ⟨t,ht,eq⟩ := Sym2.mem_map.mp hm
      change (t,a) = (w,v) at eq
      cases eq
      exact mem_union_right _ (mem_image.mpr ⟨x,mem_incidenceFinset.mpr
        ⟨mem_edgeFinset.mp (mem_product.mp hx).2,ht⟩,rfl⟩)
  · intro he
    rcases mem_union.mp he with h|h
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      obtain ⟨a,b⟩ := mem_incidenceFinset.mp hx
      exact ⟨mem_union_left _ (mem_image.mpr ⟨(w,x),mem_product.mpr
        ⟨mem_univ _,mem_edgeFinset.mpr a⟩,rfl⟩),Sym2.mem_map.mpr ⟨v,b,rfl⟩⟩
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      obtain ⟨a,b⟩ := mem_incidenceFinset.mp hx
      exact ⟨mem_union_right _ (mem_image.mpr ⟨(v,x),mem_product.mpr
        ⟨mem_univ _,mem_edgeFinset.mpr a⟩,rfl⟩),Sym2.mem_map.mpr ⟨w,b,rfl⟩⟩
theorem mk (H : SimpleGraph W) (G : SimpleGraph V) [Fintype W] [Fintype V]
    [DecidableEq W] [DecidableEq V] [DecidableRel H.Adj] [DecidableRel G.Adj]
    [DecidableRel (H.boxProd G).Adj] (X : W → Sym2 V → ℕ) (Y : V → Sym2 W → ℕ)
    (hb : ∀ w e, e ∈ G.edgeSet → 1 ≤ X w e ∧ X w e ≤ Fintype.card W * G.edgeFinset.card + Fintype.card V * H.edgeFinset.card)
    (hc : ∀ v e, e ∈ H.edgeSet → 1 ≤ Y v e ∧ Y v e ≤ Fintype.card W * G.edgeFinset.card + Fintype.card V * H.edgeFinset.card)
    (xi : ∀ w e u f, e ∈ G.edgeSet → f ∈ G.edgeSet → X w e = X u f → w = u ∧ e = f)
    (yi : ∀ v e u f, e ∈ H.edgeSet → f ∈ H.edgeSet → Y v e = Y u f → v = u ∧ e = f)
    (sep : ∀ w e v f, e ∈ G.edgeSet → f ∈ H.edgeSet → X w e ≠ Y v f)
    (inj : Function.Injective (fun p : W × V =>
      (∑ e ∈ G.incidenceFinset p.2, X p.1 e) + ∑ e ∈ H.incidenceFinset p.1, Y p.2 e)) :
    AM (H.boxProd G) := by
  classical
  let A := (univ ×ˢ G.edgeFinset).image (@xe W V)
  let B := (univ ×ˢ H.edgeFinset).image (@ye W V)
  have dis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro e a b
    obtain ⟨⟨w,x⟩,hx,rfl⟩ := mem_image.mp a
    obtain ⟨⟨v,y⟩,_,eq⟩ := mem_image.mp b
    exact apart w v (mem_edgeFinset.mp (mem_product.mp hx).2) y eq.symm
  have card : (H.boxProd G).edgeFinset.card =
      Fintype.card W * G.edgeFinset.card + Fintype.card V * H.edgeFinset.card := by
    rw [full,card_union_of_disjoint dis,card_image_of_injective _ xe_inj,
      card_image_of_injective _ ye_inj,card_product,card_product,card_univ,card_univ]
  let P := Function.extend xe (fun z : W × Sym2 V => X z.1 z.2) (fun _ => 0)
  let Q := Function.extend ye (fun z : V × Sym2 W => Y z.1 z.2) (fun _ => 0)
  let F := fun e => if e ∈ A then P e else Q e
  have ax (w : W) {x : Sym2 V} (hx : x ∈ G.edgeSet) : F (xe (w,x)) = X w x := by
    have h : xe (w,x) ∈ A := mem_image.mpr ⟨(w,x),mem_product.mpr
      ⟨mem_univ _,mem_edgeFinset.mpr hx⟩,rfl⟩
    rw [show F (xe (w,x)) = P (xe (w,x)) from ite_eq_left h]
    exact xe_inj.extend_apply _ _ _
  have ay (v : V) {x : Sym2 W} (hx : x ∈ H.edgeSet) : F (ye (v,x)) = Y v x := by
    have h : ye (v,x) ∈ B := mem_image.mpr ⟨(v,x),mem_product.mpr
      ⟨mem_univ _,mem_edgeFinset.mpr hx⟩,rfl⟩
    have h' : ye (v,x) ∉ A := fun a => Finset.disjoint_left.mp dis a h
    rw [show F (ye (v,x)) = Q (ye (v,x)) from ite_eq_right h']
    exact ye_inj.extend_apply _ _ _
  have casesE {e : Sym2 (W × V)} (he : e ∈ (H.boxProd G).edgeSet) :
      (∃ w x, x ∈ G.edgeSet ∧ e = xe (w,x)) ∨ (∃ v y, y ∈ H.edgeSet ∧ e = ye (v,y)) := by
    rw [← mem_edgeFinset,full] at he
    rcases mem_union.mp he with h|h
    · obtain ⟨⟨w,x⟩,hx,rfl⟩ := mem_image.mp h
      exact .inl ⟨w,x,mem_edgeFinset.mp (mem_product.mp hx).2,rfl⟩
    · obtain ⟨⟨v,y⟩,hy,rfl⟩ := mem_image.mp h
      exact .inr ⟨v,y,mem_edgeFinset.mp (mem_product.mp hy).2,rfl⟩
  have fi : Set.InjOn F (H.boxProd G).edgeSet := by
    intro e he f hf eq
    rcases casesE he with ⟨w,x,hx,rfl⟩|⟨v,y,hy,rfl⟩ <;>
      rcases casesE hf with ⟨u,x',hx',rfl⟩|⟨z,y',hy',rfl⟩
    · rw [ax w hx, ax u hx'] at eq
      exact congrArg xe (Prod.ext (xi w x u x' hx hx' eq).1 (xi w x u x' hx hx' eq).2)
    · rw [ax w hx,ay z hy'] at eq
      exact (sep w x z y' hx hy' eq).elim
    · rw [ay v hy,ax u hx'] at eq
      exact (sep u x' v y hx' hy eq.symm).elim
    · rw [ay v hy,ay z hy'] at eq
      exact congrArg ye (Prod.ext (yi v y z y' hy hy' eq).1 (yi v y z y' hy hy' eq).2)
  have sub : (H.boxProd G).edgeFinset.image F ⊆ Icc 1 (H.boxProd G).edgeFinset.card := by
    intro l hl
    obtain ⟨e,he,rfl⟩ := mem_image.mp hl
    rw [mem_Icc,card]
    rcases casesE (mem_edgeFinset.mp he) with ⟨w,x,hx,rfl⟩|⟨v,y,hy,rfl⟩
    · rw [ax w hx];exact hb w x hx
    · rw [ay v hy];exact hc v y hy
  have onto := eq_of_subset_of_card_le sub (by
    rw [Nat.card_Icc,card_image_of_injOn (by simpa using fi)]
    omega)
  have es (w : W) (v : V) :
      (∑ e ∈ (H.boxProd G).incidenceFinset (w,v), F e) =
      (∑ e ∈ G.incidenceFinset v, X w e) + ∑ e ∈ H.incidenceFinset w, Y v e := by
    rw [around,sum_union, sum_image,sum_image]
    · exact congrArg₂ (· + ·)
        (sum_congr rfl fun e he => ax w (mem_incidenceFinset.mp he).1)
        (sum_congr rfl fun e he => ay v (mem_incidenceFinset.mp he).1)
    · exact fun e _ f _ h => congrArg Prod.snd (ye_inj h)
    · exact fun e _ f _ h => congrArg Prod.snd (xe_inj h)
    · apply Finset.disjoint_left.mpr
      intro e he hf
      obtain ⟨x,hx,rfl⟩ := mem_image.mp he
      obtain ⟨y,_,hy⟩ := mem_image.mp hf
      exact apart w v (mem_incidenceFinset.mp hx).1 y hy.symm
  refine ⟨F,?_,?_⟩
  · refine ⟨?_,fi,?_⟩
    · intro e he
      exact mem_Icc.mp (sub (mem_image_of_mem F (mem_edgeFinset.mpr he)))
    · intro l hl
      have hl' : l ∈ Icc 1 (H.boxProd G).edgeFinset.card := mem_Icc.mpr hl
      rw [← onto] at hl'
      obtain ⟨e,he,heq⟩ := mem_image.mp hl'
      exact ⟨e,mem_edgeFinset.mp he,heq⟩
  · rintro ⟨w,v⟩ ⟨u,z⟩ e
    apply inj
    refine (es w v).symm.trans (Eq.trans ?_ (es u z))
    dsimp only at e
    convert e using 3 <;> congr! 4 <;> first | exact Subsingleton.elim _ _ | rfl
end BoxAG

namespace BoxAG
open Finset
theorem edgeRank {W : Type} (E : Finset (Sym2 W)) (e₀ : Sym2 W) (h₀ : e₀ ∈ E) :
    ∃ j : Sym2 W → ℕ, Set.InjOn j (↑E : Set (Sym2 W)) ∧ (∀ e ∈ E, j e < E.card) ∧ j e₀ = 0 := by
  classical
  let f := Fintype.equivFinOfCardEq (α:= ↥E) (n:=E.card) (by simp)
  let z : Fin E.card := ⟨0,card_pos.mpr ⟨e₀,h₀⟩⟩
  let g := f.trans (Equiv.swap (f ⟨e₀,h₀⟩) z)
  let j := fun e => if h : e ∈ E then (g ⟨e,h⟩).val else 0
  have eq (e) (h : e ∈ E) : j e = (g ⟨e,h⟩).val := dif_pos h
  refine ⟨j,?_,fun e he => by rw [eq e he];exact (g ⟨e,he⟩).isLt,?_⟩
  · intro e he u hu h
    rw [eq e he,eq u hu] at h
    exact congrArg Subtype.val (g.injective (Fin.ext h))
  · rw [eq e₀ h₀]
    simp only [g,Equiv.trans_apply,Equiv.swap_apply_left,z]
end BoxAG
namespace BoxAG
open Finset
theorem ranking {W : Type} [Fintype W] (s : W → ℕ) :
    ∃ j : W → ℕ, Function.Injective j ∧ (∀ v, j v < Fintype.card W) ∧
      ∀ u v, j u < j v → s u ≤ s v := by
  classical
  let N := Fintype.card W
  let f := Fintype.equivFin W
  let t := fun x => s x * N + (f x).val
  have mono (x y : W) (a : s x < s y) : t x < t y := by
    have l := Nat.mul_le_mul_right N (show s x + 1 ≤ s y from a)
    rw [Nat.succ_mul] at l
    have r : (f x).val < N := (f x).isLt
    unfold t;omega
  have ti : Function.Injective t := by
    intro x y h
    rcases lt_trichotomy (s x) (s y) with a|a|a
    · exact ((mono x y a).ne h).elim
    · apply f.injective
      apply Fin.ext
      dsimp only [t] at h
      rw [a] at h
      omega
    · exact ((mono y x a).ne h.symm).elim
  let D := fun x => univ.filter (fun u => t u < t x)
  have lt (x y : W) (a : t x < t y) : (D x).card < (D y).card := by
    apply card_lt_card
    refine ⟨fun u hu => mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hu).2).trans a⟩,?_⟩
    intro b
    exact lt_irrefl _ (mem_filter.mp (b (show x ∈ D y from mem_filter.mpr ⟨mem_univ _,a⟩))).2
  refine ⟨fun x => (D x).card,?_,?_,?_⟩
  · intro x y h
    rcases lt_trichotomy (t x) (t y) with a|a|a
    · exact ((lt x y a).ne h).elim
    · exact ti a
    · exact ((lt y x a).ne h.symm).elim
  · intro x
    rw [← card_univ]
    apply card_lt_card
    exact ⟨subset_univ _,fun b => lt_irrefl _ (mem_filter.mp (b (mem_univ x))).2⟩
  · intro x y hxy
    exact le_of_not_gt fun a => (lt y x (mono y x a)).not_ge hxy.le
end BoxAG

/- Alternating trail removal. Adapted from UniformAG.balance in the verified
UniformSubdivisionsRegularAndHighMinDeg module, using signed undirected
incidences in place of directed imbalance. -/
namespace BoxAG
open Finset SimpleGraph UniformAG
variable {W : Type} [DecidableEq W]
def sgn (b : Bool) : ℤ := if b then 1 else -1
def drift (S : Finset (Sym2 W)) (f : Sym2 W → Bool) (v : W) :=
  ∑ e ∈ S, if v ∈ e then sgn (f e) else 0

def Alt (S : Finset (Sym2 W)) :=
  ∃ (f : Sym2 W → Bool) (u w : W) (a b : Bool),
    ∀ v, drift S f v = sgn a * hit u v + sgn b * hit w v

theorem oneEdge {e : Sym2 W} (u w : W) (ne : u ≠ w) (he : e = s(u,w)) (v : W) (a : Bool) :
    (if v ∈ e then sgn a else 0) = sgn a*hit u v + sgn a*hit w v := by
  subst e
  simp only [Sym2.mem_iff,hit]
  split_ifs <;> simp <;> grind

theorem extendAlt {S : Finset (Sym2 W)} {f : Sym2 W → Bool} {u w : W} {a b : Bool}
    (eq : ∀ v, drift S f v = sgn a*hit u v + sgn b*hit w v)
    {p : Sym2 W} (hp : p ∉ S) (hw : w ∈ p) (hn : ¬p.IsDiag) : Alt (insert p S) := by
  have ex : ∃ y : W, w ≠ y ∧ p = s(w,y) := by
    induction p using Sym2.inductionOn with
    | _ v y =>
      rcases Sym2.mem_iff.mp hw with rfl|rfl
      · exact ⟨y,hn,rfl⟩
      · exact ⟨v,Ne.symm hn,Sym2.eq_swap⟩
  obtain ⟨y,hy,e⟩ := ex
  refine ⟨fun t => if t = p then !b else f t,u,y,a,!b,fun v => ?_⟩
  unfold drift
  rw [sum_insert hp]
  simp only [ite_eq_left rfl]
  rw [oneEdge w y hy e]
  have rest : (∑ t ∈ S, if v ∈ t then sgn (if t=p then !b else f t) else 0) = drift S f v := by
    refine sum_congr rfl fun t ht => ?_
    rw [ite_eq_right (show t ≠ p by rintro rfl;contradiction)]
  rw [rest,eq]
  cases b <;> simp [sgn] <;> ring

theorem altSign (S : Finset (Sym2 W)) (hS : ∀ e ∈ S, ¬ e.IsDiag) :
    ∃ f : Sym2 W → Bool, ∀ v, -2 ≤ drift S f v ∧ drift S f v ≤ 2 := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases emp : S = ∅
    · subst S; exact ⟨fun _ => true,by simp [drift]⟩
    obtain ⟨p,hp⟩ := Finset.nonempty_iff_ne_empty.mpr emp
    have hsing : Alt {p} := by
      induction p using Sym2.inductionOn with
      | _ x y =>
        refine ⟨fun _ => true,x,y,true,true,fun v => ?_⟩
        rw [drift,sum_singleton]
        exact oneEdge x y (hS _ hp) rfl v true
    let C := S.powerset.filter Alt
    have one : ({p} : Finset (Sym2 W)) ∈ C :=
      mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hp),hsing⟩
    obtain ⟨T,ht,hmax⟩ := Finset.exists_max_image C Finset.card ⟨_,one⟩
    have card : 0 < T.card := by simpa using hmax _ one
    obtain ⟨sub,f,u,w,a,b,eq⟩ := mem_filter.mp ht
    have sub' := mem_powerset.mp sub
    have stop (e : Sym2 W) (he : e ∈ S \ T) (endp : w ∈ e ∨ u ∈ e) : False := by
      obtain ⟨es,et⟩ := mem_sdiff.mp he
      have ht' : Alt (insert e T) := by
        rcases endp with h|h
        · exact extendAlt eq et h (hS _ es)
        · exact extendAlt (a:=b) (b:=a) (u:=w) (f:=f)
            (fun v => (eq v).trans (add_comm _ _)) et h (hS _ es)
      have hm := hmax _ (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset es sub'),ht'⟩)
      rw [card_insert_of_notMem et] at hm
      omega
    have small : S \ T ⊂ S := by
      refine ⟨sdiff_subset,fun bad => ?_⟩
      obtain ⟨e,he⟩ := card_pos.mp card
      exact (mem_sdiff.mp (bad (sub' he))).2 he
    obtain ⟨g,hg⟩ := ih _ small (fun x hx => hS _ (mem_sdiff.mp hx).1)
    refine ⟨fun e => if e ∈ T then f e else g e,fun v => ?_⟩
    have e1 : drift S (fun e => if e ∈ T then f e else g e) v =
        drift (S \ T) g v + drift T f v := by
      unfold drift
      rw [← sum_sdiff sub' (f:=fun e => if v ∈ e then sgn (if e ∈ T then f e else g e) else 0)]
      exact congrArg₂ (· + ·) (sum_congr rfl (fun e he => by rw [ite_eq_right (mem_sdiff.mp he).2]))
        (sum_congr rfl (fun e he => by rw [ite_eq_left he]))
    rw [e1,eq]
    by_cases endp : v = w ∨ v = u
    · have hz : drift (S \ T) g v = 0 := by
        apply sum_eq_zero
        intro e he
        exact ite_eq_right (fun h => stop e he (by rcases endp with rfl|rfl <;> tauto))
      rw [hz];unfold hit sgn;split_ifs <;> omega
    · have hu : u ≠ v := by tauto
      have hw : w ≠ v := by tauto
      simpa [hit,hu,hw] using hg v

end BoxAG
namespace BoxAG
def laneX (m n i : ℕ) := i*(m+n)
def laneY (m n h j : ℕ) := min (j+1) h*m + j*n

theorem sx (m n : ℕ) {i j : ℕ} (ij : i < j) :
    laneX m n i + m + n ≤ laneX m n j := by
  have h := Nat.mul_le_mul_right (m+n) (show i+1 ≤ j from ij)
  rw [Nat.succ_mul] at h
  unfold laneX; omega

theorem sy (m n h : ℕ) {i j : ℕ} (ij : i < j) :
    laneY m n h i + n ≤ laneY m n h j := by
  have a := Nat.mul_le_mul_right m (show min (i+1) h ≤ min (j+1) h by omega)
  have b := Nat.mul_le_mul_right n (show i+1 ≤ j from ij)
  rw [Nat.succ_mul] at b
  unfold laneY;omega

theorem sxy (m n : ℕ) {h i j : ℕ} (ih : i < h) :
    laneX m n i + m ≤ laneY m n h j ∨ laneY m n h j + n ≤ laneX m n i := by
  unfold laneX laneY
  rw [Nat.mul_add]
  rcases le_or_gt i j with le|lt
  · left
    have a := Nat.mul_le_mul_right m (show i+1 ≤ min (j+1) h by omega)
    rw [Nat.succ_mul] at a
    have b := Nat.mul_le_mul_right n le
    omega
  · right
    have a := Nat.mul_le_mul_right m (show min (j+1) h ≤ i by omega)
    have b := Nat.mul_le_mul_right n (show j+1 ≤ i from lt)
    rw [Nat.succ_mul] at b
    omega

theorem xb (m n : ℕ) {h i a : ℕ} (ih : i < h) (ha : h ≤ a+1) :
    laneX m n i + m ≤ h*m + n*a := by
  have b := Nat.mul_le_mul_right m (show i+1 ≤ h from ih)
  have c := Nat.mul_le_mul_right n (show i ≤ a by omega)
  rw [Nat.succ_mul] at b
  unfold laneX
  rw [Nat.mul_add,Nat.mul_comm n a]
  omega

theorem yb (m n h : ℕ) {a j : ℕ} (ja : j < a) :
    laneY m n h j + n ≤ h*m+n*a := by
  have b := Nat.mul_le_mul_right m (min_le_right (j+1) h)
  have c := Nat.mul_le_mul_right n (show j+1 ≤ a from ja)
  rw [Nat.succ_mul] at c
  unfold laneY
  rw [Nat.mul_comm n a]
  omega

theorem spaced {m n k i j l r c d : ℕ} (hk : 2 ≤ k) (lt : i < j)
    (cl : l ≤ c+2*n) (cr : c ≤ d) (dr : d ≤ r) :
    k*laneX m n i + k*m + l < k*laneX m n j + k + r := by
  have a := Nat.mul_le_mul_left k (sx m n lt)
  rw [Nat.mul_add,Nat.mul_add] at a
  have b := Nat.mul_le_mul_right n hk
  omega
end BoxAG

namespace BoxAG
open SimpleGraph Finset UniformAG
variable {W V : Type} [Fintype W] [Fintype V] [DecidableEq W] [DecidableEq V]
  (H : SimpleGraph W) [DecidableRel H.Adj]

def pos (b : Bool) (n x : ℕ) := if b then x+1 else n-x

theorem pos_range (b : Bool) {n x : ℕ} (hx : x < n) : 1 ≤ pos b n x ∧ pos b n x ≤ n := by
  unfold pos;split <;> omega

theorem pos_inj (b : Bool) {n x y : ℕ} (hx : x < n) (hy : y < n) (e : pos b n x = pos b n y) :
    x = y := by
  unfold pos at e;split at e <;> omega

theorem signedSum (f : Sym2 W → Bool) (B : Sym2 W → ℕ) (w : W)
    {n x y : ℕ} (hx : x < n) (hy : y < n) :
    ((∑ e ∈ H.incidenceFinset w, (B e + pos (f e) n x) : ℕ) : ℤ) -
      ((∑ e ∈ H.incidenceFinset w, (B e + pos (f e) n y) : ℕ) : ℤ) =
      drift H.edgeFinset f w * ((x:ℤ)-y) := by
  have hs : H.incidenceFinset w = H.edgeFinset.filter (fun e => w ∈ e) := by
    ext e
    rw [mem_incidenceFinset,mem_filter,mem_edgeFinset]
    rfl
  have hd : drift H.edgeFinset f w = ∑ e ∈ H.incidenceFinset w, sgn (f e) := by
    rw [hs,sum_filter];rfl
  rw [hd, Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib, sum_mul]
  apply sum_congr rfl
  intro e _
  cases hv : f e <;> simp only [Nat.cast_add,pos,sgn,hv,Bool.false_eq_true,↓reduceIte,
    Int.natCast_sub hx.le, Int.natCast_sub hy.le,Nat.cast_one] <;> ring

theorem narrow {a b n x y : ℕ} {s : ℤ} (lo : -2 ≤ s) (hi : s ≤ 2)
    (hx : x < n) (hy : y < n) (he : (a:ℤ)-b = s*((x:ℤ)-y)) :
    a ≤ b + 2*n := by
  rcases le_total (x:ℤ) y with h|h
  · have ht := mul_le_mul_of_nonpos_right lo (sub_nonpos.mpr h)
    omega
  · have ht := mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr h)
    omega

def reflect (m : ℕ) (s : ℤ) (x : ℕ) := if s < 0 then m+1-x else x

theorem reflect_bound (m : ℕ) (s : ℤ) (x : ℕ) (hx : 1 ≤ x ∧ x ≤ m) :
    1 ≤ reflect m s x ∧ reflect m s x ≤ m := by
  unfold reflect;split <;> omega

theorem mirror {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (reg : G.IsRegularOfDegree k) (m : ℕ) (s : ℤ) (F : Sym2 V → ℕ)
    (fb : ∀ e ∈ G.edgeSet, 1 ≤ F e ∧ F e ≤ m) (v : V) :
    (∑ e ∈ G.incidenceFinset v, reflect m s (F e)) +
      (∑ e ∈ G.incidenceFinset v, F e) =
     if s < 0 then k*(m+1) else 2 * ∑ e ∈ G.incidenceFinset v, F e := by
  by_cases hs : s < 0
  · rw [ite_eq_left hs,← sum_add_distrib]
    calc
      _ = ∑ _e ∈ G.incidenceFinset v, (m+1) := by
        apply sum_congr rfl
        intro e he
        rw [reflect,ite_eq_left hs]
        have := fb e (mem_incidenceFinset.mp he).1
        omega
      _ = _ := by rw [sum_const,card_incidenceFinset_eq_degree,reg,nsmul_eq_mul,Nat.cast_id]
  · simp [reflect,hs,two_mul]
end BoxAG
namespace BoxAG
open SimpleGraph Finset UniformAG
variable {W V : Type} [Fintype W] [Fintype V] [DecidableEq W] [DecidableEq V]
  (H : SimpleGraph W) [DecidableRel H.Adj] (G : SimpleGraph V) [DecidableRel G.Adj]
  [DecidableRel (H.boxProd G).Adj]

set_option maxHeartbeats 1600000 in
theorem regLayer {k : ℕ} (conn : H.Connected) (hw : 2 ≤ Fintype.card W)
    (hk : 2 ≤ k) (reg : G.IsRegularOfDegree k) (am : AM G) : AM (H.boxProd G) := by
  classical
  cases isEmpty_or_nonempty V with
  | inl he =>
    have he' : (H.boxProd G).edgeFinset = ∅ := by
      ext e
      induction e using Sym2.inductionOn with
      | _ v _ => exact isEmptyElim v.2
    have empty : (H.boxProd G).edgeSet = ∅ := by simpa using congrArg (fun s : Finset (Sym2 (W × V)) => (↑s : Set (Sym2 (W × V)))) he'
    refine ⟨fun _ => 0, ?_, Function.injective_of_subsingleton _⟩
    simp [empty,he',Set.BijOn,Set.MapsTo,Set.InjOn,Set.SurjOn]
  | inr nv =>
    let h := Fintype.card W
    let n := Fintype.card V
    let m := G.edgeFinset.card
    let a := H.edgeFinset.card
    have hh : h ≤ a + 1 := by
      have q := conn.card_vert_le_card_edgeSet_add_one
      rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at q
      simpa only [h,a,SimpleGraph.card_edgeSet] using q
    have ha : 0 < H.edgeFinset.card := by change 0 < a;unfold h at hh;omega
    obtain ⟨e₀,he₀⟩ := card_pos.mp ha
    obtain ⟨idx,ix,ib,_⟩ := edgeRank H.edgeFinset e₀ he₀
    obtain ⟨f,hf,distinct⟩ := am
    have fb (e) (he : e ∈ G.edgeSet) : 1 ≤ f e ∧ f e ≤ m := hf.mapsTo he
    let S := fun v => ∑ e ∈ G.incidenceFinset v, f e
    obtain ⟨j,ji,jb,jm⟩ := ranking S
    have jm' (v u) (lt : j v < j u) : S v < S u :=
      lt_of_le_of_ne (jm v u lt) (fun eq => lt.ne (congrArg j (distinct eq)))
    obtain ⟨σ,hs⟩ := altSign H.edgeFinset fun e he => by
      induction e using Sym2.inductionOn with
      | _ v u => exact (show H.Adj v u from mem_edgeFinset.mp he).ne
    let d := drift H.edgeFinset σ
    let B := fun e => laneY m n h (idx e)
    let Y := fun (v : V) e => B e + pos (σ e) n (j v)
    let Z := fun w v => ∑ e ∈ H.incidenceFinset w, Y v e
    have diff (w v u) : (Z w v:ℤ) - Z w u = d w * ((j v:ℤ)-j u) :=
      signedSum H σ B w (jb v) (jb u)
    have ex (w) : ∃ v, ∀ u, Z w v ≤ Z w u := by
      obtain ⟨v,_,hv⟩ := exists_min_image univ (Z w) univ_nonempty
      exact ⟨v,fun u => hv _ (mem_univ _)⟩
    let baseZ := fun w => Z w (ex w).choose
    have zlo (w v) : baseZ w ≤ Z w v := (ex w).choose_spec v
    have zhi (w v) : Z w v ≤ baseZ w + 2*n :=
      narrow (hs w).1 (hs w).2 (jb v) (jb (ex w).choose) (diff w v _)
    obtain ⟨i,ii,ib',im⟩ := ranking baseZ
    let A := fun w => laneX m n (i w)
    let X := fun w e => A w + reflect m (d w) (f e)
    let U := fun w v => ∑ e ∈ G.incidenceFinset v, reflect m (d w) (f e)
    let Xsum := fun w v => ∑ e ∈ G.incidenceFinset v, X w e
    have formula (w v) : Xsum w v = k*A w + U w v := by
      unfold Xsum X U
      rw [sum_add_distrib,sum_const,card_incidenceFinset_eq_degree,reg,nsmul_eq_mul,Nat.cast_id]
    have xu (w e) (he : e ∈ G.edgeSet) : A w < X w e ∧ X w e ≤ A w + m := by
      have := reflect_bound m (d w) _ (fb e he)
      unfold X;omega
    have yu (v e) (_he : e ∈ H.edgeSet) : B e < Y v e ∧ Y v e ≤ B e + n := by
      have := pos_range (σ e) (jb v)
      unfold Y n;omega
    have xr (w v) : k*A w + k ≤ Xsum w v ∧ Xsum w v ≤ k*A w + k*m := by
      have h1 : (∑ _e ∈ G.incidenceFinset v, 1 : ℕ) ≤ U w v :=
        sum_le_sum fun e he => (reflect_bound m (d w) _ (fb e (mem_incidenceFinset.mp he).1)).1
      have h2 : U w v ≤ ∑ _e ∈ G.incidenceFinset v, m :=
        sum_le_sum fun e he => (reflect_bound m (d w) _ (fb e (mem_incidenceFinset.mp he).1)).2
      rw [sum_const,card_incidenceFinset_eq_degree,reg,nsmul_eq_mul,Nat.cast_id,mul_one] at h1
      rw [sum_const,card_incidenceFinset_eq_degree,reg,nsmul_eq_mul,Nat.cast_id] at h2
      rw [formula];omega
    have cross (w v w' v') (lt : i w < i w') :
        Xsum w v + Z w v < Xsum w' v' + Z w' v' := by
      have mid := spaced (m:=m) hk lt (zhi w v) (im w w' lt) (zlo w' v')
      have lo := (xr w v).2
      have hi := (xr w' v').1
      unfold A at lo hi;omega
    have same (w v u) (lt : j v < j u) : Xsum w v + Z w v ≠ Xsum w u + Z w u := by
      intro eq
      rw [formula,formula] at eq
      have l := jm' v u lt
      have hv : U w v + S v = if d w < 0 then k*(m+1) else 2*S v := mirror reg m _ f fb v
      have hu : U w u + S u = if d w < 0 then k*(m+1) else 2*S u := mirror reg m _ f fb u
      have hz := diff w u v
      have hp : 0 ≤ (j u:ℤ) - j v := by omega
      by_cases hd : d w < 0
      · rw [ite_eq_left hd] at hv hu
        have := mul_nonpos_of_nonpos_of_nonneg hd.le hp
        omega
      · rw [ite_eq_right hd] at hv hu
        have := mul_nonneg (not_lt.mp hd) hp
        omega
    refine BoxAG.mk H G X Y ?_ ?_ ?_ ?_ ?_ ?_
    · intro w e he
      exact ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) (xu w e he).1, (xu w e he).2.trans (xb m n (ib' w) hh)⟩
    · intro v e he
      exact ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) (yu v e he).1,
        (yu v e he).2.trans (yb m n h (ib e (mem_edgeFinset.mpr he)))⟩
    · intro w e u g he hg eq
      have l := xu w e he
      have r := xu u g hg
      have wu : w = u := by
        apply ii
        unfold A at l r
        rcases lt_trichotomy (i w) (i u) with lt|lt|lt
        · have := sx m n lt;omega
        · exact lt
        · have := sx m n lt;omega
      subst u
      refine ⟨rfl,hf.injOn he hg ?_⟩
      have a' := fb e he
      have b' := fb g hg
      unfold X reflect at eq
      split at eq <;> omega
    · intro v e u g he hg eq
      have l := yu v e he
      have r := yu u g hg
      have eg : e = g := by
        apply ix (mem_edgeFinset.mpr he) (mem_edgeFinset.mpr hg)
        unfold B at l r
        rcases lt_trichotomy (idx e) (idx g) with lt|lt|lt
        · have := sy m n h lt;omega
        · exact lt
        · have := sy m n h lt;omega
      subst g
      exact ⟨ji (pos_inj (σ e) (jb v) (jb u) (Nat.add_left_cancel eq)),rfl⟩
    · intro w e v g he hg
      have l := xu w e he
      have r := yu v g hg
      unfold A at l
      unfold B at r
      have hsep := sxy m n (j:=idx g) (ib' w)
      unfold h at r
      omega
    · rintro ⟨w,v⟩ ⟨u,z⟩ eq
      change Xsum w v + Z w v = Xsum u z + Z u z at eq
      have wu : w = u := by
        rcases lt_trichotomy (i w) (i u) with lt|lt|lt
        · exact ((cross w v u z lt).ne eq).elim
        · exact ii lt
        · exact ((cross u z w v lt).ne eq.symm).elim
      subst u
      rcases lt_trichotomy (j v) (j z) with lt|lt|lt
      · exact (same w v z lt eq).elim
      · rw [ji lt]
      · exact (same w z v lt eq.symm).elim

end BoxAG

namespace PrismTask
open SimpleGraph SimpleGraph.Walk Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
def sc (L : List (Sym2 V)) (v : V) := L.toFinset.filter fun e => v ∈ e
def total (L : List (Sym2 V)) (f : Sym2 V → ℤ) (v : V) := ∑ e ∈ sc L v, f e
def good (Q : V → Prop) (w x v : V) (L : List (Sym2 V)) (f : Sym2 V → ℤ) : Prop :=
  let a := total L f v
  (v = w → |a| ≤ 1 + (if v = x then 1 else 0)) ∧
  (v ≠ w → Q v → |a| ≤ (if v = x then 1 else 0)) ∧
  (v ≠ w → ¬ Q v → |a| ≤ 2 + (if v = x then 1 else 0)) ∧
  (v ≠ w → ¬ Q v → v ≠ x → (sc L v).Nonempty → a ≠ 0) ∧
  (v ≠ w → Q v → v = x → a ≠ 0)
lemma scoreCons {x y : V} (L : List (Sym2 V)) (u : s(x,y) ∉ L)
    (f : Sym2 V → ℤ) (d : ℤ) (v : V) :
    total (s(x,y) :: L) (Function.update f s(x,y) d) v =
      total L f v + if v = x ∨ v = y then d else 0 := by
  have no : s(x,y) ∉ sc L v := fun h => u (List.mem_toFinset.mp (mem_filter.mp h).1)
  have eq : (∑ e ∈ sc L v, Function.update f s(x,y) d e) = total L f v :=
    sum_congr rfl fun e he => Function.update_of_ne (ne_of_mem_of_not_mem he no) _ _
  have h : sc (s(x,y) :: L) v =
      if v = x ∨ v = y then insert s(x,y) (sc L v) else sc L v := by
    simp [sc,filter_insert]
  rw [total,h]
  split
  · rw [sum_insert no,Function.update_self,eq,add_comm]
  · rw [eq,add_zero]
lemma pickSign (a : ℤ) (h : |a| ≤ 3) :
    ∃ d : ℤ, (d = 1 ∨ d = -1) ∧
      (|a| ≤ 1 → a ≠ 0 → a+d = 0) ∧ (|a| ≤ 2 → |a+d| ≤ 1) ∧ |a+d| ≤ 2 := by
  simp only [abs_le] at *
  by_cases c : a < 0
  · exact ⟨1,.inl rfl,by omega,by omega,by omega⟩
  exact ⟨-1,.inr rfl,by omega,by omega,by omega⟩
lemma signs {x w : V} (p : G.Walk x w) (h : p.IsTrail) (Q : V → Prop) :
    ∃ f : Sym2 V → ℤ, (∀ e, f e = 1 ∨ f e = -1) ∧ ∀ v, good Q w x v p.edges f := by
  induction p with
  | nil => exact ⟨fun _ => 1,fun _ => .inl rfl,by intro v; simp [good,total,sc];grind⟩
  | @cons x y w e p ih =>
    rw [isTrail_def,edges_cons,List.nodup_cons] at h
    obtain ⟨u,ht⟩ := h
    obtain ⟨f,hf,r⟩ := ih (by rw [isTrail_def];exact ht)
    have ne := e.ne
    let a := total p.edges f y
    have z := r y
    simp only [good,ite_true] at z
    have ha : |a| ≤ 3 := by unfold a;by_cases c : y = w <;> by_cases q : Q y <;> grind
    obtain ⟨d,sd,q1,q2,q3⟩ : ∃ d : ℤ, (d = 1 ∨ d = -1) ∧
      (y ≠ w → Q y → a+d = 0) ∧ (y=w → |a+d| ≤ 1) ∧
      (y ≠ w → ¬Q y → |a+d| ≤ 2 ∧ a+d ≠ 0) := by
      change (_ → |a| ≤ _) ∧ (_ → _ → |a| ≤ _) ∧ (_ → _ → |a| ≤ _) ∧ _ ∧
        (_ → _ → _ → a ≠ 0) at z
      by_cases spec : y ≠ w ∧ ¬ Q y ∧ (a = 1 ∨ a = -1)
      · rcases spec with ⟨s,b,v⟩
        exact ⟨a,v,by tauto,by tauto,by simp only [abs_le];omega⟩
      obtain ⟨d,sd,b,c,l⟩ := pickSign a ha
      refine ⟨d,sd,?_,?_,?_⟩
      · exact fun e q => b (by have := z.2.1 e q;omega) (z.2.2.2.2 e q trivial)
      · exact fun e => c (by have := z.1 e;omega)
      · intro e q
        have : ¬ (a = 1 ∨ a = -1) := fun eq => spec ⟨e,q,eq⟩
        exact ⟨l,by omega⟩
    refine ⟨Function.update f s(x,y) d,?_,?_⟩
    · intro e;by_cases he : e = s(x,y)
      · subst e;simpa using sd
      rw [Function.update_of_ne he];exact hf e
    intro v
    have rv := r v
    simp only [good] at rv ⊢
    rw [Walk.edges_cons,scoreCons _ u]
    by_cases vy : v=y
    · subst v
      simp only [Ne.symm ne,ite_true,or_true,↓reduceIte]
      unfold a at *
      simp only [abs_le] at *
      grind
    by_cases vx : v=x
    · subst v
      simp only [ite_true, true_or,↓reduceIte]
      simp only [abs_le] at *
      grind
    simp only [vx,vy,or_self,↓reduceIte,add_zero] at rv ⊢
    have sca : sc (s(x,y) :: p.edges) v = sc p.edges v := by simp [sc,filter_insert,vx,vy]
    rw [sca]
    simpa only [ne_eq,vx,vy] using rv
def aug (G : SimpleGraph V) [DecidableRel G.Adj] : SimpleGraph (Option V) where
  Adj x y := match x,y with
    | some a,some b => G.Adj a b
    | none,some a | some a,none => Odd (G.degree a)
    | none,none => False
  symm := by
    constructor
    rintro (_|x) (_|y) h
    · exact h
    · exact h
    · exact h
    · exact (show G.Adj x y from h).symm
  loopless := by
    constructor
    rintro (_|x)
    · exact id
    · exact G.loopless.irrefl x
instance instAug (G : SimpleGraph V) [DecidableRel G.Adj] : DecidableRel (aug G).Adj :=
  fun x y => by cases x <;> cases y <;> unfold aug <;> dsimp <;> infer_instance
def liftE : Sym2 V → Sym2 (Option V) := Sym2.map some
lemma liftInj : Function.Injective (liftE (V:=V)) := by
  intro e f
  induction e using Sym2.inductionOn with
  | _ x y =>
    induction f using Sym2.inductionOn with
    | _ a b => simp [liftE,Sym2.eq_iff]
lemma incAug (v : V) :
    (aug G).incidenceFinset (some v) =
      if Odd (G.degree v) then insert s(none,some v) ((G.incidenceFinset v).image liftE)
      else (G.incidenceFinset v).image liftE := by
  ext e
  induction e using Sym2.inductionOn with
  | _ x y =>
    have im : s(x,y) ∈ (G.incidenceFinset v).image liftE ↔
        ∃ a b : V, (G.Adj a b ∧ (v = a ∨ v = b)) ∧
          ((some a = x ∧ some b = y) ∨ (some a = y ∧ some b = x)) := by
      simp only [mem_image,Sym2.exists,mem_incidenceFinset,incidenceSet,
        Set.mem_setOf_eq,SimpleGraph.mem_edgeSet,Sym2.mem_iff,liftE,Sym2.map_mk,Sym2.eq_iff]
    split <;> simp only [mem_insert,im,mem_incidenceFinset,incidenceSet,
        Set.mem_setOf_eq,SimpleGraph.mem_edgeSet,Sym2.mem_iff,Sym2.eq_iff] <;>
      cases x <;> cases y <;> simp [aug] <;> grind [Adj.symm]
lemma nodummy (v : V) : s(none,some v) ∉ (G.incidenceFinset v).image liftE := by
  intro h
  obtain ⟨d,_,e⟩ := mem_image.mp h
  have : none ∈ liftE d := by rw [e];simp
  simp [liftE,Sym2.mem_map] at this
lemma evenAug (x : Option V) : Even ((aug G).degree x) := by
  cases x with
  | none =>
    have h : (aug G).neighborFinset none =
        (univ.filter fun v => Odd (G.degree v)).image some := by
      ext x
      rw [mem_neighborFinset]
      cases x <;> simp [aug]
    rw [← card_neighborFinset_eq_degree,h,card_image_of_injective _ (Option.some_injective V)]
    exact G.even_card_odd_degree_vertices
  | some v =>
    rw [← card_incidenceFinset_eq_degree,incAug]
    split
    · rw [card_insert_of_notMem (nodummy _),card_image_of_injective _ liftInj,card_incidenceFinset_eq_degree]
      simp only [Nat.even_iff,Nat.odd_iff] at *;omega
    · rw [card_image_of_injective _ liftInj,card_incidenceFinset_eq_degree]
      simp only [Nat.even_iff,Nat.odd_iff] at *;omega
lemma preAug (c : G.Connected) (odd : ∃ v, Odd (G.degree v)) : (aug G).Preconnected := by
  obtain ⟨u,hu⟩ := odd
  let φ : G →g (aug G) := ⟨some,fun h => h⟩
  have all : ∀ x : Option V, (aug G).Reachable none x := by
    rintro (_|v)
    · exact Reachable.rfl
    · exact (show (aug G).Adj none (some u) from hu).reachable.trans ((c u v).map φ)
  exact fun a b => (all a).symm.trans (all b)
lemma scEuler {x y : V} {p : G.Walk x y} (e : p.IsEulerian) (v : V) :
    sc p.edges v = G.incidenceFinset v := by
  ext d
  simp only [sc,mem_filter,List.mem_toFinset,e.mem_edges_iff,mem_incidenceFinset,
    incidenceSet,Set.mem_setOf_eq]

lemma incNon [Nontrivial V] (c : G.Connected) (v : V) : (G.incidenceFinset v).Nonempty := by
  obtain ⟨w,a⟩ := c.preconnected.exists_adj_of_nontrivial v
  exact ⟨s(v,w),mem_incidenceFinset.mpr ⟨a,by simp⟩⟩

lemma getOdd [Nontrivial V] (c : G.Connected) (b : ∃ v, Odd (G.degree v)) :
    ∃ g : Sym2 V → ℤ, (∀ e, g e = 1 ∨ g e = -1) ∧
      ∀ v, let a := ∑ e ∈ G.incidenceFinset v, g e
           a ≠ 0 ∧ |a| ≤ 2 := by
  let Q : Option V → Prop := fun x => x.elim False (fun v => Odd (G.degree v))
  obtain ⟨p,hp⟩ := AntimagicResearch.RegularEuler.exists_eulerian (aug G) (preAug c b) none none
    (fun v => iff_of_true (evenAug v) (by simp))
  obtain ⟨f,hf,h⟩ := signs p hp.isTrail Q
  refine ⟨fun e => f (liftE e),fun _ => hf _,fun v => ?_⟩
  have r := h (some v)
  dsimp only [good,total] at r
  rw [scEuler hp,incAug,ite_eq_right (show some v ≠ (none : Option V) by simp)] at r
  by_cases hv : Odd (G.degree v)
  · have z := r.2.1 (by simp) hv
    rw [ite_eq_left hv,sum_insert (nodummy _),sum_image (liftInj.injOn)] at z
    have := hf s(none,some v)
    dsimp only
    simp only [abs_le] at *;omega
  · have z := r.2.2.1 (by simp) hv
    have u := r.2.2.2.1 (by simp) hv (by simp)
    rw [ite_eq_right hv,sum_image liftInj.injOn] at z u
    exact ⟨u ((incNon c v).image _),z⟩
lemma getEven [Nontrivial V] (c : G.Connected) (b : ∀ v, Even (G.degree v)) :
    ∃ z ∈ G.edgeFinset, ∃ g : Sym2 V → ℤ, (∀ e, g e = 1 ∨ g e = -1) ∧
      ∀ v, let a := ∑ e ∈ G.incidenceFinset v, if e = z then (3:ℤ) else g e
           a ≠ 0 ∧ |a| ≤ 4 := by
  obtain ⟨x⟩ := c.nonempty
  obtain ⟨p,hp⟩ := AntimagicResearch.RegularEuler.exists_eulerian G c.preconnected x x
    (fun v => iff_of_true (b v) (by simp))
  cases p with
  | nil =>
    have z := incNon c x
    rw [← scEuler hp] at z
    simp [sc] at z
  | @cons _ y _ e p =>
    have eq := e.ne
    have htrail := hp.isTrail
    rw [isTrail_def,edges_cons,List.nodup_cons] at htrail
    obtain ⟨u,ht⟩ := htrail
    obtain ⟨f,hf,h⟩ := signs p (by rw [isTrail_def];exact ht) (fun z => z = y)
    refine ⟨s(x,y),mem_edgeFinset.mpr e,f,hf,fun v => ?_⟩
    have r := h v
    dsimp only [good] at r
    have he : (fun z => if z = s(x,y) then (3 : ℤ) else f z) = Function.update f s(x,y) 3 := by
      ext z;by_cases m : z = s(x,y) <;> simp [m]
    have hsum := scoreCons p.edges u f 3 v
    rw [← he] at hsum
    dsimp only
    rw [←scEuler hp,Walk.edges_cons]
    unfold total at hsum
    rw [hsum]
    by_cases vx : v = x
    · have := r.1 vx
      unfold total at *
      simp [vx,eq] at *
      simp only [abs_le] at *;omega
    by_cases vy : v = y
    · have := r.2.1 vx vy
      unfold total at *
      simp [vy,eq.symm] at *
      simp only [abs_le] at *;omega
    have l := r.2.2.1 vx vy
    have m := r.2.2.2.1 vx vy vy
    have hne := incNon c v
    rw [← scEuler hp,Walk.edges_cons] at hne
    have sca : sc (s(x,y) :: p.edges) v = sc p.edges v := by simp [sc,filter_insert,vx,vy]
    rw [sca] at hne
    specialize m hne
    unfold total at l m
    simp only [vx,vy,or_self,↓reduceIte,add_zero] at l ⊢
    exact ⟨m,by omega⟩
def rung (b : Bool) (r : ℕ) := 1 + (if b then 5 else 3) * r
def low (b : Bool) (n i : ℕ) :=
  if b then if i = 1 then 3 else 2*i+2+min (i/2) (n-1)
  else 2*i+2+min i (n-1)
def high (b : Bool) (n i : ℕ) :=
  low b n i + if b = true ∧ i = 0 then 3 else 1
lemma valid (b : Bool) {n m i : ℕ} (hn : 2 ≤ n) (hm : if b then 2*n ≤ m+2 else n ≤ m+1)
    (hi : i < m) : 1 ≤ low b n i ∧ low b n i < high b n i ∧ high b n i ≤ n+2*m := by
  cases b <;> simp [low,high] at * <;> (try split_ifs) <;> omega
lemma apart (b : Bool) {n i j : ℕ} (hn : 2 ≤ n) (h : i < j) :
    high b n i < low b n j ∨ low b n i < low b n j ∧ high b n j < high b n i := by
  cases b <;> simp [low,high] <;> (try split_ifs) <;> omega
lemma gap (b : Bool) {n r i : ℕ} (hr : r < n) :
    rung b r ≠ low b n i ∧ rung b r ≠ high b n i := by
  cases b <;> simp [rung,low,high] <;> (try split_ifs) <;> omega
def lab (b : Bool) (n i : ℕ) (d : ℤ) (v : Fin 2) :=
  if (v = 0 ↔ 0 < d) then high b n i else low b n i
lemma whichLab (b : Bool) (n i : ℕ) (d : ℤ) (v : Fin 2) :
    lab b n i d v = high b n i ∨ lab b n i d v = low b n i := by
  unfold lab;split <;> simp
lemma labNe {b : Bool} {n i j : ℕ} {d e : ℤ} {v w : Fin 2} (hn : 2 ≤ n) (h : i < j) :
    lab b n i d v ≠ lab b n j e w := by
  have := apart b hn h
  have := whichLab b n i d v
  have := whichLab b n j e w
  have hi : low b n i < high b n i := by unfold high;split <;> omega
  have hj : low b n j < high b n j := by unfold high;split <;> omega
  omega
lemma edgePair : (⊤ : SimpleGraph (Fin 2)).edgeFinset = {s(0,1)} := by
  ext e
  induction e using Sym2.inductionOn with
  | _ x y => fin_cases x <;> fin_cases y <;> decide
lemma incPair (v : Fin 2) : (⊤ : SimpleGraph (Fin 2)).incidenceFinset v = {s(0,1)} := by
  ext e
  induction e using Sym2.inductionOn with
  | _ x y => fin_cases x <;> fin_cases y <;> fin_cases v <;> decide
lemma pairDiff (b : Bool) (n i : ℕ) (d : ℤ) (h : if b = true ∧ i = 0 then d = 3 else d = 1 ∨ d = -1) :
    (lab b n i d 0 : ℤ) - lab b n i d 1 = d := by
  split at h
  · rename_i hi; subst d; simp [lab,high,hi]
  · rename_i hi; rcases h with rfl|rfl <;> simp [lab,high,hi] <;> omega
lemma compareScores (b : Bool) (s t : Fin 2 → ℕ) (r q : ℕ) (i j : Fin 2)
    (hs : |(s 0:ℤ)-s 1| ≤ if b then 4 else 2)
    (ht : |(t 0:ℤ)-t 1| ≤ if b then 4 else 2)
    (h : s 0 + s 1 ≤ t 0 + t 1) (hr : r < q) :
    rung b r + s i < rung b q + t j := by
  cases b <;> simp only [rung,abs_le,Bool.false_eq_true,↓reduceIte] at * <;>
    fin_cases i <;> fin_cases j <;> simp <;> omega
set_option maxHeartbeats 1300000 in
theorem result : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
        [DecidableRel (H.boxProd (⊤ : SimpleGraph (Fin 2))).Adj],
      H.Connected → 2 ≤ Fintype.card W →
      ((∃ w : W, Odd (H.degree w)) ∨ 2 * Fintype.card W ≤ H.edgeFinset.card + 2) →
      UniformAG.AM (H.boxProd (⊤ : SimpleGraph (Fin 2))) := by
  intro W _ _ H _ _ c hn alt
  let n := Fintype.card W
  let m := H.edgeFinset.card
  haveI : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp hn
  have aux : ∃ (b : Bool) (z : Sym2 W) (g : Sym2 W → ℤ), z ∈ H.edgeFinset ∧
      (if b then 2*n ≤ m+2 else n ≤ m+1) ∧
      (∀ e, if b = true ∧ e = z then g e = 3 else g e = 1 ∨ g e = -1) ∧
      ∀ v, let a := ∑ e ∈ H.incidenceFinset v, g e
           a ≠ 0 ∧ |a| ≤ if b then 4 else 2 := by
    by_cases h : ∃ w, Odd (H.degree w)
    · obtain ⟨g,hg,good⟩ := getOdd c h
      have hm : n ≤ m+1 := by
        have q := c.card_vert_le_card_edgeSet_add_one
        rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at q
        simpa only [n,m,SimpleGraph.card_edgeSet] using q
      obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < H.edgeFinset.card by unfold m n at hm;omega)
      exact ⟨false,z,g,hz,hm,fun e => by simpa using hg e,good⟩
    · obtain ⟨z,hz,g,hg,good⟩ := getEven c (fun v => Nat.not_odd_iff_even.mp (fun t => h ⟨v,t⟩))
      refine ⟨true,z,fun e => if e = z then 3 else g e,hz,alt.resolve_left h,?_,good⟩
      intro e;by_cases eq : e = z <;> simp [eq,hg]
  obtain ⟨b,z,g,hz,hm,hg,good⟩ := aux
  obtain ⟨j,jinj,jlt,jz⟩ := BoxAG.edgeRank H.edgeFinset z hz
  let Y (i : Fin 2) (e : Sym2 W) := lab b n (j e) (g e) i
  let S (w : W) (i : Fin 2) := ∑ e ∈ H.incidenceFinset w, Y i e
  have diff (w : W) : (S w 0:ℤ)-S w 1 ≠ 0 ∧ |(S w 0:ℤ)-S w 1| ≤ if b then 4 else 2 := by
    have he : (S w 0:ℤ)-S w 1 = ∑ e ∈ H.incidenceFinset w, g e := by
      simp only [S,Nat.cast_sum,← sum_sub_distrib]
      apply sum_congr rfl
      intro e he
      apply pairDiff
      have iff : j e = 0 ↔ e = z :=
        ⟨fun eq => jinj (mem_edgeFinset.mpr (mem_incidenceFinset.mp he).1) hz (eq.trans jz.symm),
          fun eq => eq ▸ jz⟩
      simpa only [iff] using hg e
    rw [he];exact good w
  obtain ⟨r,ri,rl,rs⟩ := BoxAG.ranking (fun w => S w 0 + S w 1)
  refine BoxAG.mk H (⊤ : SimpleGraph (Fin 2)) (fun w _ => rung b (r w)) Y ?_ ?_ ?_ ?_ ?_ ?_
  · intro w e he
    simp only [edgePair,card_singleton,mul_one,Fintype.card_fin]
    have := rl w
    unfold n m at hm
    cases b <;> simp [rung] at hm ⊢ <;> omega
  · intro i e he
    simp only [edgePair,card_singleton,mul_one,Fintype.card_fin]
    have := valid b hn hm (jlt e (mem_edgeFinset.mpr he))
    have := whichLab b n (j e) (g e) i
    unfold Y
    unfold n m at *
    omega
  · intro w e u f he hf eq
    rw [← mem_edgeFinset,edgePair,mem_singleton] at he hf
    refine ⟨ri ?_,he.trans hf.symm⟩
    cases b <;> simp [rung] at eq <;> omega
  · intro v e u f he hf eq
    have je : j e = j f := by
      rcases lt_trichotomy (j e) (j f) with h|h|h
      · exact False.elim (labNe hn h eq)
      · exact h
      · exact False.elim (labNe hn h eq.symm)
    have ef := jinj (mem_edgeFinset.mpr he) (mem_edgeFinset.mpr hf) je
    subst f
    have lt := (valid b hn hm (jlt e (mem_edgeFinset.mpr he))).2.1
    refine ⟨?_,rfl⟩
    fin_cases v <;> fin_cases u <;> try rfl
    all_goals by_cases pos : 0 < g e <;> simp [Y,lab,pos,n] at eq <;> omega
  · intro w e v f _ _ eq
    rcases whichLab b n (j f) (g f) v with h|h
    · exact (gap b (i := j f) (rl w)).2 (eq.trans h)
    · exact (gap b (i := j f) (rl w)).1 (eq.trans h)
  · rintro ⟨w,i⟩ ⟨u,k⟩ eq
    simp only [incPair,sum_singleton] at eq
    change rung b (r w) + S w i = rung b (r u) + S u k at eq
    rcases lt_trichotomy (r w) (r u) with h|h|h
    · exact False.elim ((compareScores b (S w) (S u) _ _ i k (diff w).2 (diff u).2 (rs _ _ h) h).ne eq)
    · have := ri h
      subst u
      have ne := (diff w).1
      fin_cases i <;> fin_cases k <;> simp at eq ⊢ <;> omega
    · exact False.elim ((compareScores b (S u) (S w) _ _ k i (diff u).2 (diff w).2 (rs _ _ h) h).ne eq.symm)
end PrismTask

theorem Conjectures.AntimagicGraphs.CartesianProductsAndPrisms : (by
  let IsAntimagic : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
    fun {V} _ _ G _ =>
      ∃ f : (Sym2 V → ℕ),
        Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
        Function.Injective (fun v : V => ∑ e ∈ G.incidenceFinset v, f e)
  exact
    (∀ (W V : Type) [Fintype W] [Fintype V] [DecidableEq W] [DecidableEq V]
        (H : SimpleGraph W) (G : SimpleGraph V) [DecidableRel H.Adj] [DecidableRel G.Adj]
        [DecidableRel (H.boxProd G).Adj] (k : ℕ),
      H.Connected → 2 ≤ Fintype.card W → 2 ≤ k → G.IsRegularOfDegree k →
      IsAntimagic (H.boxProd G)) ∧
    (∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
        [DecidableRel (H.boxProd (⊤ : SimpleGraph (Fin 2))).Adj],
      H.Connected → 2 ≤ Fintype.card W →
      ((∃ w : W, Odd (H.degree w)) ∨ 2 * Fintype.card W ≤ H.edgeFinset.card + 2) →
      IsAntimagic (H.boxProd (⊤ : SimpleGraph (Fin 2))))) := by
  constructor
  · intro W V fw fv ew ev H G dh dg dp k conn hw hk reg
    exact BoxAG.regLayer H G conn hw hk reg (Conjectures.AntimagicGraphs.RegularGraphsComplete V G k hk reg)
  · exact PrismTask.result
