import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Hpl18aPricedAnchorsAux

/-! ### Part 1: Weak Duality -/

private lemma weak_duality (T I : Finset ℕ) (L R d c : ℕ → ℕ)
    (J : Finset ℕ) (hJI : J ⊆ I)
    (hok : ∀ x ∈ T, d x ≤ (J.filter (fun i => L i ≤ x ∧ x ≤ R i)).card)
    (y : ℕ → ℕ) :
    (∑ x ∈ T, d x * y x) ≤
      (∑ i ∈ J, c i) + ∑ i ∈ I, ((∑ x ∈ T.filter (fun x => L i ≤ x ∧ x ≤ R i), y x) - c i) := by
  classical
  have h1 : (∑ x ∈ T, d x * y x) ≤
      ∑ x ∈ T, (J.filter (fun i => L i ≤ x ∧ x ≤ R i)).card * y x := by
    refine Finset.sum_le_sum fun x hx => Nat.mul_le_mul_right (y x) (hok x hx)
  have h2 :
      (∑ x ∈ T, (J.filter (fun i => L i ≤ x ∧ x ≤ R i)).card * y x) =
        ∑ i ∈ J, ∑ x ∈ T.filter (fun x => L i ≤ x ∧ x ≤ R i), y x := by
    have hcard : ∀ x ∈ T,
        (J.filter (fun i => L i ≤ x ∧ x ≤ R i)).card * y x =
          ∑ i ∈ J, if L i ≤ x ∧ x ≤ R i then y x else 0 := by
      intro x _
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    rw [Finset.sum_congr rfl hcard, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_filter]
  have h3 :
      (∑ i ∈ J, ∑ x ∈ T.filter (fun x => L i ≤ x ∧ x ≤ R i), y x) ≤
        (∑ i ∈ J, c i) + ∑ i ∈ J, ((∑ x ∈ T.filter (fun x => L i ≤ x ∧ x ≤ R i), y x) - c i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    omega
  have h4 :
      (∑ i ∈ J, ((∑ x ∈ T.filter (fun x => L i ≤ x ∧ x ≤ R i), y x) - c i)) ≤
        ∑ i ∈ I, ((∑ x ∈ T.filter (fun x => L i ≤ x ∧ x ≤ R i), y x) - c i) :=
    Finset.sum_le_sum_of_subset hJI
  omega

/-! ### Part 2: Generic Bellman-Ford Potential Theorem on `Fin N` -/

private structure Arc (N : ℕ) (Tag : Type) where
  src : Fin N
  dst : Fin N
  wt : ℤ
  tag : Tag

private def walkWt {N : ℕ} {Tag : Type} (p : List (Arc N Tag)) : ℤ :=
  (p.map Arc.wt).sum

private lemma walkWt_nil {N : ℕ} {Tag : Type} : walkWt ([] : List (Arc N Tag)) = 0 := rfl

private lemma walkWt_cons {N : ℕ} {Tag : Type} (e : Arc N Tag) (p : List (Arc N Tag)) :
    walkWt (e :: p) = e.wt + walkWt p := rfl

private lemma walkWt_append {N : ℕ} {Tag : Type} (p q : List (Arc N Tag)) :
    walkWt (p ++ q) = walkWt p + walkWt q := by
  simp [walkWt]

/-- A directed walk `p` in `arcs` from `u` to `v`. -/
private inductive IsWalk {N : ℕ} {Tag : Type} (arcs : List (Arc N Tag)) :
    Fin N → Fin N → List (Arc N Tag) → Prop
  | nil (u : Fin N) : IsWalk arcs u u []
  | cons {u w v : Fin N} {e : Arc N Tag} {p : List (Arc N Tag)} :
      e ∈ arcs → e.src = u → e.dst = w → IsWalk arcs w v p → IsWalk arcs u v (e :: p)

private lemma isWalk_append {N : ℕ} {Tag : Type} {arcs : List (Arc N Tag)}
    {u w v : Fin N} {p q : List (Arc N Tag)}
    (hp : IsWalk arcs u w p) (hq : IsWalk arcs w v q) :
    IsWalk arcs u v (p ++ q) := by
  induction hp with
  | nil _ => exact hq
  | cons he hs hd _ ih => exact IsWalk.cons he hs hd (ih hq)

private def walkVerts {N : ℕ} {Tag : Type} (u : Fin N) (p : List (Arc N Tag)) : List (Fin N) :=
  u :: p.map Arc.dst

private lemma walkVerts_length {N : ℕ} {Tag : Type} (u : Fin N) (p : List (Arc N Tag)) :
    (walkVerts u p).length = p.length + 1 := by
  simp [walkVerts]

private lemma isWalk_take_drop {N : ℕ} {Tag : Type} {arcs : List (Arc N Tag)}
    {u v : Fin N} {p : List (Arc N Tag)} (hp : IsWalk arcs u v p) :
    ∀ (k : ℕ) (hk : k ≤ p.length),
      ∃ w : Fin N,
        (walkVerts u p)[k]'(by rw [walkVerts_length]; omega) = w ∧
        IsWalk arcs u w (p.take k) ∧
        IsWalk arcs w v (p.drop k) := by
  induction hp with
  | nil u =>
    intro k hk
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    exact ⟨u, rfl, IsWalk.nil u, IsWalk.nil u⟩
  | @cons u w v e p he hs hd hp ih =>
    intro k hk
    cases k with
    | zero =>
      exact ⟨u, rfl, IsWalk.nil u, IsWalk.cons he hs hd hp⟩
    | succ k' =>
      have hk' : k' ≤ p.length := by simp at hk; omega
      rcases ih k' hk' with ⟨z, hz, htake, hdrop⟩
      refine ⟨z, ?_, IsWalk.cons he hs hd htake, hdrop⟩
      simpa [walkVerts, hd] using hz

private lemma isWalk_src_unique {N : ℕ} {Tag : Type} {arcs : List (Arc N Tag)}
    {w₁ w₂ v : Fin N} {p : List (Arc N Tag)}
    (h1 : IsWalk arcs w₁ v p) (h2 : IsWalk arcs w₂ v p) : w₁ = w₂ := by
  cases p with
  | nil =>
    cases h1; cases h2; rfl
  | cons e p' =>
    cases h1 with
    | cons _ hs1 _ _ =>
      cases h2 with
      | cons _ hs2 _ _ => exact hs1.symm.trans hs2

private lemma isWalk_subwalk {N : ℕ} {Tag : Type} {arcs : List (Arc N Tag)}
    {u v : Fin N} {p : List (Arc N Tag)} (hp : IsWalk arcs u v p)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    ∃ wi wj : Fin N,
      (walkVerts u p)[i]'(by rw [walkVerts_length]; omega) = wi ∧
      (walkVerts u p)[j]'(by rw [walkVerts_length]; omega) = wj ∧
      IsWalk arcs u wi (p.take i) ∧
      IsWalk arcs wi wj ((p.drop i).take (j - i)) ∧
      IsWalk arcs wj v (p.drop j) := by
  rcases isWalk_take_drop hp i (le_trans hij hj) with ⟨wi, hwi, htake_i, hdrop_i⟩
  have hji : j - i ≤ (p.drop i).length := by simp; omega
  rcases isWalk_take_drop hdrop_i (j - i) hji with ⟨wj, hwj, hmid, hdrop_j⟩
  have hdrop_eq : (p.drop i).drop (j - i) = p.drop j := by
    rw [List.drop_drop, Nat.add_sub_of_le hij]
  rw [hdrop_eq] at hdrop_j
  have hvj : (walkVerts u p)[j]'(by rw [walkVerts_length]; omega) = wj := by
    rcases isWalk_take_drop hp j hj with ⟨wj', hwj', _, hdrop_j'⟩
    rw [isWalk_src_unique hdrop_j hdrop_j']
    exact hwj'
  exact ⟨wi, wj, hwi, hvj, htake_i, hmid, hdrop_j⟩

private lemma nodup_src_of_nodup_init_verts {N : ℕ} {Tag : Type} {arcs : List (Arc N Tag)}
    {u v : Fin N} {p : List (Arc N Tag)} (hp : IsWalk arcs u v p)
    (hnd : ((walkVerts u p).take p.length).Nodup) :
    (p.map Arc.src).Nodup := by
  have heq : (walkVerts u p).take p.length = p.map Arc.src := by
    clear hnd
    induction hp with
    | nil u => simp [walkVerts]
    | @cons u w v e p he hs hd hp ih =>
      simp only [walkVerts, List.length_cons, List.take_succ_cons, List.map_cons, hs]
      congr 1
      have : (e.dst :: p.map Arc.dst).take p.length = (walkVerts w p).take p.length := by
        simp [walkVerts, hd]
      rw [this]
      exact ih
  rwa [← heq]

/-- If a list `l` is not `Nodup`, there exist `i < j` with `l[i] = l[j]` such that `l.drop i |>.take (j - i)` is `Nodup`. -/
private lemma exists_min_dup {α : Type} [DecidableEq α] (l : List α) (hnd : ¬ l.Nodup) :
    ∃ (i j : ℕ) (hij : i < j) (hj : j < l.length),
      l[i]'(lt_trans hij hj) = l[j]'hj ∧
      ((l.drop i).take (j - i)).Nodup := by
  classical
  have hex : ∃ d : ℕ, 0 < d ∧ ∃ (i : ℕ) (h : i + d < l.length),
      l[i]'(by omega) = l[i + d]'h := by
    rw [List.nodup_iff_injective_getElem] at hnd
    unfold Function.Injective at hnd
    push Not at hnd
    rcases hnd with ⟨a, b, heq, hne⟩
    have hval_ne : a.val ≠ b.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hval_ne with hab | hba
    · exact ⟨b.val - a.val, by omega, a.val, by omega,
        by simpa [Nat.add_sub_of_le (le_of_lt hab)] using heq⟩
    · exact ⟨a.val - b.val, by omega, b.val, by omega,
        by simpa [Nat.add_sub_of_le (le_of_lt hba)] using heq.symm⟩
  let d := Nat.find hex
  have hd_spec := Nat.find_spec hex
  have hd_pos : 0 < d := hd_spec.1
  rcases hd_spec.2 with ⟨i, hi_lt, heq⟩
  refine ⟨i, i + d, by omega, hi_lt, heq, ?_⟩
  rw [Nat.add_sub_cancel_left]
  rw [List.nodup_iff_injective_getElem]
  intro a b hab
  have hlen : ((l.drop i).take d).length = d := by simp; omega
  have ha' : a.val < d := by have := a.isLt; omega
  have hb' : b.val < d := by have := b.isLt; omega
  have hget : l[i + a.val]'(by omega) = l[i + b.val]'(by omega) := by
    simpa [List.getElem_take, List.getElem_drop] using hab
  by_contra hne
  have hval_ne : a.val ≠ b.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hval_ne with hlt | hgt
  · have hmin := Nat.find_min hex (m := b.val - a.val) (by omega)
    exact hmin ⟨by omega, i + a.val, by omega,
      by simpa [Nat.add_assoc, Nat.add_sub_of_le (le_of_lt hlt)] using hget⟩
  · have hmin := Nat.find_min hex (m := a.val - b.val) (by omega)
    exact hmin ⟨by omega, i + b.val, by omega,
      by simpa [Nat.add_assoc, Nat.add_sub_of_le (le_of_lt hgt)] using hget.symm⟩

private lemma simplify_walk {N : ℕ} {Tag : Type} (arcs : List (Arc N Tag))
    (hno_neg : ∀ (u : Fin N) (c : List (Arc N Tag)),
      IsWalk arcs u u c → c ≠ [] → (c.map Arc.src).Nodup → 0 ≤ walkWt c) :
    ∀ (k : ℕ) (u v : Fin N) (p : List (Arc N Tag)),
      p.length ≤ k → IsWalk arcs u v p →
      ∃ (u' : Fin N) (q : List (Arc N Tag)),
        IsWalk arcs u' v q ∧ q.length < N ∧ walkWt q ≤ walkWt p := by
  intro k
  induction k with
  | zero =>
    intro u v p hlen hp
    have hp0 : p = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hp0
    cases hp with
    | nil _ =>
      exact ⟨u, [], IsWalk.nil u, by have := u.isLt; simp; omega, le_rfl⟩
  | succ k ih =>
    intro u v p hlen hp
    by_cases hnd : (walkVerts u p).Nodup
    · have hlt : p.length < N := by
        have hcard := List.Nodup.length_le_card hnd
        rw [walkVerts_length, Fintype.card_fin] at hcard
        omega
      exact ⟨u, p, hp, hlt, le_rfl⟩
    · rcases exists_min_dup (walkVerts u p) hnd with ⟨i, j, hij, hj_lt, hveq, hsub_nd⟩
      rw [walkVerts_length] at hj_lt
      have hj_le : j ≤ p.length := by omega
      rcases isWalk_subwalk hp (le_of_lt hij) hj_le with ⟨wi, wj, hwi, hwj, htake, hmid, hdrop⟩
      have hwij : wi = wj := hwi.symm.trans (hveq.trans hwj)
      subst hwij
      have hmid_ne : (p.drop i).take (j - i) ≠ [] := by
        intro hnil
        have := congrArg List.length hnil
        simp at this
        omega
      have hmid_nd : (((p.drop i).take (j - i)).map Arc.src).Nodup := by
        refine nodup_src_of_nodup_init_verts hmid ?_
        have hlen_mid : ((p.drop i).take (j - i)).length = j - i := by simp; omega
        have heq_verts :
            (walkVerts wi ((p.drop i).take (j - i))).take ((p.drop i).take (j - i)).length =
              ((walkVerts u p).drop i).take (j - i) := by
          rw [hlen_mid]
          refine List.ext_getElem ?_ ?_
          · simp [walkVerts]; omega
          · intro t ht1 ht2
            have ht : t < j - i := by simp [walkVerts] at ht1; omega
            cases t with
            | zero =>
              dsimp only [walkVerts] at ht1 ht2 ⊢
              simp only [List.getElem_take, List.getElem_cons_zero, List.getElem_drop, add_zero]
              exact hwi.symm
            | succ t' =>
              dsimp only [walkVerts] at ht1 ht2 ⊢
              simp only [List.getElem_take, List.getElem_cons_succ, List.getElem_map,
                List.getElem_drop]
              have hidx : (u :: p.map Arc.dst)[i + (t' + 1)]'(by simp; omega) =
                  (p.map Arc.dst)[i + t']'(by simp; omega) := by
                have hadd : i + (t' + 1) = (i + t') + 1 := by omega
                simp only [hadd, List.getElem_cons_succ]
              rw [hidx, List.getElem_map]
        rw [heq_verts]
        exact hsub_nd
      have hcyc_nonneg : 0 ≤ walkWt ((p.drop i).take (j - i)) :=
        hno_neg wi _ hmid hmid_ne hmid_nd
      let p' := p.take i ++ p.drop j
      have hp'_walk : IsWalk arcs u v p' := isWalk_append htake hdrop
      have hp_eq : p = p.take i ++ ((p.drop i).take (j - i) ++ p.drop j) := by
        have h1 : (p.drop i).take (j - i) ++ p.drop j = p.drop i := by
          have := List.take_append_drop (j - i) (p.drop i)
          rwa [List.drop_drop, Nat.add_sub_of_le (le_of_lt hij)] at this
        rw [h1, List.take_append_drop]
      have hwt_le : walkWt p' ≤ walkWt p := by
        have hwt_p : walkWt p = walkWt (p.take i) + walkWt ((p.drop i).take (j - i)) + walkWt (p.drop j) := by
          conv_lhs => rw [hp_eq]
          rw [walkWt_append, walkWt_append]
          ring
        have hwt_p' : walkWt p' = walkWt (p.take i) + walkWt (p.drop j) := walkWt_append _ _
        linarith
      have hp'_len : p'.length ≤ k := by
        simp [p']; omega
      rcases ih u v p' hp'_len hp'_walk with ⟨u', q, hq, hq_len, hq_wt⟩
      exact ⟨u', q, hq, hq_len, le_trans hq_wt hwt_le⟩

private def relax {N : ℕ} {Tag : Type} (arcs : List (Arc N Tag)) (d : Fin N → ℤ) (v : Fin N) : ℤ :=
  arcs.foldl (fun acc e => if e.dst = v then min acc (d e.src + e.wt) else acc) (d v)

private lemma relax_le_self {N : ℕ} {Tag : Type} (arcs : List (Arc N Tag)) (d : Fin N → ℤ) (v : Fin N) :
    relax arcs d v ≤ d v := by
  unfold relax
  suffices ∀ (l : List (Arc N Tag)) (init : ℤ),
      l.foldl (fun acc e => if e.dst = v then min acc (d e.src + e.wt) else acc) init ≤ init by
    exact this arcs (d v)
  intro l
  induction l with
  | nil => intro init; exact le_rfl
  | cons e l ih =>
    intro init
    simp only [List.foldl_cons]
    refine le_trans (ih _) ?_
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl

private lemma relax_le_arc {N : ℕ} {Tag : Type} (arcs : List (Arc N Tag)) (d : Fin N → ℤ)
    {e : Arc N Tag} (he : e ∈ arcs) :
    relax arcs d e.dst ≤ d e.src + e.wt := by
  unfold relax
  suffices ∀ (l : List (Arc N Tag)) (init : ℤ), e ∈ l →
      l.foldl (fun acc a => if a.dst = e.dst then min acc (d a.src + a.wt) else acc) init ≤ d e.src + e.wt by
    exact this arcs (d e.dst) he
  intro l
  induction l with
  | nil => intro _ h; cases h
  | cons a l ih =>
    intro init hmem
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hmem with rfl | hl
    · have hmono : ∀ (l' : List (Arc N Tag)) (x : ℤ),
          l'.foldl (fun acc b => if b.dst = e.dst then min acc (d b.src + b.wt) else acc) x ≤ x := by
        intro l'
        induction l' with
        | nil => intro x; exact le_rfl
        | cons b l'' ih' =>
          intro x
          simp only [List.foldl_cons]
          refine le_trans (ih' _) ?_
          split_ifs
          · exact min_le_left _ _
          · exact le_rfl
      refine le_trans (hmono l _) ?_
      simp
    · exact ih _ hl

private lemma relax_eq_self_or_arc {N : ℕ} {Tag : Type} (arcs : List (Arc N Tag)) (d : Fin N → ℤ) (v : Fin N) :
    relax arcs d v = d v ∨ ∃ e ∈ arcs, e.dst = v ∧ relax arcs d v = d e.src + e.wt := by
  unfold relax
  suffices ∀ (l : List (Arc N Tag)) (init : ℤ),
      let res := l.foldl (fun acc e => if e.dst = v then min acc (d e.src + e.wt) else acc) init
      res = init ∨ ∃ e ∈ l, e.dst = v ∧ res = d e.src + e.wt by
    exact this arcs (d v)
  intro l
  induction l with
  | nil => intro init; left; rfl
  | cons a l ih =>
    intro init
    simp only [List.foldl_cons]
    by_cases ha : a.dst = v
    · simp only [ha, ↓reduceIte]
      rcases ih (min init (d a.src + a.wt)) with hres | ⟨e, hel, hedst, hres⟩
      · rcases min_choice init (d a.src + a.wt) with hmin | hmin
        · left; exact hres.trans hmin
        · right; exact ⟨a, List.mem_cons_self, ha, hres.trans hmin⟩
      · right; exact ⟨e, List.mem_cons_of_mem a hel, hedst, hres⟩
    · simp only [ha, ↓reduceIte]
      rcases ih init with hres | ⟨e, hel, hedst, hres⟩
      · left; exact hres
      · right; exact ⟨e, List.mem_cons_of_mem a hel, hedst, hres⟩

private def bfDist {N : ℕ} {Tag : Type} (arcs : List (Arc N Tag)) : ℕ → Fin N → ℤ
  | 0, _ => 0
  | r + 1, v => relax arcs (bfDist arcs r) v

private lemma bfDist_le_walkWt {N : ℕ} {Tag : Type} (arcs : List (Arc N Tag)) :
    ∀ (r : ℕ) (u v : Fin N) (p : List (Arc N Tag)),
      IsWalk arcs u v p → p.length ≤ r → bfDist arcs r v ≤ walkWt p := by
  intro r
  induction r with
  | zero =>
    intro u v p hp hlen
    have hp0 : p = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hp0
    simp [bfDist, walkWt]
  | succ r ih =>
    intro u v p hp hlen
    cases hrev : p.reverse with
    | nil =>
      have hp0 : p = [] := List.reverse_eq_nil_iff.mp hrev
      subst hp0
      have hmono : ∀ t, bfDist arcs t v ≤ 0 := by
        intro t
        induction t with
        | zero => exact le_rfl
        | succ t iht => exact le_trans (relax_le_self arcs (bfDist arcs t) v) iht
      simpa [walkWt] using hmono (r + 1)
    | cons e rev_pre =>
      have hp_eq : p = rev_pre.reverse ++ [e] := by
        have := congrArg List.reverse hrev
        simpa using this
      have hlen_pre : rev_pre.reverse.length ≤ r := by
        have := congrArg List.length hp_eq
        simp only [List.length_append, List.length_cons, List.length_nil] at this
        omega
      have hp' : IsWalk arcs u v (rev_pre.reverse ++ [e]) := hp_eq ▸ hp
      rcases isWalk_take_drop hp' rev_pre.reverse.length (by simp) with
        ⟨w, _, htake, hdrop⟩
      rw [List.take_left] at htake
      rw [List.drop_left] at hdrop
      cases hdrop with
      | cons he hs hd hnil =>
        cases hnil
        have hstep : bfDist arcs (r + 1) e.dst ≤ bfDist arcs r e.src + e.wt :=
          relax_le_arc arcs (bfDist arcs r) he
        have hpre : bfDist arcs r e.src ≤ walkWt rev_pre.reverse := by
          rw [hs]
          exact ih u w rev_pre.reverse htake hlen_pre
        have hwt : walkWt p = walkWt rev_pre.reverse + e.wt := by
          rw [hp_eq, walkWt_append]
          simp [walkWt]
        rw [hd] at hstep
        linarith

private lemma exists_walk_eq_bfDist {N : ℕ} {Tag : Type} (arcs : List (Arc N Tag)) :
    ∀ (r : ℕ) (v : Fin N),
      ∃ (u : Fin N) (p : List (Arc N Tag)),
        IsWalk arcs u v p ∧ p.length ≤ r ∧ walkWt p = bfDist arcs r v := by
  intro r
  induction r with
  | zero =>
    intro v
    exact ⟨v, [], IsWalk.nil v, le_rfl, rfl⟩
  | succ r ih =>
    intro v
    rcases relax_eq_self_or_arc arcs (bfDist arcs r) v with hself | ⟨e, he, hedst, harc⟩
    · rcases ih v with ⟨u, p, hp, hlen, hwt⟩
      exact ⟨u, p, hp, Nat.le_succ_of_le hlen, hwt.trans hself.symm⟩
    · rcases ih e.src with ⟨u, p, hp, hlen, hwt⟩
      refine ⟨u, p ++ [e], ?_, ?_, ?_⟩
      · exact isWalk_append hp (IsWalk.cons he rfl hedst (IsWalk.nil v))
      · simp; omega
      · rw [walkWt_append, hwt]
        simp [walkWt, bfDist, harc]

private lemma potential_of_no_neg_simple_cycle {N : ℕ} {Tag : Type} (arcs : List (Arc N Tag))
    (hno_neg : ∀ (u : Fin N) (c : List (Arc N Tag)),
      IsWalk arcs u u c → c ≠ [] → (c.map Arc.src).Nodup → 0 ≤ walkWt c) :
    ∃ π : Fin N → ℤ, ∀ e ∈ arcs, π e.dst ≤ π e.src + e.wt := by
  refine ⟨bfDist arcs N, fun e he => ?_⟩
  rcases exists_walk_eq_bfDist arcs (N + 1) e.dst with ⟨u, p, hp, hlen, hwt⟩
  rcases simplify_walk arcs hno_neg (N + 1) u e.dst p hlen hp with ⟨u', q, hq, hq_len, hq_wt⟩
  have h1 : bfDist arcs N e.dst ≤ walkWt q := bfDist_le_walkWt arcs N u' e.dst q hq (le_of_lt hq_len)
  have h2 : bfDist arcs (N + 1) e.dst ≤ bfDist arcs N e.src + e.wt :=
    relax_le_arc arcs (bfDist arcs N) he
  linarith

/-! ### Part 3: Strong Integer Duality for `Hpl18aPricedAnchors` -/

private inductive ETag
  | add (i : ℕ)
  | rem (i : ℕ)
  | back (k : ℕ)
  | fwd (k : ℕ)
  deriving DecidableEq

private def cross {m : ℕ} (k : Fin m) (e : Arc (m + 1) ETag) : ℤ :=
  (if e.src.val ≤ k.val then 1 else 0) - (if e.dst.val ≤ k.val then 1 else 0)

private lemma sum_cross_cycle {m : ℕ} {arcs : List (Arc (m + 1) ETag)}
    {u : Fin (m + 1)} {c : List (Arc (m + 1) ETag)}
    (hc : IsWalk arcs u u c) (k : Fin m) :
    (c.map (cross k)).sum = 0 := by
  suffices ∀ {u v : Fin (m + 1)} {p : List (Arc (m + 1) ETag)},
      IsWalk arcs u v p →
      (p.map (cross k)).sum =
        (if u.val ≤ k.val then (1 : ℤ) else 0) - (if v.val ≤ k.val then 1 else 0) by
    have := this hc
    linarith
  intro u v p hp
  induction hp with
  | nil u => simp
  | @cons u w v e p _ hs hd _ ih =>
    simp only [List.map_cons, List.sum_cons, cross, hs, hd, ih]
    ring

private lemma strong_duality (T I : Finset ℕ) (L R d c : ℕ → ℕ)
    (hokI : ∀ x ∈ T, d x ≤ (I.filter (fun i => L i ≤ x ∧ x ≤ R i)).card) :
    ∃ (J : Finset ℕ) (y : ℕ → ℕ),
      J ⊆ I ∧
      (∀ x ∈ T, d x ≤ (J.filter (fun i => L i ≤ x ∧ x ≤ R i)).card) ∧
      (∑ i ∈ J, c i) + ∑ i ∈ I, ((∑ x ∈ T.filter (fun x => L i ≤ x ∧ x ≤ R i), y x) - c i) =
        ∑ x ∈ T, d x * y x := by
  classical
  let C : ℕ → ℕ → Prop := fun i x => L i ≤ x ∧ x ≤ R i
  let ok : Finset ℕ → Prop := fun J => ∀ x ∈ T, d x ≤ (J.filter (fun i => C i x)).card
  let cost : Finset ℕ → ℕ := fun J => ∑ i ∈ J, c i
  -- Pick J ⊆ I minimizing cost J among feasible subsets
  let feas : Finset (Finset ℕ) := I.powerset.filter ok
  have hfeas_ne : feas.Nonempty := ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self I, hokI⟩⟩
  rcases Finset.exists_min_image feas cost hfeas_ne with ⟨J, hJ_mem, hJ_min⟩
  have hJI : J ⊆ I := Finset.mem_powerset.mp (Finset.mem_filter.mp hJ_mem).1
  have hJok : ok J := (Finset.mem_filter.mp hJ_mem).2
  have hJ_opt : ∀ J' : Finset ℕ, J' ⊆ I → ok J' → cost J ≤ cost J' := fun J' hJ'I hJ'ok =>
    hJ_min J' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hJ'I, hJ'ok⟩)
  -- Order T as t : Fin m ↪o ℕ
  let m := T.card
  let t : Fin m ↪o ℕ := T.orderEmbOfFin rfl
  have ht_mem : ∀ k : Fin m, t k ∈ T := fun k => T.orderEmbOfFin_mem rfl k
  have ht_surj : ∀ x ∈ T, ∃ k : Fin m, t k = x := by
    intro x hx
    have hmem : x ∈ Set.range t := by
      rw [Finset.range_orderEmbOfFin]
      exact hx
    exact hmem
  -- For each i, compute covered Fin m indices
  let S : ℕ → Finset (Fin m) := fun i => Finset.univ.filter (fun k => C i (t k))
  let lo : (i : ℕ) → (S i).Nonempty → Fin (m + 1) := fun i h =>
    ⟨((S i).min' h).val, Nat.lt_succ_of_lt ((S i).min' h).isLt⟩
  let hi : (i : ℕ) → (S i).Nonempty → Fin (m + 1) := fun i h =>
    ⟨((S i).max' h).val + 1, Nat.succ_lt_succ ((S i).max' h).isLt⟩
  have hinterval : ∀ (i : ℕ) (h : (S i).Nonempty) (k : Fin m),
      C i (t k) ↔ (lo i h).val ≤ k.val ∧ k.val < (hi i h).val := by
    intro i h k
    simp only [lo, hi]
    constructor
    · intro hC
      have hk : k ∈ S i := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hC⟩
      have hle1 : (S i).min' h ≤ k := Finset.min'_le (S i) k hk
      have hle2 : k ≤ (S i).max' h := Finset.le_max' (S i) k hk
      exact ⟨hle1, Nat.lt_succ_of_le hle2⟩
    · rintro ⟨h1, h2⟩
      have hle1 : (S i).min' h ≤ k := h1
      have hle2 : k ≤ (S i).max' h := Nat.lt_succ_iff.mp h2
      have hminC : C i (t ((S i).min' h)) := (Finset.mem_filter.mp (Finset.min'_mem (S i) h)).2
      have hmaxC : C i (t ((S i).max' h)) := (Finset.mem_filter.mp (Finset.max'_mem (S i) h)).2
      exact ⟨le_trans hminC.1 (t.monotone hle1), le_trans (t.monotone hle2) hmaxC.2⟩
  -- Build residual arcs on Fin (m + 1)
  let addArcs : List (Arc (m + 1) ETag) :=
    (I \ J).toList.filterMap fun i =>
      if h : (S i).Nonempty then some ⟨lo i h, hi i h, (c i : ℤ), ETag.add i⟩ else none
  let remArcs : List (Arc (m + 1) ETag) :=
    J.toList.filterMap fun i =>
      if h : (S i).Nonempty then some ⟨hi i h, lo i h, -(c i : ℤ), ETag.rem i⟩ else none
  let backArcs : List (Arc (m + 1) ETag) :=
    (List.finRange m).map fun k =>
      ⟨⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩, ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩, 0, ETag.back k.val⟩
  let fwdArcs : List (Arc (m + 1) ETag) :=
    (List.finRange m).filterMap fun k =>
      if d (t k) < (J.filter (fun i => C i (t k))).card then
        some ⟨⟨k.val, Nat.lt_succ_of_lt k.isLt⟩, ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩, 0, ETag.fwd k.val⟩
      else none
  let arcs : List (Arc (m + 1) ETag) := addArcs ++ remArcs ++ backArcs ++ fwdArcs
  -- Characterize arc membership
  have hmem_add : ∀ {i : ℕ} (hi_mem : i ∈ I \ J) (hS : (S i).Nonempty),
      (⟨lo i hS, hi i hS, (c i : ℤ), ETag.add i⟩ : Arc (m + 1) ETag) ∈ arcs := by
    intro i hi_mem hS
    simp only [arcs, List.mem_append]
    left; left; left
    rw [List.mem_filterMap]
    exact ⟨i, Finset.mem_toList.mpr hi_mem, by simp [hS]⟩
  have hmem_rem : ∀ {i : ℕ} (hi_mem : i ∈ J) (hS : (S i).Nonempty),
      (⟨hi i hS, lo i hS, -(c i : ℤ), ETag.rem i⟩ : Arc (m + 1) ETag) ∈ arcs := by
    intro i hi_mem hS
    simp only [arcs, List.mem_append]
    left; left; right
    rw [List.mem_filterMap]
    exact ⟨i, Finset.mem_toList.mpr hi_mem, by simp [hS]⟩
  have hmem_back : ∀ k : Fin m,
      (⟨⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩, ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩, 0, ETag.back k.val⟩ :
        Arc (m + 1) ETag) ∈ arcs := by
    intro k
    simp only [arcs, List.mem_append]
    left; right
    exact List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩
  have hmem_fwd : ∀ (k : Fin m), d (t k) < (J.filter (fun i => C i (t k))).card →
      (⟨⟨k.val, Nat.lt_succ_of_lt k.isLt⟩, ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩, 0, ETag.fwd k.val⟩ :
        Arc (m + 1) ETag) ∈ arcs := by
    intro k hlt
    simp only [arcs, List.mem_append]
    right
    rw [List.mem_filterMap]
    exact ⟨k, List.mem_finRange k, by simp [hlt]⟩
  -- Properties of any e ∈ arcs
  have harc_prop : ∀ e ∈ arcs,
      (∃ (i : ℕ) (hS : (S i).Nonempty), i ∈ I \ J ∧ e = ⟨lo i hS, hi i hS, (c i : ℤ), ETag.add i⟩) ∨
      (∃ (i : ℕ) (hS : (S i).Nonempty), i ∈ J ∧ e = ⟨hi i hS, lo i hS, -(c i : ℤ), ETag.rem i⟩) ∨
      (∃ k : Fin m, e = ⟨⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩, ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩, 0, ETag.back k.val⟩) ∨
      (∃ k : Fin m, d (t k) < (J.filter (fun i => C i (t k))).card ∧
        e = ⟨⟨k.val, Nat.lt_succ_of_lt k.isLt⟩, ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩, 0, ETag.fwd k.val⟩) := by
    intro e he
    simp only [arcs, List.mem_append] at he
    rcases he with ((he | he) | he) | he
    · left
      rw [List.mem_filterMap] at he
      rcases he with ⟨i, hi_mem, hsome⟩
      split_ifs at hsome with hS
      · cases hsome
        exact ⟨i, hS, Finset.mem_toList.mp hi_mem, rfl⟩
    · right; left
      rw [List.mem_filterMap] at he
      rcases he with ⟨i, hi_mem, hsome⟩
      split_ifs at hsome with hS
      · cases hsome
        exact ⟨i, hS, Finset.mem_toList.mp hi_mem, rfl⟩
    · right; right; left
      rcases List.mem_map.mp he with ⟨k, _, rfl⟩
      exact ⟨k, rfl⟩
    · right; right; right
      rw [List.mem_filterMap] at he
      rcases he with ⟨k, _, hsome⟩
      split_ifs at hsome with hlt
      · cases hsome
        exact ⟨k, hlt, rfl⟩
  -- Prove no negative simple cycle
  have hno_neg : ∀ (u : Fin (m + 1)) (cyc : List (Arc (m + 1) ETag)),
      IsWalk arcs u u cyc → cyc ≠ [] → (cyc.map Arc.src).Nodup → 0 ≤ walkWt cyc := by
    intro u cyc hcyc _ hnd_src
    have hcyc_mem : ∀ e ∈ cyc, e ∈ arcs := by
      have : ∀ {u v : Fin (m + 1)} {p : List (Arc (m + 1) ETag)},
          IsWalk arcs u v p → ∀ e ∈ p, e ∈ arcs := by
        intro u v p hp
        induction hp with
        | nil _ => intro _ h; cases h
        | cons he _ _ _ ih =>
          intro e' he'
          rcases List.mem_cons.mp he' with rfl | hl
          · exact he
          · exact ih e' hl
      exact this hcyc
    -- Extract Add and Rem lists (proven Nodup from hnd_src!)
    let addList : List ℕ := cyc.filterMap fun e =>
      match e.tag with | ETag.add i => some i | _ => none
    let remList : List ℕ := cyc.filterMap fun e =>
      match e.tag with | ETag.rem i => some i | _ => none
    have hadd_nd : addList.Nodup := by
      suffices ∀ (l : List (Arc (m + 1) ETag)), (∀ e ∈ l, e ∈ arcs) → (l.map Arc.src).Nodup →
          (l.filterMap fun e => match e.tag with | ETag.add i => some i | _ => none).Nodup by
        exact this cyc hcyc_mem hnd_src
      intro l
      induction l with
      | nil => intro _ _; exact List.nodup_nil
      | cons e l ih =>
        intro hmem hnd
        simp only [List.map_cons, List.nodup_cons] at hnd
        have hmem_l : ∀ e' ∈ l, e' ∈ arcs := fun e' he' => hmem e' (List.mem_cons_of_mem e he')
        have ih_l := ih hmem_l hnd.2
        rcases harc_prop e (hmem e List.mem_cons_self) with
          ⟨i, hS, hiIJ, rfl⟩ | ⟨i, hS, hiJ, rfl⟩ | ⟨k, rfl⟩ | ⟨k, _, rfl⟩
        · simp only [List.filterMap_cons, List.nodup_cons]
          refine ⟨?_, ih_l⟩
          intro hdup
          rw [List.mem_filterMap] at hdup
          rcases hdup with ⟨e', he'l, htag⟩
          rcases harc_prop e' (hmem_l e' he'l) with
            ⟨i', hS', _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩
          · simp only [Option.some.injEq] at htag
            subst htag
            have : lo i' hS = lo i' hS' := rfl
            exact hnd.1 (List.mem_map.mpr ⟨_, he'l, this.symm⟩)
          · simp at htag
          · simp at htag
          · simp at htag
        · simpa using ih_l
        · simpa using ih_l
        · simpa using ih_l
    have hrem_nd : remList.Nodup := by
      suffices ∀ (l : List (Arc (m + 1) ETag)), (∀ e ∈ l, e ∈ arcs) → (l.map Arc.src).Nodup →
          (l.filterMap fun e => match e.tag with | ETag.rem i => some i | _ => none).Nodup by
        exact this cyc hcyc_mem hnd_src
      intro l
      induction l with
      | nil => intro _ _; exact List.nodup_nil
      | cons e l ih =>
        intro hmem hnd
        simp only [List.map_cons, List.nodup_cons] at hnd
        have hmem_l : ∀ e' ∈ l, e' ∈ arcs := fun e' he' => hmem e' (List.mem_cons_of_mem e he')
        have ih_l := ih hmem_l hnd.2
        rcases harc_prop e (hmem e List.mem_cons_self) with
          ⟨i, hS, hiIJ, rfl⟩ | ⟨i, hS, hiJ, rfl⟩ | ⟨k, rfl⟩ | ⟨k, _, rfl⟩
        · simpa using ih_l
        · simp only [List.filterMap_cons, List.nodup_cons]
          refine ⟨?_, ih_l⟩
          intro hdup
          rw [List.mem_filterMap] at hdup
          rcases hdup with ⟨e', he'l, htag⟩
          rcases harc_prop e' (hmem_l e' he'l) with
            ⟨_, _, _, rfl⟩ | ⟨i', hS', _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩
          · simp at htag
          · simp only [Option.some.injEq] at htag
            subst htag
            have : hi i' hS = hi i' hS' := rfl
            exact hnd.1 (List.mem_map.mpr ⟨_, he'l, this.symm⟩)
          · simp at htag
          · simp at htag
        · simpa using ih_l
        · simpa using ih_l
    let Add : Finset ℕ := addList.toFinset
    let Rem : Finset ℕ := remList.toFinset
    have hAdd_sub : Add ⊆ I \ J := by
      intro i hi
      rw [List.mem_toFinset, List.mem_filterMap] at hi
      rcases hi with ⟨e, hec, htag⟩
      rcases harc_prop e (hcyc_mem e hec) with
        ⟨i', _, hi'IJ, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩
      · simp only [Option.some.injEq] at htag; rwa [← htag]
      · simp at htag
      · simp at htag
      · simp at htag
    have hRem_sub : Rem ⊆ J := by
      intro i hi
      rw [List.mem_toFinset, List.mem_filterMap] at hi
      rcases hi with ⟨e, hec, htag⟩
      rcases harc_prop e (hcyc_mem e hec) with
        ⟨_, _, _, rfl⟩ | ⟨i', _, hi'J, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩
      · simp at htag
      · simp only [Option.some.injEq] at htag; rwa [← htag]
      · simp at htag
      · simp at htag
    -- Relate walkWt cyc to cost Add - cost Rem
    have hwt_eq : walkWt cyc = (∑ i ∈ Add, (c i : ℤ)) - (∑ i ∈ Rem, (c i : ℤ)) := by
      have hlist : ∀ (l : List (Arc (m + 1) ETag)), (∀ e ∈ l, e ∈ arcs) →
          walkWt l =
            ((l.filterMap fun e => match e.tag with | ETag.add i => some i | _ => none).map (fun i => (c i : ℤ))).sum -
            ((l.filterMap fun e => match e.tag with | ETag.rem i => some i | _ => none).map (fun i => (c i : ℤ))).sum := by
        intro l
        induction l with
        | nil => intro _; simp [walkWt]
        | cons e l ih =>
          intro hmem
          have ih_l := ih (fun e' he' => hmem e' (List.mem_cons_of_mem e he'))
          rcases harc_prop e (hmem e List.mem_cons_self) with
            ⟨i, _, _, rfl⟩ | ⟨i, _, _, rfl⟩ | ⟨k, rfl⟩ | ⟨k, _, rfl⟩ <;>
            · simp only [walkWt_cons, List.filterMap_cons, List.map_cons, List.sum_cons, ih_l]
              ring
      rw [hlist cyc hcyc_mem]
      rw [List.sum_toFinset _ hadd_nd, List.sum_toFinset _ hrem_nd]
    -- Relate cross k to Add, Rem, back, fwd
    have hcross_eq : ∀ k : Fin m,
        (((Add.filter (fun i => C i (t k))).card : ℤ) - ((Rem.filter (fun i => C i (t k))).card : ℤ)) +
        ((cyc.countP (fun e => e.tag == ETag.fwd k.val) : ℤ) - (cyc.countP (fun e => e.tag == ETag.back k.val) : ℤ)) =
          0 := by
      intro k
      rw [← sum_cross_cycle hcyc k]
      have hlist : ∀ (l : List (Arc (m + 1) ETag)), (∀ e ∈ l, e ∈ arcs) →
          (l.map (cross k)).sum =
            (((l.filterMap fun e => match e.tag with | ETag.add i => some i | _ => none).countP (fun i => decide (C i (t k))) : ℤ) -
             ((l.filterMap fun e => match e.tag with | ETag.rem i => some i | _ => none).countP (fun i => decide (C i (t k))) : ℤ)) +
            ((l.countP (fun e => e.tag == ETag.fwd k.val) : ℤ) -
             (l.countP (fun e => e.tag == ETag.back k.val) : ℤ)) := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons e l ih =>
          intro hmem
          have ih_l := ih (fun e' he' => hmem e' (List.mem_cons_of_mem e he'))
          rcases harc_prop e (hmem e List.mem_cons_self) with
            ⟨i, hS, _, rfl⟩ | ⟨i, hS, _, rfl⟩ | ⟨j, rfl⟩ | ⟨j, _, rfl⟩
          · have hce : cross k ⟨lo i hS, hi i hS, (c i : ℤ), ETag.add i⟩ =
                if C i (t k) then 1 else 0 := by
              unfold cross
              simp only [hinterval i hS k]
              have hlt : (lo i hS).val < (hi i hS).val := by
                simp only [lo, hi]
                have := Finset.min'_le (S i) ((S i).max' hS) (Finset.max'_mem (S i) hS)
                omega
              split_ifs <;> omega
            simp only [List.map_cons, List.sum_cons, List.filterMap_cons, List.countP_cons,
              hce, ih_l, beq_iff_eq, reduceCtorEq, ↓reduceIte]
            by_cases hC : C i (t k)
            · simp [hC]; ring
            · simp [hC]
          · have hce : cross k ⟨hi i hS, lo i hS, -(c i : ℤ), ETag.rem i⟩ =
                if C i (t k) then -1 else 0 := by
              unfold cross
              simp only [hinterval i hS k]
              have hlt : (lo i hS).val < (hi i hS).val := by
                simp only [lo, hi]
                have := Finset.min'_le (S i) ((S i).max' hS) (Finset.max'_mem (S i) hS)
                omega
              split_ifs <;> omega
            simp only [List.map_cons, List.sum_cons, List.filterMap_cons, List.countP_cons,
              hce, ih_l, beq_iff_eq, reduceCtorEq, ↓reduceIte]
            by_cases hC : C i (t k)
            · simp [hC]; ring
            · simp [hC]
          · have hce : cross k ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, 0, ETag.back j.val⟩ =
                if j.val = k.val then -1 else 0 := by
              unfold cross
              by_cases hjk : j.val = k.val
              · simp [hjk]
              · by_cases h1 : j.val + 1 ≤ k.val <;> by_cases h2 : j.val ≤ k.val <;>
                  simp only [h1, h2, hjk, ↓reduceIte] <;> omega
            simp only [List.map_cons, List.sum_cons, List.filterMap_cons, List.countP_cons,
              hce, ih_l, beq_iff_eq, ETag.back.injEq, reduceCtorEq]
            by_cases hjk : j.val = k.val
            · simp [hjk]; ring
            · simp [hjk]
          · have hce : cross k ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, 0, ETag.fwd j.val⟩ =
                if j.val = k.val then 1 else 0 := by
              unfold cross
              by_cases hjk : j.val = k.val
              · simp [hjk]
              · by_cases h1 : j.val + 1 ≤ k.val <;> by_cases h2 : j.val ≤ k.val <;>
                  simp only [h1, h2, hjk, ↓reduceIte] <;> omega
            simp only [List.map_cons, List.sum_cons, List.filterMap_cons, List.countP_cons,
              hce, ih_l, beq_iff_eq, ETag.fwd.injEq, reduceCtorEq]
            by_cases hjk : j.val = k.val
            · simp [hjk]; ring
            · simp [hjk]
      rw [hlist cyc hcyc_mem]
      have hcount_add :
          (addList.countP (fun i => decide (C i (t k)))) = (Add.filter (fun i => C i (t k))).card := by
        rw [List.countP_eq_length_filter]
        have hnd_f : (addList.filter (fun i => decide (C i (t k)))).Nodup := hadd_nd.filter _
        rw [← List.toFinset_card_of_nodup hnd_f]
        congr 1
        ext i
        simp [Add]
      have hcount_rem :
          (remList.countP (fun i => decide (C i (t k)))) = (Rem.filter (fun i => C i (t k))).card := by
        rw [List.countP_eq_length_filter]
        have hnd_f : (remList.filter (fun i => decide (C i (t k)))).Nodup := hrem_nd.filter _
        rw [← List.toFinset_card_of_nodup hnd_f]
        congr 1
        ext i
        simp [Rem]
      rw [hcount_add, hcount_rem]
    -- At most one fwd k edge in cyc (since hnd_src!)
    have hfwd_le_one : ∀ k : Fin m,
        cyc.countP (fun e => e.tag == ETag.fwd k.val) ≤ 1 := by
      intro k
      suffices ∀ (l : List (Arc (m + 1) ETag)), (∀ e ∈ l, e ∈ arcs) → (l.map Arc.src).Nodup →
          l.countP (fun e => e.tag == ETag.fwd k.val) ≤ 1 by
        exact this cyc hcyc_mem hnd_src
      intro l
      induction l with
      | nil => intro _ _; simp
      | cons e l ih =>
        intro hmem hnd
        simp only [List.map_cons, List.nodup_cons] at hnd
        have hmem_l : ∀ e' ∈ l, e' ∈ arcs := fun e' he' => hmem e' (List.mem_cons_of_mem e he')
        have ih_l := ih hmem_l hnd.2
        by_cases htag : (e.tag == ETag.fwd k.val) = true
        · simp only [List.countP_cons, htag, ↓reduceIte]
          have hzero : l.countP (fun e' => e'.tag == ETag.fwd k.val) = 0 := by
            rw [List.countP_eq_zero]
            intro e' he'l htag'
            rw [beq_iff_eq] at htag htag'
            have hsrc_e : e.src = ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ := by
              rcases harc_prop e (hmem e List.mem_cons_self) with
                ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨j, _, rfl⟩
              · cases htag
              · cases htag
              · cases htag
              · injection htag with hjk
                exact Fin.ext hjk
            have hsrc_e' : e'.src = ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ := by
              rcases harc_prop e' (hmem_l e' he'l) with
                ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨j, _, rfl⟩
              · cases htag'
              · cases htag'
              · cases htag'
              · injection htag' with hjk
                exact Fin.ext hjk
            exact hnd.1 (List.mem_map.mpr ⟨e', he'l, hsrc_e'.trans hsrc_e.symm⟩)
          omega
        · simp only [List.countP_cons, htag, Bool.false_eq_true, ↓reduceIte]
          exact ih_l
    -- If fwd k appears in cyc, then d (t k) < cover_J (t k)
    have hfwd_strict : ∀ k : Fin m,
        0 < cyc.countP (fun e => e.tag == ETag.fwd k.val) →
        d (t k) < (J.filter (fun i => C i (t k))).card := by
      intro k hpos
      rw [List.countP_pos_iff] at hpos
      rcases hpos with ⟨e, hec, htag⟩
      rw [beq_iff_eq] at htag
      rcases harc_prop e (hcyc_mem e hec) with
        ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨j, hlt, rfl⟩
      · cases htag
      · cases htag
      · cases htag
      · injection htag with hjk
        have hjk' : j = k := Fin.ext hjk
        rwa [← hjk']
    -- Construct J' = (J \ Rem) ∪ Add and prove ok J'
    let J' : Finset ℕ := (J \ Rem) ∪ Add
    have hJ'I : J' ⊆ I := by
      intro i hi
      rcases Finset.mem_union.mp hi with h1 | h2
      · exact hJI (Finset.mem_sdiff.mp h1).1
      · exact (Finset.mem_sdiff.mp (hAdd_sub h2)).1
    have hdisj : Disjoint (J \ Rem) Add := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      exact (Finset.mem_sdiff.mp (hAdd_sub h2)).2 (Finset.mem_sdiff.mp h1).1
    have hJ'ok : ok J' := by
      intro x hx
      rcases ht_surj x hx with ⟨k, rfl⟩
      have hcard_eq :
          ((J'.filter (fun i => C i (t k))).card : ℤ) =
            ((J.filter (fun i => C i (t k))).card : ℤ) -
            ((Rem.filter (fun i => C i (t k))).card : ℤ) +
            ((Add.filter (fun i => C i (t k))).card : ℤ) := by
        have hfilt : J'.filter (fun i => C i (t k)) =
            (J.filter (fun i => C i (t k)) \ Rem.filter (fun i => C i (t k))) ∪
            Add.filter (fun i => C i (t k)) := by
          ext i
          simp only [J', Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
          tauto
        have hdisj_f : Disjoint
            (J.filter (fun i => C i (t k)) \ Rem.filter (fun i => C i (t k)))
            (Add.filter (fun i => C i (t k))) := by
          rw [Finset.disjoint_left]
          intro i h1 h2
          exact (Finset.mem_sdiff.mp (hAdd_sub (Finset.mem_filter.mp h2).1)).2
            (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).1
        have hsub_f : Rem.filter (fun i => C i (t k)) ⊆ J.filter (fun i => C i (t k)) :=
          Finset.filter_subset_filter _ hRem_sub
        have hsdiff_card :
            (J.filter (fun i => C i (t k)) \ Rem.filter (fun i => C i (t k))).card +
            (Rem.filter (fun i => C i (t k))).card = (J.filter (fun i => C i (t k))).card :=
          Finset.card_sdiff_add_card_eq_card hsub_f
        rw [hfilt, Finset.card_union_of_disjoint hdisj_f]
        omega
      have hbal := hcross_eq k
      have hfwd1 := hfwd_le_one k
      have hJok_k := hJok (t k) (ht_mem k)
      by_cases hfwd0 : cyc.countP (fun e => e.tag == ETag.fwd k.val) = 0
      · omega
      · have hstrict := hfwd_strict k (by omega)
        omega
    have hcost_opt := hJ_opt J' hJ'I hJ'ok
    have hcost_rel : (cost J' : ℤ) = (cost J : ℤ) - (∑ i ∈ Rem, (c i : ℤ)) + (∑ i ∈ Add, (c i : ℤ)) := by
      unfold cost
      rw [Finset.sum_union hdisj]
      have hsdiff : (∑ i ∈ J \ Rem, c i) + (∑ i ∈ Rem, c i) = ∑ i ∈ J, c i :=
        Finset.sum_sdiff hRem_sub
      have hsdiffZ :
          ((∑ i ∈ J \ Rem, c i : ℕ) : ℤ) + ((∑ i ∈ Rem, c i : ℕ) : ℤ) = ((∑ i ∈ J, c i : ℕ) : ℤ) := by
        exact_mod_cast hsdiff
      rw [Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
      rw [Nat.cast_sum, Nat.cast_sum] at hsdiffZ
      linarith
    linarith [hwt_eq, hcost_rel, Nat.cast_le (α := ℤ).mpr hcost_opt]
  -- Apply Bellman-Ford to obtain integer potential π : Fin (m + 1) → ℤ
  rcases potential_of_no_neg_simple_cycle arcs hno_neg with ⟨π, hπ⟩
  -- Define yk : Fin m → ℕ and y : ℕ → ℕ
  have hπ_mono : ∀ k : Fin m, π ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ ≤ π ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ := by
    intro k
    have h := hπ _ (hmem_back k)
    linarith
  let yk : Fin m → ℕ := fun k => (π ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ - π ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩).toNat
  have hyk_cast : ∀ k : Fin m,
      (yk k : ℤ) = π ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ - π ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ := by
    intro k
    exact Int.toNat_of_nonneg (by linarith [hπ_mono k])
  let y : ℕ → ℕ := fun x =>
    if h : ∃ k : Fin m, t k = x then yk (Classical.choose h) else 0
  have hy_t : ∀ k : Fin m, y (t k) = yk k := by
    intro k
    have hex : ∃ k' : Fin m, t k' = t k := ⟨k, rfl⟩
    simp only [y, hex, ↓reduceDIte]
    congr 1
    exact t.injective (Classical.choose_spec hex)
  -- Telescoping sum of y over T.filter (C i)
  have hsum_y_interval : ∀ (i : ℕ) (hS : (S i).Nonempty),
      ((∑ x ∈ T.filter (C i), y x : ℕ) : ℤ) = π (hi i hS) - π (lo i hS) := by
    intro i hS
    have hbij :
        (∑ x ∈ T.filter (C i), y x) =
          ∑ k ∈ Finset.Ico (lo i hS).val (hi i hS).val,
            if hk : k < m then yk ⟨k, hk⟩ else 0 := by
      have h1 : (∑ x ∈ T.filter (C i), y x) = ∑ k ∈ S i, yk k := by
        refine Finset.sum_bij (fun x _ => Classical.choose (ht_surj x (Finset.mem_filter.mp ‹_›).1))
          ?_ ?_ ?_ ?_
        · intro x hx
          have hxT := (Finset.mem_filter.mp hx).1
          have hxC := (Finset.mem_filter.mp hx).2
          have heq := Classical.choose_spec (ht_surj x hxT)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [heq]⟩
        · intro x₁ hx₁ x₂ hx₂ heq
          have h1 := Classical.choose_spec (ht_surj x₁ (Finset.mem_filter.mp hx₁).1)
          have h2 := Classical.choose_spec (ht_surj x₂ (Finset.mem_filter.mp hx₂).1)
          rw [← h1, ← h2, heq]
        · intro k hk
          refine ⟨t k, Finset.mem_filter.mpr ⟨ht_mem k, (Finset.mem_filter.mp hk).2⟩, ?_⟩
          exact t.injective (Classical.choose_spec (ht_surj (t k) (ht_mem k)))
        · intro x hx
          have heq := Classical.choose_spec (ht_surj x (Finset.mem_filter.mp hx).1)
          conv_lhs => rw [← heq]
          exact hy_t _
      rw [h1]
      refine Finset.sum_bij (fun k _ => k.val) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Ico]
        exact (hinterval i hS k).mp (Finset.mem_filter.mp hk).2
      · intro k₁ _ k₂ _ heq
        exact Fin.ext heq
      · intro n hn
        rw [Finset.mem_Ico] at hn
        have hnm : n < m := by
          have : (hi i hS).val ≤ m := Nat.succ_le_of_lt ((S i).max' hS).isLt
          omega
        refine ⟨⟨n, hnm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hinterval i hS ⟨n, hnm⟩).mpr hn⟩, rfl⟩
      · intro k _
        simp [k.isLt]
    rw [hbij, Nat.cast_sum]
    have htele : ∀ (a b : ℕ) (hab : a ≤ b) (hbm : b ≤ m),
        (∑ k ∈ Finset.Ico a b, (if hk : k < m then (yk ⟨k, hk⟩ : ℤ) else 0)) =
          π ⟨b, Nat.lt_succ_of_le hbm⟩ - π ⟨a, Nat.lt_succ_of_le (le_trans hab hbm)⟩ := by
      intro a b hab hbm
      induction b with
      | zero =>
        have ha0 : a = 0 := by omega
        subst ha0
        simp
      | succ b ih =>
        by_cases hab' : a ≤ b
        · have hIco : Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by
            ext x
            simp only [Finset.mem_Ico, Finset.mem_insert]
            omega
          have hnotmem : b ∉ Finset.Ico a b := by simp
          rw [hIco, Finset.sum_insert hnotmem, ih hab' (Nat.le_of_succ_le hbm)]
          have hbm' : b < m := by omega
          simp only [hbm', ↓reduceDIte, hyk_cast ⟨b, hbm'⟩]
          ring
        · have hab_eq : a = b + 1 := by omega
          subst hab_eq
          simp
    have hcast_eq :
        (∑ k ∈ Finset.Ico (lo i hS).val (hi i hS).val,
          ((if hk : k < m then yk ⟨k, hk⟩ else 0 : ℕ) : ℤ)) =
        ∑ k ∈ Finset.Ico (lo i hS).val (hi i hS).val,
          (if hk : k < m then (yk ⟨k, hk⟩ : ℤ) else 0) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> simp
    rw [hcast_eq]
    have hlo_le : (lo i hS).val ≤ (hi i hS).val := by
      simp only [lo, hi]
      have := Finset.min'_le (S i) ((S i).max' hS) (Finset.max'_mem (S i) hS)
      omega
    have hhi_le : (hi i hS).val ≤ m := Nat.succ_le_of_lt ((S i).max' hS).isLt
    exact htele (lo i hS).val (hi i hS).val hlo_le hhi_le
  -- Complementary slackness for i ∈ I \ J
  have hpen_out : ∀ i ∈ I \ J, (∑ x ∈ T.filter (C i), y x) - c i = 0 := by
    intro i hiIJ
    by_cases hS : (S i).Nonempty
    · have hle := hπ _ (hmem_add hiIJ hS)
      have hsum := hsum_y_interval i hS
      have hle_nat : (∑ x ∈ T.filter (C i), y x) ≤ c i := by
        have : ((∑ x ∈ T.filter (C i), y x : ℕ) : ℤ) ≤ (c i : ℤ) := by linarith
        exact Nat.cast_le.mp this
      omega
    · have hempty : T.filter (C i) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x hxT hxC
        rcases ht_surj x hxT with ⟨k, rfl⟩
        exact hS ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hxC⟩⟩
      simp [hempty]
  -- Complementary slackness for i ∈ J
  have hpen_in : ∀ i ∈ J,
      c i + ((∑ x ∈ T.filter (C i), y x) - c i) = ∑ x ∈ T.filter (C i), y x := by
    intro i hiJ
    by_cases hS : (S i).Nonempty
    · have hle := hπ _ (hmem_rem hiJ hS)
      have hsum := hsum_y_interval i hS
      have hge_nat : c i ≤ ∑ x ∈ T.filter (C i), y x := by
        have : (c i : ℤ) ≤ ((∑ x ∈ T.filter (C i), y x : ℕ) : ℤ) := by linarith
        exact Nat.cast_le.mp this
      omega
    · have hempty : T.filter (C i) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x hxT hxC
        rcases ht_surj x hxT with ⟨k, rfl⟩
        exact hS ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hxC⟩⟩
      -- Since i covers no target in T, J.erase i is still feasible, so c i = 0
      have hok_erase : ok (J.erase i) := by
        intro x hxT
        have hnotC : ¬ C i x := fun hxC =>
          Finset.notMem_empty x (hempty ▸ Finset.mem_filter.mpr ⟨hxT, hxC⟩)
        have hfeq : (J.erase i).filter (fun i' => C i' x) = J.filter (fun i' => C i' x) := by
          ext i'
          simp only [Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨fun h' => hnotC (h' ▸ h.2), h.1⟩, h.2⟩⟩
        rw [hfeq]
        exact hJok x hxT
      have hopt_e := hJ_opt (J.erase i) (Finset.Subset.trans (Finset.erase_subset i J) hJI) hok_erase
      have hcost_e : cost J = c i + cost (J.erase i) :=
        (Finset.add_sum_erase J c hiJ).symm
      have hci0 : c i = 0 := by omega
      simp [hempty, hci0]
  -- Complementary slackness for targets x ∈ T
  have htarget_cs : ∀ x ∈ T, (J.filter (fun i => C i x)).card * y x = d x * y x := by
    intro x hxT
    rcases ht_surj x hxT with ⟨k, rfl⟩
    have hJok_k := hJok (t k) hxT
    rcases eq_or_lt_of_le hJok_k with heq | hlt
    · rw [heq]
    · have hle := hπ _ (hmem_fwd k hlt)
      have hy0 : y (t k) = 0 := by
        rw [hy_t]
        have : (yk k : ℤ) = 0 := by linarith [hyk_cast k, hπ_mono k]
        exact Int.ofNat.inj this
      simp [hy0]
  -- Assemble final equality
  refine ⟨J, y, hJI, hJok, ?_⟩
  have hpen_split :
      (∑ i ∈ I, ((∑ x ∈ T.filter (C i), y x) - c i)) =
        (∑ i ∈ J, ((∑ x ∈ T.filter (C i), y x) - c i)) +
        (∑ i ∈ I \ J, ((∑ x ∈ T.filter (C i), y x) - c i)) := by
    rw [← Finset.sum_sdiff hJI, add_comm]
  have hout0 : (∑ i ∈ I \ J, ((∑ x ∈ T.filter (C i), y x) - c i)) = 0 :=
    Finset.sum_eq_zero hpen_out
  have hswap :
      (∑ i ∈ J, ∑ x ∈ T.filter (C i), y x) =
        ∑ x ∈ T, (J.filter (fun i => C i x)).card * y x := by
    have h1 :
        (∑ i ∈ J, ∑ x ∈ T.filter (C i), y x) =
          ∑ i ∈ J, ∑ x ∈ T, if C i x then y x else 0 :=
      Finset.sum_congr rfl fun i _ => Finset.sum_filter _ _
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  calc
    (∑ i ∈ J, c i) + ∑ i ∈ I, ((∑ x ∈ T.filter (C i), y x) - c i)
      = (∑ i ∈ J, c i) + ∑ i ∈ J, ((∑ x ∈ T.filter (C i), y x) - c i) := by
          rw [hpen_split, hout0, add_zero]
    _ = ∑ i ∈ J, (c i + ((∑ x ∈ T.filter (C i), y x) - c i)) :=
          (Finset.sum_add_distrib).symm
    _ = ∑ i ∈ J, ∑ x ∈ T.filter (C i), y x :=
          Finset.sum_congr rfl hpen_in
    _ = ∑ x ∈ T, (J.filter (fun i => C i x)).card * y x := hswap
    _ = ∑ x ∈ T, d x * y x := Finset.sum_congr rfl htarget_cs

end Hpl18aPricedAnchorsAux

theorem Conjectures.Goldbach.Hpl18aPricedAnchors : (by
  classical
  exact
    ∀ (T I : Finset ℕ) (L R : ℕ → ℕ),
    let C := fun i x : ℕ => L i ≤ x ∧ x ≤ R i

    ∀ d c : ℕ → ℕ,
    let ok := fun J : Finset ℕ => ∀ x ∈ T, d x ≤ (J.filter (fun i => C i x)).card
    let cost := fun J : Finset ℕ => ∑ i ∈ J, c i
    let penalty := fun y : ℕ → ℕ => ∑ i ∈ I, ((∑ x ∈ T.filter (C i), y x) - c i)
    let value := fun y : ℕ → ℕ => ∑ x ∈ T, d x * y x
    ok I →
     (∀ J : Finset ℕ, J ⊆ I → ok J → ∀ y : ℕ → ℕ, value y ≤ cost J + penalty y) ∧
     (∃ (J : Finset ℕ) (y : ℕ → ℕ), J ⊆ I ∧ ok J ∧ cost J + penalty y = value y)) := by
  classical
  intro T I L R C d c ok cost penalty value hokI
  constructor
  · intro J hJI hJok y
    exact Hpl18aPricedAnchorsAux.weak_duality T I L R d c J hJI hJok y
  · exact Hpl18aPricedAnchorsAux.strong_duality T I L R d c hokI
