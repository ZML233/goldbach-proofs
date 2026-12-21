import Conjectures.AntimagicGraphs.HighMaxDegreeYilma.Check
namespace Hub19
open Finset Classical SimpleGraph
noncomputable section

theorem permute (E : List Pair) (z : ℕ) : (shuffle E z).Perm E := by
  induction E generalizing z with
  | nil => simp [shuffle]
  | cons a l ih =>
    have h := ih (z / 16)
    have hi : z % 16 % (l.length+1) ≤ (shuffle l (z/16)).length := by
      rw [h.length_eq]
      exact Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
    rw [shuffle]
    exact (List.perm_insertIdx _ _ hi).trans (h.cons a)

theorem row_eq (v : ℕ) (E : List Pair) (h : E.Nodup) (k : ℕ) :
    rowSum v k E = ∑ e ∈ E.toFinset, if touches v e then E.idxOf e + k else 0 := by
  induction E generalizing k with
  | nil => simp [rowSum]
  | cons a l ih =>
    obtain ⟨ha,h⟩ := List.nodup_cons.mp h
    rw [rowSum,ih h,List.toFinset_cons,sum_insert (by simpa using ha),List.idxOf_cons_self,
      zero_add]
    congr 1
    apply sum_congr rfl
    intro e he
    have hn : a ≠ e := fun h => ha (h.symm ▸ List.mem_toFinset.mp he)
    rw [List.idxOf_cons_ne _ hn]
    split <;> omega

theorem tri_mem (n : ℕ) (e : Pair) :
    e ∈ triList n ↔ 1 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ n := by
  rcases e with ⟨a,b⟩
  induction n with
  | zero => simp [triList];omega
  | succ n ih =>
    rw [triList,List.mem_append,ih,List.mem_map]
    simp only [List.mem_range,Prod.mk.injEq]
    constructor
    · rintro (h|⟨x,hx,h1,h2⟩) <;> omega
    · intro h
      by_cases he : b = n+1
      · exact Or.inr ⟨a-1,by omega,by omega,by omega⟩
      exact Or.inl (by omega)

theorem star_mem (d : ℕ) (e : Pair) :
    e ∈ starList d ↔ e.1 = 0 ∧ 1 ≤ e.2 ∧ e.2 ≤ d := by
  rcases e with ⟨a,b⟩
  simp only [starList,List.mem_map,List.mem_range,Prod.mk.injEq]
  constructor
  · rintro ⟨i,hi,h,g⟩
    omega
  · intro h
    exact ⟨b-1,by omega,by omega,by omega⟩


theorem noDupTri (n : ℕ) : (triList n).Nodup := by
  induction n with
  | zero => simp [triList]
  | succ n ih =>
    rw [triList,List.nodup_append]
    refine ⟨ih,List.nodup_range.map (by intro i j he; simpa using he),?_⟩
    intro a ha b hb
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hb
    intro he
    subst a
    have := (tri_mem n _).mp ha
    simp at this

theorem chooseOrder (n d : ℕ) (K : Finset Pair)
    (bridge : d+1 < n → ∃ e ∈ K, e.1 ≤ d ∧ d < e.2)
    (l E : List Pair) (z : ℕ) (test : table n d l E z = true)
    (hl : l.Nodup) (he : E.Nodup) (dis : ∀ a ∈ l, a ∉ E)
    (sub : ∀ a ∈ E, a ∈ K) (cover : ∀ a ∈ K, a ∈ E ∨ a ∈ l) :
    ∃ L : List Pair, L.Nodup ∧ L.toFinset = K ∧
      ((List.range n).map fun i => rowSum i 1 L).Nodup := by
  induction l generalizing E z with
  | nil =>
    have inc (a) (ha : a ∈ K) := (cover a ha).resolve_right (List.not_mem_nil)
    have hb : ¬ (decide (d+1 < n) && !hits d E) = true := by
      simp only [Bool.and_eq_true,decide_eq_true_eq]
      rintro ⟨lt,hf⟩
      obtain ⟨e,he,hu,hv⟩ := bridge lt
      have : hits d E = true := List.any_eq_true.mpr ⟨e,inc e he,by simp [hu,hv]⟩
      simp [this] at hf
    rw [table,pass,ite_eq_right hb] at test
    have hp := permute E (z % 2^52)
    refine ⟨_,hp.nodup_iff.mpr he,?_,of_decide_eq_true test⟩
    ext a
    rw [List.mem_toFinset,hp.mem_iff]
    exact ⟨sub a,inc a⟩
  | cons a l ih =>
    rw [table,Bool.and_eq_true] at test
    rw [List.nodup_cons] at hl
    simp only [List.mem_cons] at dis cover
    by_cases ha : a ∈ K
    · refine ih (a::E) _ test.2 hl.2 (List.nodup_cons.mpr ⟨dis a (Or.inl rfl),he⟩) ?_ ?_ ?_
      all_goals simp only [List.mem_cons]; grind
    · refine ih E _ test.1 hl.2 he (fun b h => dis b (.inr h)) sub ?_
      grind


variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {r : V}

theorem number (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) :
    ∃ U : V → ℕ, Function.Injective U ∧ (∀ v, U v < Fintype.card V) ∧
      (∀ i < Fintype.card V, ∃ v, U v = i) ∧ U r = 0 ∧
      ∀ v, G.Adj r v ↔ 1 ≤ U v ∧ U v ≤ G.degree r := by
  let H (v : V) := if v = r then 0 else if G.Adj r v then 1 else 2
  let L := rank univ H (fun _ => 0)
  let U (v) := L v - 1
  obtain ⟨a,b,_,c⟩ := rank_ok univ H (fun _ => 0)
  have lo (v) : 1 ≤ L v ∧ L v ≤ Fintype.card V := by
    simpa only [card_univ] using a v (mem_univ v)
  have hi : Function.Injective U := by
    intro v w hh
    exact b (mem_univ v) (mem_univ w) (show L v = L w by
      unfold U at hh
      have := lo v
      have := lo w
      omega)
  have ub (v) : U v < Fintype.card V := by
    have := lo v
    unfold U
    omega
  have all : univ.image U = range (Fintype.card V) := by
    apply eq_of_subset_of_card_le
    · intro i h
      obtain ⟨v,_,rfl⟩ := mem_image.mp h
      exact mem_range.mpr (ub v)
    rw [card_range,card_image_of_injective _ hi,card_univ]
  have onto (i) (lt : i < Fintype.card V) : ∃ v, U v = i := by
    obtain ⟨v,_,e⟩ := mem_image.mp (all.symm ▸ mem_range.mpr lt : i ∈ univ.image U)
    exact ⟨v,e⟩
  have mono (v w) (h : H v < H w) : U v < U w := by
    have lt : L v < L w := c v (mem_univ _) w (mem_univ _) h
    have := lo v
    unfold U
    omega
  have zero : U r = 0 := by
    obtain ⟨v,hv⟩ := onto 0 (Nat.zero_le _ |>.trans_lt (ub r))
    by_cases h : v = r
    · exact h ▸ hv
    have lh : H r < H v := by simp [H,h]; split <;> decide
    have := mono _ _ lh
    omega
  refine ⟨U,hi,ub,onto,zero,fun v => ?_⟩
  let A := insert r (G.neighborFinset r)
  have size : A.card = G.degree r+1 := by
    simp [A,card_insert_of_notMem]
  constructor
  · intro h
    have hv : H v = 1 := by simp [H,h.ne.symm,h]
    have sub : L v ≤ A.card := by
      apply card_le_card
      intro a ha
      have hh := (mem_filter.mp ha).2
      change before H _ a v at hh
      by_contra hn
      simp [A] at hn
      have h2 : H a = 2 := by simp [H,hn.1,hn.2]
      unfold before at hh
      omega
    have lt := mono r v (by simp [hv,H])
    unfold U at *
    omega
  · rintro ⟨p,q⟩
    have hv : v ≠ r := by rintro rfl; omega
    by_contra hn
    have vv : H v = 2 := by simp [H,hv,hn]
    have hg : A.card < L v := by
      apply card_lt_card
      constructor
      · intro a ha
        apply mem_filter.mpr
        refine ⟨mem_univ _,Or.inl ?_⟩
        simp [A] at ha
        rcases ha with rfl|ha
        · simp [H,hv,hn]
        · simp [H,ha,hv,hn]
          split <;> decide
      · intro h
        have hm : v ∈ A := h (mem_filter.mpr ⟨mem_univ _,by simp [before]⟩)
        simp [A,hv,hn] at hm
    unfold U at q
    omega


def enc (U : V → ℕ) : Sym2 V → Pair :=
  Sym2.lift ⟨fun a b => (min (U a) (U b),max (U a) (U b)),
    fun a b => by simp only [min_comm (U a),max_comm (U a)]⟩

omit [Fintype V] [DecidableEq V] in
theorem encode {U : V → ℕ} {a b : V} (h : U a ≤ U b) :
    enc U s(a,b) = (U a,U b) := by
  simp [enc,Sym2.lift_mk,min_eq_left h,max_eq_right h]

omit [Fintype V] [DecidableEq V] in
theorem encoded {U : V → ℕ} (hi : Function.Injective U) :
    Function.Injective (enc U) ∧ ∀ v e, touches (U v) (enc U e) = true ↔ v ∈ e := by
  constructor
  · intro e t
    induction e using Sym2.inductionOn with | _ a b =>
    induction t using Sym2.inductionOn with | _ c d =>
    simp only [enc,Sym2.lift_mk,Prod.mk.injEq,Sym2.eq_iff,← hi.eq_iff]
    omega
  · intro v e
    induction e using Sym2.inductionOn with | _ a b =>
    simp only [touches,enc,Sym2.lift_mk,Bool.or_eq_true,beq_iff_eq,Sym2.mem_iff,← hi.eq_iff]
    omega


theorem transfer (G : SimpleGraph V) [DecidableRel G.Adj] (U : V → ℕ)
    (hi : Function.Injective U) (ub : ∀ v, U v < Fintype.card V)
    (L : List Pair) (nd : L.Nodup) (eq : L.toFinset = G.edgeFinset.image (enc U))
    (ok : ((List.range (Fintype.card V)).map fun i => rowSum i 1 L).Nodup) :
    Magic G := by
  obtain ⟨ei,et⟩ := encoded hi
  let f (e : Sym2 V) := L.idxOf (enc U e) + 1
  have mem (e) (he : e ∈ G.edgeFinset) : enc U e ∈ L := by
    rw [← List.mem_toFinset,eq]
    exact mem_image_of_mem _ he
  have sz : L.length = G.edgeFinset.card := by
    rw [← List.toFinset_card_of_nodup nd,eq,card_image_of_injective _ ei]
  refine ⟨f,?_,?_⟩
  · rw [← G.coe_edgeFinset]
    apply cover_Icc
    · intro x hx y _ hh
      exact ei ((List.idxOf_inj (mem x hx)).mp (Nat.add_right_cancel hh))
    · intro e he
      have lt := List.idxOf_lt_length_iff.mpr (mem e he)
      unfold f
      omega
  · have val (v) : rowSum (U v) 1 L = ∑ e ∈ G.incidenceFinset v, f e := by
      have he : G.incidenceFinset v = G.edgeFinset.filter fun e => v ∈ e := by
        ext e
        rw [mem_incidenceFinset,mem_filter,mem_edgeFinset]
        rfl
      rw [he,sum_filter,row_eq _ _ nd,eq,sum_image ei.injOn]
      apply sum_congr rfl
      intro e _
      simp only [et,f]
    intro v w h
    apply hi
    apply List.inj_on_of_nodup_map ok (List.mem_range.mpr (ub v)) (List.mem_range.mpr (ub w))
    rw [val,val]
    exact h


theorem small (h : G.Connected) (hd : 2 ≤ G.degree r) (he : G.degree r ≤ 3)
    (hn : G.degree r < Fintype.card V) (hs : Fintype.card V ≤ G.degree r + 3) : Magic G := by
  obtain ⟨U,hi,ub,onto,z,num⟩ := number G r
  let K := G.edgeFinset.image (enc U)
  have bridge (ht : G.degree r + 1 < Fintype.card V) : ∃ e ∈ K, e.1 ≤ G.degree r ∧ G.degree r < e.2 := by
    have t := off_size G r
    simp [rest] at t
    obtain ⟨y,hy,a,ha,hb⟩ := meets (G := G) (r := r) h (card_pos.mp (by omega))
    obtain ⟨hne,hna⟩ := mem_off.mp hy
    have hp : U y ≠ U r := hi.ne hne
    have hq := mt (num y).mpr hna
    have hv := (num a).mp ha
    refine ⟨_,mem_image_of_mem (enc U) (mem_edgeFinset.mpr (G.mem_edgeSet.mpr hb.symm)),?_⟩
    rw [encode (show U a ≤ U y by omega)]
    exact ⟨hv.2,show G.degree r < U y by omega⟩
  have star (e) (hm : e ∈ starList (G.degree r)) : e ∈ K := by
    obtain ⟨hu,hv,hw⟩ := (star_mem _ _).mp hm
    obtain ⟨v,hv'⟩ := onto e.2 (by omega)
    have hrv : G.Adj r v := (num v).mpr (by omega)
    refine mem_image.mpr ⟨s(r,v),mem_edgeFinset.mpr (G.mem_edgeSet.mpr hrv),?_⟩
    rw [encode (show U r ≤ U v by omega),hv',z,← hu]
  have cov (e) (hm : e ∈ K) :
      e ∈ starList (G.degree r) ∨ e ∈ triList (Fintype.card V - 1) := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hm
    induction a using Sym2.inductionOn with | _ v w =>
    have adj := G.mem_edgeSet.mp (mem_edgeFinset.mp ha)
    have aux (v w) (h : G.Adj v w) (lt : U v < U w) :
        enc U s(v,w) ∈ starList (G.degree r) ∨
          enc U s(v,w) ∈ triList (Fintype.card V - 1) := by
      rw [encode lt.le,star_mem,tri_mem]
      by_cases eq : U v = 0
      · have hvr := hi (eq.trans z.symm)
        subst v
        exact Or.inl ⟨z,(num w).mp h⟩
      exact Or.inr ⟨Nat.one_le_iff_ne_zero.mpr eq,lt,show U w ≤ Fintype.card V - 1 by
        have := ub w
        omega⟩
    rcases lt_or_gt_of_ne (hi.ne adj.ne) with lt|lt
    · exact aux v w adj lt
    rw [Sym2.eq_swap]
    exact aux w v adj.symm lt
  obtain ⟨Z,checked⟩ := all_small _ _ hd he hn hs
  have nd : (starList (G.degree r)).Nodup :=
    List.nodup_range.map (by intro i j eq; simpa using eq)
  have dis (a) (ha : a ∈ triList (Fintype.card V - 1)) : a ∉ starList (G.degree r) := by
    intro hn
    have := (tri_mem _ _).mp ha
    have := (star_mem _ _).mp hn
    omega
  obtain ⟨L,hl,e,ok⟩ := chooseOrder _ _ K bridge _ _ Z checked (noDupTri _) nd dis star cov
  exact transfer G U hi ub L hl e ok

end
end Hub19
