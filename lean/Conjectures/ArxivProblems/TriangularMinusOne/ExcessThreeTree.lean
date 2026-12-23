import Conjectures.ArxivProblems.TriangularMinusOne.ExcessThree87Periodic

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}


/- A finite tree is grown one leaf at a time. Traversing its directed edges
in cyclic order gives a short list of sector counts, independent of the
absolute positions or orientation of the development. -/
namespace Slit

structure Tree (T : DartTri D V) (C : Finset D) (S : Finset V) : Prop where
  tw : ∀ d ∈ C, T.twin d ∈ C
  src : ∀ d ∈ C, T.vert d ∈ S
  conn : ∀ α : V → ℤ, (∀ d ∈ C, α (T.head d) = α (T.vert d)) → ∃ c : ℤ, ∀ v ∈ S, α v = c
  forest : IsForestDarts T C

variable {T : DartTri D V} {C : Finset D} {S : Finset V}

lemma Tree.root (T : DartTri D V) (x : V) : Tree T ∅ {x} where
  tw := by simp
  src := by simp
  conn := fun α _ => ⟨α x,by simp⟩
  forest := by
    intro L h hL _ _
    exact Finset.notMem_empty _ (hL _ (List.head_mem h))

lemma Tree.leaf (H : Tree T C S) {x y : V} {d : D} (hv : T.vert d = x)
    (hh : T.head d = y) (hx : x ∈ S) (hy : y ∉ S) :
    Tree T (insert d (insert (T.twin d) C)) (insert y S) := by
  have htv : T.vert (T.twin d) = y := hh
  have hth : T.head (T.twin d) = x := by unfold DartTri.head; rw [T.twin_invol,hv]
  have hn : x ≠ y := fun h => hy (h ▸ hx)
  let C' := insert d (insert (T.twin d) C)
  have twist : ∀ e ∈ C', T.twin e ∈ C' := by
    intro e he
    simp only [C', Finset.mem_insert] at he ⊢
    rcases he with h | h | h
    · exact Or.inr (Or.inl (congrArg T.twin h))
    · exact Or.inl (by rw [h,T.twin_invol])
    · exact Or.inr (Or.inr (H.tw _ h))
  refine ⟨twist,?_,?_,?_⟩
  · intro e he
    simp only [Finset.mem_insert] at he ⊢
    rcases he with rfl | h | h
    · exact Or.inr (hv ▸ hx)
    · exact Or.inl (h ▸ htv)
    · exact Or.inr (H.src _ h)
  · intro α h
    obtain ⟨c,hc⟩ := H.conn α (fun e he => h e (by simp [he]))
    refine ⟨c,?_⟩
    intro v hv'
    rcases Finset.mem_insert.mp hv' with rfl | hm
    · have := h d (by simp); rwa [hh,hv,hc _ hx] at this
    · exact hc _ hm
  · intro L hne hL hch hnb
    have hp := List.length_pos_of_ne_nil hne
    have unique : ∀ e ∈ C', T.vert e = y → e = T.twin d := by
      intro e he hey
      simp only [C',Finset.mem_insert] at he
      rcases he with rfl | h | h
      · exact (hn (hv.symm.trans hey)).elim
      · exact h
      · exact (hy (hey ▸ H.src _ h)).elim
    have miss : ∀ i : Fin L.length, T.head L[i] ≠ y := by
      intro i hi
      apply hnb i
      have ht := unique (T.twin L[i]) (twist _ (hL _ (List.getElem_mem _))) hi
      exact (unique _ (hL _ (List.getElem_mem _)) ((hch i).symm.trans hi)).trans ht.symm
    refine H.forest L hne ?_ hch hnb
    intro e he
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem he
    have h := hL _ (List.getElem_mem hi)
    simp only [Finset.mem_insert] at h
    rcases h with h | h | h
    · exact (miss ⟨i,hi⟩ ((congrArg T.head h).trans hh)).elim
    · let j : Fin L.length := ⟨(i + L.length - 1) % L.length, Nat.mod_lt _ hp⟩
      have heq : (j.val + 1) % L.length = i := by
        dsimp only [j]
        by_cases h0 : i = 0
        · rw [h0,zero_add,Nat.mod_eq_of_lt (by omega : L.length - 1 < L.length),
            Nat.sub_add_cancel (by omega : 1 ≤ L.length),Nat.mod_self]
        rw [show i + L.length - 1 = (i - 1) + L.length by omega,Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : i - 1 < L.length),Nat.sub_add_cancel (by omega : 1 ≤ i),
          Nat.mod_eq_of_lt hi]
      apply (miss j _).elim
      rw [hch j,show L[(j.val+1) % L.length]'(Nat.mod_lt _ hp) = L[i] from by congr 1,h,htv]
    · exact h

def Turn (T : DartTri D V) (C : Finset D) (a b : D) (n : ℕ) : Prop :=
  0 < n ∧ T.rotVInv^[n] (T.twin a) = b ∧
    ∀ j, 0 < j → j < n → T.rotVInv^[j] (T.twin a) ∉ C

/-- Development of one directed step, turning across n sectors at its head. -/
def advance (f : DevFrame) (n : ℕ) : DevFrame :=
  (eAdd f.1 (unitVec f.2), f.2 + 3 - Fin.ofNat 6 n)

lemma frames (G : HomotopyDiskPlane D V) (H : Tree G.T C S)
    (hexc : ∀ v, G.deg v ≠ 6 → v ∈ S) :
    ∃ F : D → DevFrame, (∑ d ∈ C, dartShoelace (F d)) = -2 ∧
      ∀ d ∈ C, ∀ b n, Turn G.T C d b n → F b = advance (F d) n := by
  let T := G.T
  let vertDarts (v : V) := (Finset.range (G.deg v)).image (fun i => T.rotV^[i] (G.exists_dart v).choose)
  let U := S.biUnion vertDarts
  let A := C ∪ U ∪ U.image T.twin
  have hne : ∀ v ∈ S, ∃ d ∈ A, T.vert d = v := fun v hv =>
    ⟨(G.exists_dart v).choose, Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨v,hv,Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (G.deg_pos v),rfl⟩⟩)),
      (G.exists_dart v).choose_spec⟩
  obtain ⟨_,K,_,F,_,hA,hK,_,hn,ht,_,hsh⟩ := single_tree_contour_area G A C S H.tw H.src
    (Finset.subset_union_left.trans Finset.subset_union_left) H.conn hexc hne H.forest
  have interior : ∀ d, T.vert d ∈ S → d ∈ K ∧ T.twin d ∈ K := by
    intro d hd
    have hv := (G.exists_dart (T.vert d)).choose_spec
    obtain ⟨k,hk,hkd⟩ := G.rotV_trans _ d hv
    rw [hv] at hk
    have hu : d ∈ U := Finset.mem_biUnion.mpr ⟨_,hd,Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr hk,hkd⟩⟩
    exact ⟨hA (Finset.mem_union_left _ (Finset.mem_union_right _ hu)),
      hA (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu))⟩
  refine ⟨F,hsh,?_⟩
  rintro d hd b (_ | k) ⟨hk,he,hmiss⟩
  · omega
  have step (j : ℕ) : T.rotVInv^[j] (T.nextF d) = T.rotVInv^[j+1] (T.twin d) := by
    rw [Function.iterate_succ_apply]
    unfold DartTri.rotVInv; rw [T.twin_invol]
  have h := rotVInv_frame_steps hK H.tw hn ht (T.nextF d) k (by
    intro j hj
    change T.rotVInv^[j] (T.nextF d) ∈ K ∧ T.twin (T.rotVInv^[j] (T.nextF d)) ∈ K ∧
      T.rotVInv^[j] (T.nextF d) ∉ C
    rw [step]
    have hi := interior (T.rotVInv^[j+1] (T.twin d)) (by rw [vert_rotVInv_iter]; exact H.src _ (H.tw _ hd))
    exact ⟨hi.1,hi.2,hmiss _ (by omega) (by omega)⟩)
  have eq : G.T.rotVInv^[k] (T.nextF d) = b := (step k).trans he
  rw [eq,hn d (interior d (H.src _ hd)).1] at h
  refine Prod.ext h.1 ?_
  rw [h.2]
  change (F d).2 + 2 - Fin.ofNat 6 k = (F d).2 + 3 - Fin.ofNat 6 (k+1)
  have hk' : Fin.ofNat 6 (k+1) = Fin.ofNat 6 k + 1 := by
    apply Fin.ext; simp only [Fin.val_ofNat, Fin.val_add]; omega
  rw [hk',show (3 : Fin 6) = 2+1 by decide]; abel


def sweep : List ℕ → Fin 6 → Eis × ℤ
  | [], _ => ((0,0),0)
  | n :: ns, a =>
    let b := sweep ns (a + 3 - Fin.ofNat 6 n)
    (eAdd (unitVec a) b.1, b.2 + eCross (unitVec a) b.1)

lemma sweep_rotate (ns : List ℕ) (k i : Fin 6) :
    sweep ns (k+i) = (rotEis k (sweep ns i).1, (sweep ns i).2) := by
  induction ns generalizing i with
  | nil => simp [sweep]; fin_cases k <;> rfl
  | cons n ns ih =>
    rw [sweep,sweep, show k + i + 3 - Fin.ofNat 6 n = k + (i+3-Fin.ofNat 6 n) by abel,ih]
    simp only [rotEis_eAdd, ← unitVec_add, eCross_rotEis]

inductive Trace (T : DartTri D V) (C : Finset D) : D → D → List D → List ℕ → Prop where
  | nil (d : D) : Trace T C d d [] []
  | cons {a b c : D} {k : ℕ} {L : List D} {ns : List ℕ}
      (turn : Turn T C a b k) (tail : Trace T C b c L ns) : Trace T C a c (a :: L) (k :: ns)

lemma Trace.eval {a b : D} {L : List D} {ns : List ℕ} (h : Trace T C a b L ns)
    (F : D → DevFrame) (step : ∀ d ∈ C, ∀ e n, Turn T C d e n → F e = advance (F d) n)
    (sub : ∀ d ∈ L, d ∈ C) :
    (F b).1 = eAdd (F a).1 (sweep ns (F a).2).1 ∧
    (L.map (fun d => dartShoelace (F d))).sum =
      (sweep ns (F a).2).2 + eCross (F a).1 (sweep ns (F a).2).1 := by
  induction h with
  | nil => simp [sweep,eAdd,eCross]
  | @cons a b c k L ns ht _ ih =>
    have he := step a (sub _ (by simp)) b k ht
    obtain ⟨h1,h2⟩ := ih (fun d hd => sub d (List.mem_cons_of_mem _ hd))
    rw [he] at h1 h2
    simp only [advance] at h1 h2
    constructor
    · rw [h1,eAdd_assoc,sweep]
    · rw [List.map_cons,List.sum_cons,h2,sweep]
      simp only [dartShoelace,eCross_eAdd_left,eCross_eAdd_right]
      have hz : eCross (F a).1 (F a).1 = 0 := by unfold eCross; ring
      rw [hz]; ring

theorem contour (G : HomotopyDiskPlane D V) (H : Tree G.T C S)
    (hexc : ∀ v, G.deg v ≠ 6 → v ∈ S) {a : D} {L : List D} {ns : List ℕ}
    (trace : Trace G.T C a a L ns) (hn : L.Nodup) (hc : L.toFinset = C) :
    sweep ns 0 = ((0,0),-2) := by
  obtain ⟨F,harea,hstep⟩ := frames G H hexc
  obtain ⟨hpos,hsum⟩ := trace.eval F hstep (by simp [← hc])
  have h0 : (sweep ns (F a).2).1 = (0,0) := by
    have hx := congrArg Prod.fst hpos
    have hy := congrArg Prod.snd hpos
    simp only [eAdd] at hx hy
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  rw [← hc,List.sum_toFinset _ hn] at harea
  rw [h0,show eCross (F a).1 (0,0) = 0 by simp [eCross],add_zero] at hsum
  have h2 : (sweep ns (F a).2).2 = -2 := hsum.symm.trans harea
  have h := sweep_rotate ns (-(F a).2) (F a).2
  rw [neg_add_cancel,h0,h2] at h
  rw [h]
  have hzero : ∀ k, rotEis k (0,0) = (0,0) := by decide
  rw [hzero]

end Slit

end Conjectures.ArxivProblems.TriangularMinusOneAux
