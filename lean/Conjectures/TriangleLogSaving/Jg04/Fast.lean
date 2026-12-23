import Conjectures.TriangleLogSaving.Jg04.Bridge
namespace JgFour
inductive Dict where
 | nil
 | node (n m : ℕ) (l r : Dict)
namespace Dict
def toList : Dict → List ℕ
 | .nil => []
 | .node u _ l r => l.toList ++ u :: r.toList
def has (a : ℕ) : Dict → Bool
 | .nil => false
 | .node u _ l r => if a == u then true else if a < u then has a l else has a r
theorem mem {a : ℕ} {d : Dict} (h : has a d = true) : a ∈ d.toList := by
  induction d with
  | nil => contradiction
  | node u m l r il ir =>
    simp only [toList,List.mem_append,List.mem_cons]
    unfold has at h
    split at h
    · exact .inr (.inl (beq_iff_eq.mp ‹a == u›))
    split at h
    · exact .inl (il h)
    · exact .inr (.inr (ir h))

def ok (M : List ℕ) : Dict → Bool
 | .nil => true
 | .node u m l r => (u &&& m == u) && M.contains m && ok M l && ok M r
theorem good {M : List ℕ} {d : Dict} (h : ok M d = true) :
    ∀ u ∈ d.toList, ∃ m ∈ M, u &&& m = u := by
  induction d with
  | nil => simp [toList]
  | node u m l r il ir =>
    simp only [ok,Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq] at h
    intro v hv
    simp only [toList,List.mem_append,List.mem_cons] at hv
    rcases hv with hv|rfl|hv
    · exact il h.1.2 _ hv
    · exact ⟨m,h.1.1.2,h.1.1.1⟩
    · exact ir h.2 _ hv
end Dict
def quick (T : List CT) (z : ℕ) (B D : Dict) (v : ℕ) : Bool :=
  let p := pack v T
  (D.has (Nat.bit true p)) || (B.has (uDiff v z) && D.has (Nat.bit false p))
theorem fastSound {T : List CT} {v z : ℕ} {B D : Dict} {L M : List ℕ}
    (hB : B.toList = L) (hD : D.ok M = true)
    (h : quick T z B D v = true) : admits T z L M v = true := by
  simp only [quick,Bool.or_eq_true,Bool.and_eq_true] at h
  simp only [admits,topCode,List.any_eq_true,beq_iff_eq]
  rcases h with h|⟨hb,h⟩
  · obtain ⟨m,hm,e⟩ := Dict.good hD _ (Dict.mem h)
    refine ⟨m,hm,?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    have he := congrArg (fun a : ℕ => a.testBit i) e
    cases i with
    | zero =>
      simp only [Nat.testBit_and,Nat.testBit_bit_zero,Bool.true_and] at he
      rw [Nat.testBit_and,he,Bool.and_true]
    | succ i =>
      simpa only [Nat.testBit_and,Nat.testBit_bit_succ] using he
  · have he : L.contains (uDiff v z) = true := List.contains_iff_mem.mpr (hB ▸ Dict.mem hb)
    rw [he,Bool.not_true]
    exact Dict.good hD _ (Dict.mem h)
open Finset
open scoped Classical
variable {b z s a c : ℕ} {L M : List ℕ} {K : Fam} {T : List CT}
theorem fastBound (ss : uSet s ⊆ uD) (size : (uSet s).card = 80)
    (kk : K ⊆ uD.powerset) (ev : ∀ U ∈ K, Even (U ∩ uSet s).card)
    (hK : cTest K) (eff : 5 ≤ ((K \ cFamily b).filter (acts (cFamily b))).card)
    (form : ∀ U ∈ K \ cFamily b, ∃ V, (V = U ∨ V = uD \ U) ∧ cAllowed b V)
    (hz : Zone b z L) (ht : checkT b (need a c) T = true)
    {B D : Dict} (hb : B.toList = L) (hd : D.ok M = true)
    (hc : cClass s b (quick T z B D) = true)
    (ha : a < 2^T.length) (hC : c < 2^T.length)
    (cert : accepted M (need a c)) : 13 ≤ (K \ cFamily b).card := by
  classical
  let G := K \ cFamily b
  have H : ∀ U ∈ G, ∃ m ∈ M, (acts (cFamily b) U → m.testBit 0 = true) ∧
      ∀ i t, T[i]? = some t → cSep U t → m.testBit (i+1) = true := by
    intro U h
    have aU := (mem_sdiff.mp h).1
    obtain ⟨v,e,hv⟩ := represent hc ss size (ev U aU) (form U h)
    exact planMember hz (fastSound hb hd hv) ht (mem_powerset.mp (kk aU)) e
  choose! f hf yes using H
  let P := G.toList.map f
  suffices 13 ≤ P.length by simpa only [P,List.length_map,length_toList] using this
  apply cert
  · intro p hp
    obtain ⟨U,k,rfl⟩ := List.mem_map.mp hp
    exact hf _ (mem_toList.mp k)
  intro i
  cases i with
  | zero =>
    apply le_trans eff
    apply lowerCount
    intro U h
    obtain ⟨g,e⟩ := mem_filter.mp h
    exact ⟨mem_toList.mpr g,(yes U g).1 e⟩
  | succ j =>
    by_cases small : j < T.length
    · have g : T[j]? = some T[j] := List.getElem?_eq_some_iff.mpr ⟨small,rfl⟩
      refine le_trans (supply hK ht g) (lowerCount _ f _ G.toList ?_)
      intro U h
      obtain ⟨k,e⟩ := mem_filter.mp h
      exact ⟨mem_toList.mpr k,(yes U k).2 j _ g e⟩
    have p := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (not_lt.mp small)
    simp [need,unitHit,Nat.testBit_lt_two_pow (ha.trans_le p),Nat.testBit_lt_two_pow (hC.trans_le p)]
end JgFour
