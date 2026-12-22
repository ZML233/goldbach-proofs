import Conjectures.Goldbach.TmErasedCutCost.Pump
import Conjectures.Goldbach.TmErasedCutCost.Count
import Mathlib.Data.Int.Interval
import Mathlib.NumberTheory.LSeries.PrimesInAP
open Finset CutPump Erased
set_option maxHeartbeats 2500000 in

theorem Conjectures.Goldbach.TmErasedCutCost : (by
  classical
  exact
    ∀ (T : Fin 18 → Bool → Option (Bool × Bool × Fin 18))
      (s : Fin 18) (L R : ℤ → Bool) (ink blank : Bool) (l r h c : ℤ)
      (q N : ℕ),
    let Z := Fin 18 × ℤ × (ℤ → Bool)
    let tick := fun (z : Z) =>
      (T z.1 (z.2.2 z.2.1)).map fun (w,d,t) =>
        (t,z.2.1 + (if d then 1 else -1 : ℤ),
          fun i => if i = z.2.1 then w else z.2.2 i)
    let start := fun (u : ℕ) =>
      ((s,h+u,fun i => if i < l then L i else
        if i < r+u then ink else R (i-u)) : Z)
    let path := fun (a b : Z) (z : ℕ → Z) (t : ℕ) =>
      z 0 = a ∧ z t = b ∧ ∀ j < t, tick (z j) = some (z (j+1))
    r < l → r ≤ h → l ≤ c → c ≤ r+q → q.Prime →
    ∀ (b : Z) (z : ℕ → Z) (t : ℕ),
    path (start q) b z t → b.2.1 < c → (∀ i ≥ c, b.2.2 i = blank) →
    (∀ u : ℕ, N < u → u.Prime → ∀ (v : ℕ → Z) (n : ℕ),
      ¬ path (start u) b v n) →
    let cuts := Finset.Icc c (r+(q:ℤ))
    let word := fun (i : ℤ) (d : Bool) =>
      (List.range t).filterMap fun j =>
        if (z j).2.1 = (if d then i-1 else i) ∧
          (z (j+1)).2.1 = (if d then i else i-1)
        then some (z (j+1)).1 else none
    Set.InjOn (fun i => (word i false, word i true)) (↑cuts : Set ℤ) ∧
    ∀ B : ℕ, cuts.card + 2 * (∑ a ∈ Finset.range B,
      (cuts.card - ∑ j ∈ Finset.range (a+1), 18^(2*j+1))) ≤ t) := by
  classical
  intro T s L R ink blank l r h c q N Z' tick' start path hrl hrh hlc hcr hq b z t hpath hb hblank hsep cuts word
  let w := logbook z t
  have hr : Run T (start q) b w := by
    have hz := CutPump.to_run (T:=T) (z:=z) (n:=t) hpath.2.2
    rw [hpath.1,hpath.2.1] at hz
    exact hz
  have hlen : w.length = t := by simp [w,logbook]
  have hw (i : ℤ) (d : Bool) : X w i d = word i d := by
    simp only [X,w,logbook,List.filterMap_map,Function.comp_def,getX,ev,word]
    <;> rfl
  have bad (i j : ℤ) (hci : c ≤ i) (hij : i < j) (hjr : j ≤ r+q)
      (hx : ∀ d, X w i d = X w j d) : False := by
    let D := (j-i).toNat
    have hd : (D:ℤ) = j-i := by unfold D;omega
    have hpos : 0 < D := by omega
    have hco : q.Coprime D := hq.coprime_iff_not_dvd.mpr
      (fun e => by have := Nat.le_of_dvd hpos e;omega)
    obtain ⟨u,hu,hprime,he⟩ := Nat.forall_exists_prime_gt_and_modEq (max N q) hpos.ne' hco
    obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' (by omega : q ≤ u)).mp he.symm
    let A := fun m : ℕ => start (q + D*m)
    have hstep (m : ℕ) :
        j ≤ (A m).2.1 ∧ b.2.1 < i ∧
        CutPump.join j (A m) (move (j-i) (A m)) = A (m+1) ∧
        CutPump.join j b (move (j-i) b) = b := by
      have ha : j ≤ (A m).2.1 := by
        change j ≤ h + ((q+D*m:ℕ):ℤ)
        have : q ≤ q+D*m := Nat.le_add_right _ _
        omega
      have hb' : b.2.1 < j := by omega
      refine ⟨ha,by omega,?_,?_⟩
      · unfold CutPump.join
        rw [ite_eq_right (not_lt.mpr ha),ite_eq_right (not_lt.mpr ha)]
        refine Prod.ext rfl ?_
        apply Prod.ext
        · simp only [A,start,move,Nat.mul_succ,Nat.cast_add]
          omega
        · funext x
          simp only [A,start,move,Nat.mul_succ,Nat.cast_add]
          have h0 : (0:ℤ) ≤ ↑(D*m) := by positivity
          split_ifs <;> first | rfl | omega | (congr 1 <;> omega)
      · unfold CutPump.join
        rw [ite_eq_left hb',ite_eq_left hb']
        refine Prod.ext rfl ?_
        refine Prod.ext rfl ?_
        funext x
        dsimp only [move]
        split
        · rfl
        · rw [hblank _ (by omega),hblank _ (by omega)]
    have hrep : Rep T w (A 0) b t j := by
      refine ⟨w,?_,fun _ _ => ⟨rfl,fun _ => rfl⟩,hlen⟩
      simpa only [A,Nat.mul_zero,Nat.add_zero] using hr
    have hbl : Block w i j b.2.1 j i j k :=
      fun _ => ⟨le_rfl,hij,le_rfl,by omega,le_rfl,hx⟩
    obtain ⟨v,hv,_,_⟩ := CutPump.pump CutPump.glue (a:=A) (b:=fun _ => b) hrep hbl (fun _ => hstep) hij.le
    have hau : A k = start u := by unfold A; rw [show q+D*k=u by omega]
    rw [hau] at hv
    obtain ⟨y,hy⟩ := CutPump.from_run hv
    exact hsep u (by omega) hprime y v.length hy
  have hi : Set.InjOn (fun i => (X w i false,X w i true)) cuts := by
    intro i hi j hj he
    obtain ⟨hi1,hi2⟩ := mem_Icc.mp hi
    obtain ⟨hj1,hj2⟩ := mem_Icc.mp hj
    have he' (d : Bool) : X w i d = X w j d := by
      cases d
      · exact (Prod.mk.inj he).1
      · exact (Prod.mk.inj he).2
    rcases lt_trichotomy i j with h|h|h
    · exact (bad i j hi1 h hj2 he').elim
    · exact h
    · exact (bad j i hj1 h hi2 (fun d => (he' d).symm)).elim
  constructor
  · simpa only [hw] using hi
  intro B
  have bal (i : ℤ) (hi : i ∈ cuts) : (X w i false).length = (X w i true).length + 1 := by
    obtain ⟨hi1,hi2⟩ := mem_Icc.mp hi
    have ha : (start q).2.1 ≥ i := by change h+(q:ℤ) ≥ i;omega
    simpa only [ite_eq_left ha,ite_eq_right (show ¬ b.2.1 ≥ i by omega),Nat.add_zero]
      using balance hr i
  exact (Erased.count cuts _ _ hi bal B).trans ((Erased.total hr cuts).trans hlen.le)
