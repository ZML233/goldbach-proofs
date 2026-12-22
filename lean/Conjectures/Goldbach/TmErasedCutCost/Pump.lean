import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

-- Return simulation and pump copied from Goldbach Proofs TmEraseControllerBlocks (Apache 2.0).


/- Record each transition by its starting and ending positions and the
   new state. At a common cut, synchronize the two traces precisely when
   the active simulation changes sides. Keep the entire left profile,
   including work counts. Replicate the four intervals from right to left. -/

section
namespace CutPump
abbrev Q := Fin 18
abbrev Tape := ℤ → Bool
abbrev Table := Q → Bool → Option (Bool × Bool × Q)
abbrev Z := Q × ℤ × Tape
abbrev E := ℤ × ℤ × Q
def tick (T : Table) (z : Z) :=
      (T z.1 (z.2.2 z.2.1)).map fun (w,h,s) =>
        (s,z.2.1 + (if h then 1 else -1 : ℤ),
          fun i => if i = z.2.1 then w else z.2.2 i)
def ev (a b : Z) : E := (a.2.1,b.2.1,b.1)
inductive Run (T : Table) : Z → Z → List E → Prop where
  | nil (a : Z) : Run T a a []
  | cons {a b c : Z} {w : List E} (s : tick T a = some b) (p : Run T b c w) :
      Run T a c (ev a b :: w)
def pre (w : List E) (i : ℤ) := (w.filter fun e => decide (e.1 < i)).length
def getX (i : ℤ) (r : Bool) (e : E) :=
  if e.1 = (if r then i-1 else i) ∧ e.2.1 = (if r then i else i-1)
  then some e.2.2 else none
def X (w : List E) (i : ℤ) (r : Bool) := w.filterMap (getX i r)
def move (d : ℤ) (a : Z) : Z := (a.1,a.2.1+d,fun i => a.2.2 (i-d))
def join (j : ℤ) (a b : Z) : Z :=
  (if a.2.1 < j then a.1 else b.1,if a.2.1 < j then a.2.1 else b.2.1,
   fun i => if i < j then a.2.2 i else b.2.2 i)
def fit (u v : List E) (j : ℤ) : Prop :=
  ∀ i ≤ j, pre v i = pre u i ∧ ∀ r, X v i r = X u i r
def logbook (z : ℕ → Z) (n : ℕ) := (List.range n).map fun k => ev (z k) (z (k+1))
end CutPump
end

section
namespace CutPump
lemma adj {T : Table} {a b : Z} (s : tick T a = some b) :
    (b.2.1 = a.2.1+1 ∨ b.2.1 = a.2.1-1) ∧ ∀ i, i ≠ a.2.1 → b.2.2 i = a.2.2 i := by
  unfold tick at s
  obtain ⟨⟨w,r,q⟩,h₁,h₂⟩ := Option.map_eq_some_iff.mp s
  subst b
  constructor
  · cases r <;> simp <;> omega
  · exact fun i hi => ite_eq_right hi
end CutPump
end

section
namespace CutPump
variable {T : Table} {j : ℤ} {a b c d : Z}
lemma frame (s : tick T a = some b) (h0 : c.1 = a.1) (hp : c.2.1 = a.2.1)
    (hr : c.2.2 a.2.1 = a.2.2 a.2.1) (h1 : d.1 = b.1) (hq : d.2.1 = b.2.1)
    (hw : d.2.2 a.2.1 = b.2.2 a.2.1) (hf : ∀ i, i ≠ a.2.1 → d.2.2 i = c.2.2 i) :
    tick T c = some d ∧ ev c d = ev a b := by
  refine ⟨?_,by rw [ev,ev,hp,hq,h1]⟩
  unfold tick at *
  obtain ⟨⟨w,r,q⟩,hm,he⟩ := Option.map_eq_some_iff.mp s
  subst b
  rw [hp,h0,hr,hm,Option.map_some]
  congr 1
  apply Prod.ext
  · exact h1.symm
  apply Prod.ext
  · exact hq.symm
  change (fun i => if i = a.2.1 then w else c.2.2 i) = d.2.2
  funext i
  by_cases hi : i = a.2.1
  · subst i; simpa using hw.symm
  · simpa [hi] using (hf i hi).symm

lemma stepL (s : tick T a = some b) (ha : a.2.1 < j)
    (hb : j ≤ b.2.1 → d.1 = b.1 ∧ d.2.1 = b.2.1)
    (hh : ∀ i ≥ j, d.2.2 i = c.2.2 i) :
    tick T (join j a c) = some (join j b d) ∧ ev (join j a c) (join j b d) = ev a b := by
  refine frame s (by simp [join,ha]) (by simp [join,ha]) (by simp [join,ha]) ?_ ?_ (by simp [join,ha]) ?_
  · by_cases h : b.2.1 < j
    · simp [join,h]
    · simpa [join,h] using (hb (not_lt.mp h)).1
  · by_cases h : b.2.1 < j
    · simp [join,h]
    · simpa [join,h] using (hb (not_lt.mp h)).2
  · intro i hi
    by_cases h : i < j
    · simpa [join,h] using (adj s).2 i hi
    · simpa [join,h] using hh i (not_lt.mp h)

lemma stepR (s : tick T c = some d) (ha : j ≤ a.2.1) (hc : j ≤ c.2.1)
    (hb : b.2.1 < j → b.1 = d.1 ∧ b.2.1 = d.2.1)
    (hh : ∀ i < j, b.2.2 i = a.2.2 i) :
    tick T (join j a c) = some (join j b d) ∧ ev (join j a c) (join j b d) = ev c d := by
  refine frame s (by simp [join,not_lt.mpr ha]) (by simp [join,not_lt.mpr ha])
    (by simp [join,not_lt.mpr hc]) ?_ ?_ (by simp [join,not_lt.mpr hc]) ?_
  · by_cases h : b.2.1 < j
    · simpa [join,h] using (hb h).1
    · simp [join,h]
  · by_cases h : b.2.1 < j
    · simpa [join,h] using (hb h).2
    · simp [join,h]
  · intro i hi
    by_cases h : i < j
    · simpa [join,h] using hh i h
    · simpa [join,h] using (adj s).2 i hi

lemma left_pre (w : List E) (ha : a.2.1 < j) (b : Z) :
    pre (ev a b :: w) j = pre w j + 1 := by simp [pre,ev,ha]
lemma right_pre (w : List E) (ha : j ≤ a.2.1) (b : Z) :
    pre (ev a b :: w) j = pre w j := by simp [pre,ev,not_lt.mpr ha]
lemma noX (w : List E) {i : ℤ} (r : Bool) (h : ¬(a.2.1 =
    (if r then i-1 else i) ∧ b.2.1 = (if r then i else i-1))) :
    X (ev a b :: w) i r = X w i r := by simp [X,getX,ev,h]
lemma fit_cons {u v : List E} (e : E) (h : fit u v j) : fit (e::u) (e::v) j := by
  intro i hi
  obtain ⟨hp,hx⟩ := h i hi
  constructor
  · unfold pre at *
    simp only [List.filter_cons]
    split <;> simp only [List.length_cons,hp]
  · intro r
    have ht := hx r
    unfold X at *
    simp only [List.filterMap_cons,ht]
end CutPump
end

section
namespace CutPump

private lemma xR (a b : Z) (w : List E) (j : ℤ) :
    X (ev a b :: w) j true =
      if a.2.1 = j-1 ∧ b.2.1 = j then b.1 :: X w j true else X w j true := by
  simp only [X, List.filterMap_cons, getX, ev, ite_true]
  split_ifs <;> rfl

private lemma xL (a b : Z) (w : List E) (j : ℤ) :
    X (ev a b :: w) j false =
      if a.2.1 = j ∧ b.2.1 = j-1 then b.1 :: X w j false else X w j false := by
  simp only [X, List.filterMap_cons, getX, ev, Bool.false_eq_true, ite_false]
  split_ifs <;> rfl

private lemma pr (a b : Z) (w : List E) (j : ℤ) (h : a.2.1 < j) :
    pre (ev a b :: w) j = pre w j + 1 := by simp [pre,ev,h]

private lemma pl (a b : Z) (w : List E) (j : ℤ) (h : j ≤ a.2.1) :
    pre (ev a b :: w) j = pre w j := by simp [pre,ev,not_lt.mpr h]

lemma skipR {T : Table} {a b : Z} {w : List E} {j : ℤ} {s : Q} {l : List Q}
    (p : Run T a b w) (ha : a.2.1 < j) (hx : X w j true = s :: l) :
    ∃ a' v, Run T a' b v ∧ a'.1 = s ∧ a'.2.1 = j ∧ (∀ i ≥ j, a'.2.2 i = a.2.2 i) ∧
      v.length < w.length ∧ v.length - pre v j = w.length - pre w j ∧
      X v j true = l ∧ X v j false = X w j false := by
  induction p with
  | nil a => simp [X] at hx
  | @cons a b c w ht p ih =>
    obtain ⟨ha',hw⟩ := adj ht
    rw [xR] at hx
    rw [pr _ _ _ _ ha, List.length_cons, Nat.add_sub_add_right, xL, ite_eq_right (by omega)]
    split at hx
    · obtain ⟨hs,hl⟩ := List.cons.inj hx
      exact ⟨b,w,p,hs,by omega,fun i hi => hw i (by omega),by omega,rfl,hl,rfl⟩
    · obtain ⟨a',v,hp,hs,hj,hf,hv,hh,hr,hl⟩ := ih (by omega) hx
      exact ⟨a',v,hp,hs,hj,fun i hi => (hf i hi).trans (hw i (by omega)),by omega,hh,hr,hl⟩

lemma skipL {T : Table} {a b : Z} {w : List E} {j : ℤ} {s : Q} {l : List Q}
    (p : Run T a b w) (ha : j ≤ a.2.1) (hx : X w j false = s :: l) :
    ∃ a' v, Run T a' b v ∧ a'.1 = s ∧ a'.2.1 = j-1 ∧ (∀ i < j, a'.2.2 i = a.2.2 i) ∧
      v.length < w.length ∧ (∀ i ≤ j, pre v i = pre w i) ∧
      (∀ i < j, ∀ r, X v i r = X w i r) ∧ X v j false = l ∧ X v j true = X w j true := by
  induction p with
  | nil a => simp [X] at hx
  | @cons a b c w ht p ih =>
    obtain ⟨ha',hw⟩ := adj ht
    have hpr (i : ℤ) (hi : i ≤ j) := pl a b w i (hi.trans ha)
    have hxr (i : ℤ) (hi : i ≤ j) : X (ev a b :: w) i true = X w i true := by
      rw [xR,ite_eq_right (by omega)]
    have hxl (i : ℤ) (hi : i < j) (r : Bool) : X (ev a b :: w) i r = X w i r := by
      cases r
      · rw [xL,ite_eq_right (by omega)]
      · exact hxr i hi.le
    rw [xL] at hx
    rw [List.length_cons,hxr j le_rfl]
    split at hx
    · obtain ⟨hs,hl⟩ := List.cons.inj hx
      exact ⟨b,w,p,hs,by omega,fun i hi => hw i (by omega),by omega,fun i hi => (hpr i hi).symm,
        fun i hi r => (hxl i hi r).symm,hl,rfl⟩
    · obtain ⟨a',v,hp,hs,hj,hf,hv,hh,hr,hl,ht'⟩ := ih (by omega) hx
      exact ⟨a',v,hp,hs,hj,fun i hi => (hf i hi).trans (hw i (by omega)),by omega,
        fun i hi => (hh i hi).trans (hpr i hi).symm,
        fun i hi r => (hr i hi r).trans (hxl i hi r).symm,hl,ht'⟩

lemma endR {T : Table} {a b : Z} {w : List E} {j : ℤ}
    (p : Run T a b w) (ha : a.2.1 < j) (hx : X w j true = []) :
    w.length = pre w j ∧ ∀ i ≥ j, a.2.2 i = b.2.2 i := by
  induction p with
  | nil a => exact ⟨rfl,fun _ _ => rfl⟩
  | @cons a b c w ht p ih =>
    obtain ⟨ha',hw⟩ := adj ht
    rw [xR] at hx
    split at hx
    · contradiction
    obtain ⟨he,h⟩ := ih (by omega) hx
    rw [List.length_cons,pr _ _ _ _ ha,he]
    exact ⟨rfl,fun i hi => (hw i (by omega)).symm.trans (h i hi)⟩

end CutPump
end

section
namespace CutPump
def Glue : Prop := ∀ {T : Table} {a b c d : Z} {u v : List E} {j : ℤ},
  Run T a b u → Run T c d v →
  (a.2.1 < j ↔ c.2.1 < j) → b.2.1 < j → d.2.1 < j →
  (∀ r, X u j r = X v j r) →
  ∃ w, Run T (join j a c) (join j b d) w ∧ fit u w j ∧
    w.length = pre u j + (v.length - pre v j)
def Rep (T : Table) (u : List E) (a b : Z) (n : ℕ) (h : ℤ) : Prop :=
  ∃ w, Run T a b w ∧ fit u w h ∧ w.length = n
def Block (w : List E) (l h t v i j : ℤ) (k : ℕ) : Prop :=
      0 < k → l ≤ i ∧ i < j ∧ j ≤ h ∧ t < i ∧ j ≤ v ∧
        ∀ r, X w i r = X w j r
def Pump : Prop := ∀ {T : Table} {w : List E} {a b : ℕ → Z} {n k : ℕ} {l h t v i j : ℤ},
    Rep T w (a 0) (b 0) n h →
    Block w l h t v i j k →
    (0 < k → ∀ q : ℕ, j ≤ (a q).2.1 ∧ (b q).2.1 < i ∧
      join j (a q) (move (j-i) (a q)) = a (q+1) ∧
      join j (b q) (move (j-i) (b q)) = b (q+1)) →
    l ≤ h → Rep T w (a k) (b k) (n+k*(pre w j-pre w i)) l
end CutPump
end

section
namespace CutPump
private lemma rewindR {T : Table} {a a' c d : Z} {u v : List E} {j : ℤ}
    (s : tick T a = some a') (p : Run T c d v)
    (ha : a.2.1 < j) (hc : c.2.1 < j) (hx : ∀ r, X (ev a a'::u) j r = X v j r) :
    ∃ c' v', Run T c' d v' ∧ v'.length ≤ v.length ∧
      (a'.2.1 < j ↔ c'.2.1 < j) ∧
      (∀ r, X u j r = X v' j r) ∧
      (j ≤ a'.2.1 → c'.1 = a'.1 ∧ c'.2.1 = a'.2.1) ∧
      (∀ i ≥ j, c'.2.2 i = c.2.2 i) ∧ v'.length-pre v' j = v.length-pre v j := by
  by_cases h : a'.2.1 < j
  · refine ⟨c,v,p,le_rfl,iff_of_true h hc,fun r => ?_,by omega,fun _ _ => rfl,rfl⟩
    exact (noX u r (by split <;> omega)).symm.trans (hx r)
  have he := (adj s).1
  have h1 : a.2.1 = j-1 := by omega
  have h2 : a'.2.1 = j := by omega
  have h3 : X v j true = a'.1 :: X u j true := by
    rw [← hx]
    simp [X,ev,getX,h1,h2]
  obtain ⟨e,w,q,hs,ho,hr,hw,hn,hy,hz⟩ := skipR p hc h3
  refine ⟨e,w,q,hw.le,by omega,?_,fun _ => ⟨hs,by omega⟩,hr,hn⟩
  rintro (_|_)
  · exact ((noX u false (by simp only [Bool.false_eq_true,ite_false];omega)).symm.trans (hx false)).trans hz.symm
  · exact hy.symm

private lemma rewindL {T : Table} {a b c c' : Z} {u v : List E} {j : ℤ}
    (s : tick T c = some c') (p : Run T a b u)
    (ha : j ≤ a.2.1) (hc : j ≤ c.2.1) (hx : ∀ r, X u j r = X (ev c c'::v) j r) :
    ∃ a' u', Run T a' b u' ∧ u'.length ≤ u.length ∧
      (a'.2.1 < j ↔ c'.2.1 < j) ∧
      (∀ r, X u' j r = X v j r) ∧
      (a'.2.1 < j → a'.1 = c'.1 ∧ a'.2.1 = c'.2.1) ∧
      (∀ i < j, a'.2.2 i = a.2.2 i) ∧ (∀ i ≤ j, pre u' i = pre u i) ∧
      (∀ i < j, ∀ r, X u' i r = X u i r) := by
  by_cases h : c'.2.1 < j
  · have he := (adj s).1
    have h1 : c.2.1 = j := by omega
    have h2 : c'.2.1 = j-1 := by omega
    have h3 : X u j false = c'.1 :: X v j false := by
      rw [hx]
      simp [X,ev,getX,h1,h2]
    obtain ⟨e,w,q,hs,ho,hr,hw,hn,ht,hy,hz⟩ := skipL p ha h3
    refine ⟨e,w,q,hw.le,by omega,?_,fun _ => ⟨hs,by omega⟩,hr,hn,ht⟩
    rintro (_|_)
    · exact hy
    · exact hz.trans ((hx true).trans (noX v true (by simp only [ite_true];omega)))
  refine ⟨a,u,p,le_rfl,by omega,fun r => ?_,by omega,fun _ _ => rfl,
    fun _ _ => rfl,fun _ _ _ => rfl⟩
  exact (hx r).trans (noX v r (by split <;> omega))

private lemma splice {T : Table} {b d : Z} {j : ℤ} (hb : b.2.1 < j) (hd : d.2.1 < j)
    (k : ℕ) {a c : Z} {u v : List E} (bound : u.length+v.length ≤ k)
    (p : Run T a b u) (q : Run T c d v) (side : a.2.1 < j ↔ c.2.1 < j)
    (hx : ∀ r, X u j r = X v j r) :
    ∃ w, Run T (join j a c) (join j b d) w ∧ fit u w j ∧
    w.length = pre u j + (v.length - pre v j) := by
  induction k using Nat.strong_induction_on generalizing a c u v with
  | ind k ih =>
    by_cases ha : a.2.1 < j
    · cases p with
      | nil =>
        obtain ⟨h,ht⟩ := endR q (side.mp ha) (hx true).symm
        have he : join j b c = join j b d := by
          simp only [join,ite_eq_left hb,Prod.mk.injEq,true_and]
          funext i
          split
          · rfl
          · exact ht i (by omega)
        rw [he]
        exact ⟨[],.nil _,fun _ _ => ⟨rfl,fun _ => rfl⟩,by simp [pre] at h ⊢;omega⟩
      | @cons _ a' _ u' s p =>
        obtain ⟨c',v',q',hv',side',hx',hs,ht,hn⟩ := rewindR s q ha (side.mp ha) hx
        have hlt : u'.length+v'.length < k := by simp only [List.length_cons] at bound;omega
        obtain ⟨w,pw,hf,hw⟩ := ih _ hlt le_rfl p q' side' hx'
        obtain ⟨hs',he⟩ := stepL s ha hs ht
        have pp := Run.cons hs' pw
        rw [he] at pp
        exact ⟨_,pp,fit_cons _ hf,by rw [List.length_cons,hw,hn,left_pre _ ha];omega⟩
    · have hc := not_lt.mp (side.not.mp ha)
      cases q with
      | nil => omega
      | @cons _ c' _ v' s q =>
        obtain ⟨a',u',p',hu',side',hx',hs,ht,hp,hz⟩ := rewindL s p (not_lt.mp ha) hc hx
        have hlt : u'.length+v'.length < k := by simp only [List.length_cons] at bound;omega
        obtain ⟨w,pw,hf,hw⟩ := ih _ hlt le_rfl p' q side' hx'
        obtain ⟨hs',he⟩ := stepR s (not_lt.mp ha) hc hs ht
        have pp := Run.cons hs' pw
        rw [he] at pp
        refine ⟨_,pp,?_,?_⟩
        · intro i hi
          obtain ⟨h₁,h₂⟩ := hf i hi
          refine ⟨(right_pre w (hi.trans hc) _).trans (h₁.trans (hp _ hi)),?_⟩
          intro r
          rcases hi.eq_or_lt with h|h
          · subst i
            have h3 : X w j r = X v' j r := (h₂ r).trans (hx' r)
            unfold X at *
            rw [hx r,List.filterMap_cons,List.filterMap_cons,h3]
          exact (noX w r (by split <;> omega)).trans ((h₂ r).trans (hz i h r))
        · have hlen : pre v' j ≤ v'.length := List.length_filter_le _ _
          rw [List.length_cons,List.length_cons,right_pre _ hc,hw,hp _ le_rfl]
          omega

theorem glue : Glue := by
  intro T a b c d u v j p q side hb hd hx
  exact splice hb hd _ le_rfl p q side hx
end CutPump
end

section
namespace CutPump

lemma from_run {T : Table} {a b : Z} {w : List E} (p : Run T a b w) :
    ∃ y : ℕ → Z, y 0 = a ∧ y w.length = b ∧ ∀ j < w.length, tick T (y j) = some (y (j+1)) := by
  induction p with
  | nil a => exact ⟨fun _ => a,rfl,rfl,by simp⟩
  | @cons a b c w h _ ih =>
    obtain ⟨y,hb,hc,hy⟩ := ih
    let z : ℕ → Z := fun n => Nat.casesOn n a y
    refine ⟨z,rfl,hc,?_⟩
    rintro (_|j) hj
    · change tick T a = some (y 0)
      rwa [hb]
    · exact hy j (Nat.lt_of_succ_lt_succ hj)

private lemma end_step {T : Table} {a b c : Z} {w : List E} (p : Run T a b w)
    (h : tick T b = some c) : Run T a c (w ++ [ev b c]) := by
  induction p with
  | nil => exact .cons h (.nil c)
  | cons s _ ih => exact .cons s (ih h)

lemma to_run {T : Table} {z : ℕ → Z} {n : ℕ}
    (h : ∀ j < n, tick T (z j) = some (z (j+1))) : Run T (z 0) (z n) (logbook z n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    rw [logbook,List.range_succ,List.map_append]
    exact end_step (ih fun j hj => h j (by omega)) (h n (by omega))

lemma work_eq (z : ℕ → Z) (n : ℕ) (i j : ℤ) :
    pre (logbook z n) j - pre (logbook z n) i =
    ((List.range n).filter fun y => decide (i ≤ (z y).2.1 ∧ (z y).2.1 < j)).length := by
  unfold logbook pre
  generalize List.range n = l
  rcases le_total i j with hij|hji
  · suffices h : ((l.map fun k => ev (z k) (z (k+1))).filter fun e => decide (e.1 < j)).length =
        ((l.map fun k => ev (z k) (z (k+1))).filter fun e => decide (e.1 < i)).length +
        (l.filter fun y => decide (i ≤ (z y).2.1 ∧ (z y).2.1 < j)).length by
      rw [h, Nat.add_sub_cancel_left]
    induction l with
    | nil => rfl
    | cons k l ih =>
      simp only [List.map_cons, List.filter_cons, decide_eq_true_eq, ev] at ih ⊢
      split_ifs <;> (try simp only [List.length_cons]) <;> omega
  · suffices h : ((l.map fun k => ev (z k) (z (k+1))).filter fun e => decide (e.1 < j)).length ≤
        ((l.map fun k => ev (z k) (z (k+1))).filter fun e => decide (e.1 < i)).length ∧
        (l.filter fun y => decide (i ≤ (z y).2.1 ∧ (z y).2.1 < j)).length = 0 by
      rw [Nat.sub_eq_zero_of_le h.1, h.2]
    induction l with
    | nil => exact ⟨le_rfl,rfl⟩
    | cons k l ih =>
      simp only [List.map_cons, List.filter_cons, decide_eq_true_eq, ev] at ih ⊢
      split_ifs <;> (try simp only [List.length_cons]) <;> omega

private lemma move_tick {T : Table} {a b : Z} (h : tick T a = some b) (d : ℤ) :
    tick T (move d a) = some (move d b) := by
  simp only [tick,move,add_sub_cancel_right] at h ⊢
  cases ht : T a.1 (a.2.2 a.2.1) with
  | none => simp [ht] at h
  | some z =>
    obtain ⟨w,r,q⟩ := z
    simp [ht] at h
    subst b
    simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq,true_and]
    constructor
    · omega
    · funext t
      change (if t = a.2.1+d then w else a.2.2 (t-d)) =
        (if t-d = a.2.1 then w else a.2.2 (t-d))
      simp only [sub_eq_iff_eq_add]

lemma shift {T : Table} {a b : Z} {w : List E} (p : Run T a b w) (d i : ℤ) :
    ∃ v, Run T (move d a) (move d b) v ∧ v.length = w.length ∧
      pre v (i+d) = pre w i ∧ ∀ r, X v (i+d) r = X w i r := by
  induction p with
  | nil a => exact ⟨[],.nil _,rfl,rfl,fun _ => rfl⟩
  | @cons a b c w h _ ih =>
    obtain ⟨v,hv,hl,hp,hx⟩ := ih
    refine ⟨ev (move d a) (move d b) :: v, .cons (move_tick h d) hv,
      by simp [hl],?_,?_⟩
    · unfold pre at hp ⊢
      simp only [List.filter_cons,decide_eq_true_eq,ev,move,add_lt_add_iff_right]
      split <;> simp [hp]
    · intro r
      have he : getX (i+d) r (ev (move d a) (move d b)) = getX i r (ev a b) := by
        cases r <;> simp only [getX,ev,move,Bool.false_eq_true,ite_false,ite_true] <;>
          split_ifs <;> first | rfl | omega
      unfold X at hx ⊢
      simp only [List.filterMap_cons,he,hx]

end CutPump
end

section
namespace CutPump

private lemma pump_le (w : List E) {i j : ℤ} (h : i < j) : pre w i ≤ pre w j := by
  unfold pre
  induction w with
  | nil => exact le_rfl
  | cons a w ih =>
    simp only [List.filter_cons,decide_eq_true_eq]
    split_ifs <;> (try simp only [List.length_cons]) <;> omega

theorem pump (g : Glue) : Pump := by
  intro T w a b n k l h t v i j h₀ hb hs hl
  by_cases hk : 0 < k
  · obtain ⟨hli,hij,hjh,_,_,hX⟩ := hb hk
    have rep (q : ℕ) : Rep T w (a q) (b q) (n+q*(pre w j-pre w i)) j := by
      induction q with
      | zero =>
        obtain ⟨u,hu,hfit,hlen⟩ := h₀
        exact ⟨u,hu,fun z hz => hfit z (hz.trans hjh),by simpa using hlen⟩
      | succ q ih =>
        obtain ⟨u,hu,hfit,hlen⟩ := ih
        obtain ⟨ha,hb,hA,hB⟩ := hs hk q
        obtain ⟨v,hv,hvu,hpre,hcross⟩ := shift hu (j-i) i
        rw [show i+(j-i)=j by omega] at hpre hcross
        have hx (r : Bool) : X u j r = X v j r := by
          rw [hcross, (hfit j le_rfl).2, (hfit i hij.le).2, hX]
        obtain ⟨p,hp,hpu,hp'⟩ := g hu hv (j := j) (by unfold move; dsimp; omega)
          (hb.trans hij) (by unfold move; dsimp; omega) hx
        rw [hA,hB] at hp
        refine ⟨p,hp,?_,?_⟩
        · exact fun z hz => ⟨(hpu z hz).1.trans (hfit z hz).1,
            fun r => ((hpu z hz).2 r).trans ((hfit z hz).2 r)⟩
        · have hu' : pre u i ≤ u.length := List.length_filter_le _ _
          have hm := pump_le w hij
          rw [hp',hvu,hpre,Nat.succ_mul]
          have hi := (hfit i hij.le).1
          have hj := (hfit j le_rfl).1
          omega
    obtain ⟨u,hu,hfit,hlen⟩ := rep k
    exact ⟨u,hu,fun z hz => hfit z ((hz.trans hli).trans hij.le),hlen⟩
  · obtain ⟨u,hu,hfit,hlen⟩ := h₀
    rw [show k=0 by omega,Nat.zero_mul,add_zero]
    exact ⟨u,hu,fun z hz => hfit z (hz.trans hl),hlen⟩

end CutPump
end

open Finset CutPump
namespace Erased

lemma balance {T : Table} {a b : Z} {w : List E} (hr : Run T a b w) (i : ℤ) :
    (X w i false).length + (if b.2.1 ≥ i then 1 else 0) =
    (X w i true).length + (if a.2.1 ≥ i then 1 else 0) := by
  induction hr with
  | nil a => simp [X]
  | @cons a b c w hs hp ih =>
    have had := (adj hs).1
    simp only [X,getX,Bool.false_eq_true,ite_false,ite_true] at ih
    simp only [X,List.filterMap_cons,getX,ev,Bool.false_eq_true,ite_false,ite_true]
    split_ifs at * <;> try simp only [List.length_cons]
    all_goals omega

lemma total {T : Table} {a b : Z} {w : List E} (hr : Run T a b w) (S : Finset ℤ) :
    (∑ i ∈ S, ((X w i false).length + (X w i true).length)) ≤ w.length := by
  induction hr with
  | nil => simp [X]
  | @cons a b c w hs hp ih =>
    let j := max a.2.1 b.2.1
    have he (i : ℤ) :
        (X (ev a b :: w) i false).length + (X (ev a b :: w) i true).length =
        (X w i false).length + (X w i true).length + (if i=j then 1 else 0) := by
      have had := (adj hs).1
      unfold j
      simp only [X,List.filterMap_cons,getX,ev,Bool.false_eq_true,ite_false,ite_true]
      split_ifs <;> try simp only [List.length_cons]
      all_goals omega
    simp only [he,List.length_cons]
    rw [sum_add_distrib]
    exact Nat.add_le_add ih (by simp;split <;> omega)
end Erased
