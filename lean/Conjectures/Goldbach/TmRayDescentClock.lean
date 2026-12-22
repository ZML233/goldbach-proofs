import Mathlib

/- Align right truncations using prime gaps and lift the forced descent timeline. -/

section
namespace Port
abbrev Cfg (k : ℕ) := Fin k × (ℤ → Bool)
abbrev Tab (k : ℕ) := Fin k → Bool → Option (Bool × Bool × Fin k)
variable {k : ℕ} (tab : Tab k)
def tick (z : ℤ × Cfg k) :=
      (tab z.2.1 (z.2.2 0)).map fun (b, right, s) =>
        let d : ℤ := if right then 1 else -1
        (z.1 + d, s, fun i : ℤ => if i + d = 0 then b else z.2.2 (i + d))
def run (x : Cfg k) (t : ℕ) :=
      Nat.rec (motive := fun _ => Option (ℤ × Cfg k)) (some (0, x))
        (fun _ prev => prev.bind (tick tab)) t
def ray (q : Fin k) (h : ℤ) : Cfg k := (q,fun j => decide (j+h ≤ 0))
def src (q : Fin k) (h : ℤ) (w n : ℕ) : Cfg k :=
  (q, fun j : ℤ =>
        let i := j + h
        decide ((-(n : ℤ)-3 ≤ i ∧ i ≤ -(n : ℤ)-2+w) ∨
          (1-(n : ℤ) ≤ i ∧ i ≤ 0)))
def patch (q : Fin k) (h : ℤ) (w m : ℕ) (d : ℤ) (z : Cfg k) : Cfg k :=
 (z.1,fun j : ℤ => if j + d + h ≤ -(m : ℤ) then (src q h w m).2 (j+d) else z.2 j)
def Hit (q : Fin k) (h : ℤ) (n t : ℕ) := ∃ z, run tab (ray q h) t = some (-(n:ℤ)-h,z)
def Good (q : Fin k) (h : ℤ) (w n t : ℕ) (d : ℤ) (z : Cfg k) :=
  run tab (ray q h) t = some (d,z) ∧ -(n:ℤ) ≤ h + d ∧
  (∀ j : ℤ, j + d + h ≤ -(n:ℤ) → z.2 j = true) ∧
  ∀ m : ℕ, n ≤ m → run tab (src q h w m) t = some (d, patch q h w m d z)
end Port
end

section
namespace Port
variable {k : ℕ} {tab : Tab k} {q : Fin k} {h : ℤ} {w n : ℕ}

theorem zero_good (tab : Tab k) (q : Fin k) (h : ℤ) (w n : ℕ) (hw : w ≤ 1) (hn : -(n:ℤ) < h) :
    Good tab q h w n 0 0 (ray q h) := by
  refine ⟨rfl,by omega,?_,?_⟩
  · intro j hj
    simp [ray];omega
  · intro m hm
    change some ((0:ℤ), src q h w m) = _
    simp only [patch,ray,src,add_zero,Option.some.injEq,Prod.mk.injEq,true_and]
    funext j
    split
    · rfl
    · apply decide_eq_decide.mpr;omega

theorem next_good {d : ℤ} {t : ℕ} {z : Cfg k}
    (hg : Good tab q h w n t d z) (hs : -(n:ℤ) < h+d)
    (hm : ∃ d' z', run tab (src q h w n) (t+1) = some (d',z')) :
    ∃ d' z', Good tab q h w n (t+1) d' z' := by
  obtain ⟨hr,_,hl,hc⟩ := hg
  have hp (m : ℕ) (hm : n ≤ m) : (patch q h w m d z).2 0 = z.2 0 := by
    simp [patch,show ¬d+h ≤ -(m:ℤ) by omega]
  have runeq (x : Cfg k) : run tab x (t+1) = (run tab x t).bind (tick tab) := rfl
  cases he : tab z.1 (z.2 0) with
  | none =>
    obtain ⟨d',z',e⟩ := hm
    rw [runeq,hc n le_rfl,Option.bind_some] at e
    simp only [tick,hp n le_rfl,show (patch q h w n d z).1=z.1 from rfl,he] at e
    contradiction
  | some v =>
    obtain ⟨b,r,s⟩ := v
    let l : ℤ := if r then 1 else -1
    let z' : Cfg k := (s,fun j => if j+l=0 then b else z.2 (j+l))
    refine ⟨d+l,z',?_,?_,?_,?_⟩
    · rw [runeq,hr,Option.bind_some];simp [tick,he,l,z']
    · unfold l;split <;> omega
    · intro j hj
      dsimp [z']
      rw [ite_eq_right (by omega : ¬ j+l=0)]
      apply hl;omega
    · intro m hm'
      rw [runeq,hc m hm',Option.bind_some]
      dsimp only [tick]
      rw [hp _ hm',show (patch q h w m d z).1=z.1 from rfl,he,Option.map_some]
      change some (d+l,s, fun j : ℤ => if j+l=0 then b else (patch q h w m d z).2 (j+l)) = _
      simp only [patch,z',Option.some.injEq,Prod.mk.injEq,true_and]
      funext j
      rw [show j+l+d=j+(d+l) by omega]
      split_ifs <;> first | rfl | omega

theorem prefix_good (tab : Tab k) (q : Fin k) (h : ℤ) (w n : ℕ)
    (hw : w ≤ 1) (hn : -(n:ℤ) < h) (t : ℕ)
    (hr : ∃ d z, run tab (src q h w n) t = some (d,z))
    (hh : ∀ r < t, ¬Hit tab q h n r) : ∃ d z, Good tab q h w n t d z := by
  induction t with
  | zero => exact ⟨_,_,zero_good tab q h w n hw hn⟩
  | succ t ih =>
    have he : ∃ d z, run tab (src q h w n) t = some (d,z) := by
      cases h' : run tab (src q h w n) t with
      | some v => exact ⟨v.1,v.2,rfl⟩
      | none =>
        obtain ⟨d,z,e⟩ := hr
        change (run tab (src q h w n) t).bind (tick tab) = _ at e
        rw [h'] at e
        contradiction
    obtain ⟨d,z,hg⟩ := ih he (fun r hr => hh r (by omega))
    refine next_good hg (lt_of_le_of_ne hg.2.1 ?_) hr
    intro e
    exact hh t (by omega) ⟨z,by rw [hg.1,show d= -(n:ℤ)-h by omega]⟩
end Port
end

section
namespace Port
theorem reach {k : ℕ} (tab : Tab k) (q : Fin k) (h : ℤ) (w n : ℕ) (hw : w ≤ 1)
    (hn : -(n:ℤ) < h) (dst : Cfg k) (hd : ∀ j : ℤ, j < 0 → dst.2 j = false)
    (hgo : ∃ t d, run tab (src q h w n) t = some (d,dst)) :
    ∃ (t : ℕ) (z : Cfg k), run tab (ray q h) t = some (-(n:ℤ)-h,z) ∧
      (∀ j : ℤ, j ≤ 0 → z.2 j = true) ∧ (∀ i d, run tab (src q h w n) i = some (d,dst) → t < i) ∧
      ∀ r, r ≤ t → ∃ d y, Good tab q h w n r d y ∧ (r < t → -(n:ℤ) < h+d) := by
  classical
  have must (i : ℕ) (d : ℤ) (he : run tab (src q h w n) i = some (d,dst)) :
      ∃ t < i, Hit tab q h n t := by
    by_contra! hn'
    obtain ⟨e,z,hg⟩ := prefix_good tab q h w n hw hn i ⟨d,dst,he⟩ hn'
    have hq := hg.2.2.2 n le_rfl
    rw [he,Option.some.injEq] at hq
    let j := -(n:ℤ)-3-h-e
    have hh := hg.2.1
    have hh' := hd j (by unfold j;omega)
    rw [(Prod.mk.inj hq).2] at hh'
    simp only [patch,ite_eq_left (show j+e+h ≤ -(n:ℤ) by unfold j;omega),src,decide_eq_false_iff_not] at hh'
    unfold j at hh'
    omega
  obtain ⟨i,d,he⟩ := hgo
  obtain ⟨t,ht,hits⟩ := must i d he
  have hit : ∃ t, Hit tab q h n t := ⟨t,hits⟩
  let T := Nat.find hit
  obtain ⟨z,hz⟩ := Nat.find_spec hit
  have earlier (r : ℕ) (hr : r < T) : ¬ Hit tab q h n r := Nat.find_min hit hr
  have pre (r : ℕ) (hr : r ≤ i) : ∃ d z, run tab (src q h w n) r = some (d,z) := by
    induction hr using Nat.decreasingInduction with
    | self => exact ⟨d,dst,he⟩
    | of_succ a _ ih =>
      cases ha : run tab (src q h w n) a with
      | some v => exact ⟨_,_,rfl⟩
      | none =>
        obtain ⟨f,g,hfg⟩ := ih
        change (run tab (src q h w n) a).bind (tick tab) = _ at hfg
        rw [ha] at hfg; contradiction
  have good (r : ℕ) (hr : r ≤ T) : ∃ d y, Good tab q h w n r d y ∧ (r < T → -(n:ℤ) < h+d) := by
    have hT : T ≤ t := Nat.find_min' hit hits
    obtain ⟨u,y,hy⟩ := prefix_good tab q h w n hw hn r (pre _ (by omega))
      (fun s hs => earlier s (by omega))
    refine ⟨u,y,hy,fun hl => lt_of_le_of_ne hy.2.1 ?_⟩
    intro ee
    exact earlier r hl ⟨y,by rw [hy.1,show u= -(n:ℤ)-h by omega]⟩
  refine ⟨T,z,hz,?_,?_,good⟩
  · obtain ⟨u,y,hy,_⟩ := good T le_rfl
    have hu := hy.1
    change run tab (ray q h) T = _ at hz
    rw [hz,Option.some.injEq,Prod.mk.injEq] at hu
    rw [hu.2]
    intro j hj
    exact hy.2.2.1 j (by omega)
  · intro a b h'
    obtain ⟨u,hu,e⟩ := must a b h'
    exact lt_of_le_of_lt (Nat.find_min' hit e) hu
end Port
end

section
namespace Port
variable {k : ℕ} (tab : Tab k)
def Go (x y : Cfg k) := ∃ t : ℕ, 0 < t ∧ ∃ d : ℤ, run tab x t = some (d,y)
def pair (entry : Fin k) (p q : ℕ) : Cfg k :=
      (entry, fun i : ℤ => decide ((0 ≤ i ∧ i ≤ (p : ℤ)) ∨
        ((p : ℤ) + 2 ≤ i ∧ i ≤ (p : ℤ) + (q : ℤ) + 2)))
def out (stop : Fin k) (n : ℕ) : Cfg k :=
      (stop, fun i : ℤ => decide (i = -1 ∨ (1 ≤ i ∧ i ≤ (n : ℤ))))
structure Rules (entry stop : Fin k) : Prop where
  ne : entry ≠ stop
  step : ∀ p q : ℕ, 2 ≤ p → 2 ≤ q →
      (Nat.Prime p ∧ Nat.Prime q → Go tab (pair entry p q) (pair entry (p+q) 2)) ∧
      (¬ (Nat.Prime p ∧ Nat.Prime q) → Go tab (pair entry p q) (pair entry (p-1) (q+1)))
  last : ∀ q : ℕ, 2 ≤ q → Go tab (pair entry 1 q) (out stop (q+1))
  halt : ∀ n : ℕ, tick tab (0, out stop n) = none
def NatEnd (t m : ℕ) : Prop := t+2 ≤ m ∧ (t+2) % 2 = m % 2 ∧ (Odd t → ¬t.Prime → m = t+2) ∧ (t.Prime → t+4 ≤ m)
def Finish (b : Prop) (w n m : ℕ) := (b → NatEnd (n-w+2) m) ∧ (¬ b → m=n+2)
end Port
end

section
namespace Port
variable {k : ℕ} {tab : Tab k} {x y z : Cfg k} {i j : ℕ} {d e : ℤ}
def shift (d : ℤ) (a : ℤ × Cfg k) : ℤ × Cfg k := (d+a.1,a.2)
theorem rs (tab : Tab k) (x : Cfg k) (i : ℕ) :
    run tab x (i+1) = (run tab x i).bind (tick tab) := rfl
theorem seq_run (hi : run tab x i = some (d,y)) (j : ℕ) :
    run tab x (i+j) = (run tab y j).map (shift d) := by
  induction j with
  | zero => simpa only [Nat.add_zero,show run tab y 0 = some (0,y) from rfl,Option.map_some,shift,add_zero] using hi
  | succ j ih =>
    rw [←Nat.add_assoc,rs,ih,rs]
    cases h : run tab y j with
    | none => rfl
    | some a =>
      simp only [Option.map_some,Option.bind_some]
      rcases a with ⟨f,s,g⟩
      simp only [shift,tick,Option.map_map]
      cases tab s (g 0) with
      | none => rfl
      | some v =>
        obtain ⟨b,r,q⟩ := v
        simp [shift,add_assoc]
theorem run_add (hi : run tab x i = some (d,y)) (hj : run tab y j = some (e,z)) :
    run tab x (i+j) = some (d+e,z) := by rw [seq_run hi,hj];rfl
theorem run_tail (hi : run tab x i = some (d,y)) (hj : run tab x j = some (e,z))
    (h : i ≤ j) : run tab y (j-i) = some (e-d,z) := by
  have hh := seq_run hi (j-i)
  rw [Nat.add_sub_of_le h,hj] at hh
  cases hq : run tab y (j-i) with
  | none => rw [hq] at hh; contradiction
  | some a =>
    obtain ⟨f,c⟩ := a
    rw [hq,Option.map_some,Option.some.injEq] at hh
    obtain ⟨hf,rfl⟩ := Prod.mk.inj hh
    rw [hf,add_sub_cancel_left]
theorem stop_no (h : tick tab (0,x) = none) (hgo : Go tab x y) : False := by
  obtain ⟨i,hi,d,he⟩ := hgo
  suffices ∀ i, 0 < i → run tab x i = none by rw [this i hi] at he;contradiction
  intro t
  induction t with
  | zero => omega
  | succ t ih =>
    intro _
    rw [rs]
    by_cases ht : t=0
    · subst t;exact h
    · rw [ih (by omega)];rfl
theorem Go.trans (hi : Go tab x y) (hj : Go tab y z) : Go tab x z := by
  obtain ⟨i,hi,d,he⟩ := hi
  obtain ⟨j,hj,e,hf⟩ := hj
  exact ⟨i+j,by omega,_,run_add he hf⟩
theorem before (hi : run tab x i = some (d,y)) (hj : run tab x j = some (e,z))
    (h : i < j) : Go tab y z := ⟨j-i,by omega,_,run_tail hi hj h.le⟩
theorem time_unique (hi : run tab x i = some (d,y)) (hj : run tab x j = some (e,y))
    (h : ¬Go tab y y) : i=j := by
  rcases lt_trichotomy i j with h'|h'|h'
  · exact False.elim (h (before hi hj h'))
  · exact h'
  · exact False.elim (h (before hj hi h'))
end Port
end

section
namespace Port
variable {k : ℕ} {tab : Tab k} {entry stop : Fin k}

private def rank (p q : ℕ) := (p+q)^2 + q

private lemma pair_ident {p q r s : ℕ} (h : pair entry p q = pair entry r s) :
    p = r ∧ q = s := by
  have e (i : ℤ) : (0 ≤ i ∧ i ≤ (p:ℤ) ∨ (p:ℤ)+2 ≤ i ∧ i ≤ p+q+2) ↔
      (0 ≤ i ∧ i ≤ (r:ℤ) ∨ (r:ℤ)+2 ≤ i ∧ i ≤ r+s+2) := by
    have hh := congrArg (fun x : Cfg k => x.2 i) h
    simpa only [pair,decide_eq_true_eq] using (Iff.of_eq (congrArg (fun b => b = true) hh))
  have a := e ((p:ℤ)+1)
  have b := e ((r:ℤ)+1)
  have c := e ((p:ℤ)+q+2)
  have d := e ((r:ℤ)+s+2)
  omega

private lemma out_ident {m n : ℕ} (h : out stop m = out stop n) : m = n := by
  have e (i : ℤ) : (i = -1 ∨ 1 ≤ i ∧ i ≤ (m:ℤ)) ↔
      (i = -1 ∨ 1 ≤ i ∧ i ≤ (n:ℤ)) := by
    have hh := congrArg (fun x : Cfg k => x.2 i) h
    simpa only [out,decide_eq_true_eq] using (Iff.of_eq (congrArg (fun b => b = true) hh))
  have a := e m
  have b := e n
  omega

private lemma next_pair (hr : Rules tab entry stop) {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    ∃ i j, 1 ≤ i ∧ 2 ≤ j ∧ rank p q < rank i j ∧ p+q ≤ i+j ∧ (p+q) % 2 = (i+j) % 2 ∧
      Go tab (pair entry p q) (pair entry i j) := by
  obtain ⟨ha,hb⟩ := hr.step p q hp hq
  by_cases h : p.Prime ∧ q.Prime
  · exact ⟨p+q,2,by omega,le_rfl,by unfold rank; nlinarith,by omega,by omega,ha h⟩
  · refine ⟨p-1,q+1,by omega,by omega,?_,by omega,by omega,hb h⟩
    unfold rank
    rw [show p-1+(q+1)=p+q by omega]
    omega

private lemma bounded (tab : Tab k) (x : Cfg k) (entry : Fin k) (t : ℕ) :
    ∃ B : ℕ, ∀ i < t, ∀ (d : ℤ) (p q : ℕ), run tab x i = some (d,pair entry p q) → rank p q ≤ B := by
  induction t with
  | zero => exact ⟨0,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ t ih =>
    obtain ⟨B,hB⟩ := ih
    by_cases h : ∃ d p q, run tab x t = some (d,pair entry p q)
    · obtain ⟨e,u,v,he⟩ := h
      refine ⟨max B (rank u v),fun i hi d p q hd => ?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hl
      · rw [he,Option.some.injEq,Prod.mk.injEq] at hd
        obtain ⟨rfl,rfl⟩ := pair_ident hd.2
        exact le_max_right _ _
      · exact (hB i hl d p q hd).trans (le_max_left _ _)
    · refine ⟨B,fun i hi d p q hd => ?_⟩
      exact hB i (lt_of_le_of_ne (Nat.le_of_lt_succ hi) (fun he => h ⟨d,p,q,he ▸ hd⟩)) d p q hd

private lemma cycle_cut {x y : Cfg k} {t : ℕ} {d : ℤ} (ht : 0 < t)
    (he : run tab x t = some (d,x)) (hy : Go tab x y) :
    (∃ i < t, ∃ e, run tab x i = some (e,y)) ∧ Go tab y x := by
  suffices ∃ i < t, ∃ e, run tab x i = some (e,y) by
    obtain ⟨i,hi,e,ha⟩ := this
    exact ⟨⟨i,hi,e,ha⟩,t-i,by omega,d-e,run_tail ha he hi.le⟩
  obtain ⟨u,hpos,e,h⟩ := hy
  clear hpos
  induction u using Nat.strong_induction_on generalizing e with
  | ind u ih =>
    by_cases hu : u < t
    · exact ⟨u,hu,e,h⟩
    · exact ih (u-t) (by omega) _ (run_tail he h (by omega))

theorem no_loop (hr : Rules tab entry stop) (p q : ℕ) (hp : 1 ≤ p) (hq : 2 ≤ q) :
    ¬ Go tab (pair entry p q) (pair entry p q) := by
  rintro ⟨t,ht,d,he⟩
  have large (n : ℕ) : ∃ a b, 1 ≤ a ∧ 2 ≤ b ∧ n ≤ rank a b ∧
      Go tab (pair entry p q) (pair entry a b) := by
    induction n with
    | zero => exact ⟨p,q,hp,hq,Nat.zero_le _,t,ht,d,he⟩
    | succ n ih =>
      obtain ⟨a,b,ha,hb,hn,hg⟩ := ih
      by_cases h : a = 1
      · subst a
        exact (stop_no (hr.halt _) (cycle_cut ht he (hg.trans (hr.last b hb))).2).elim
      · obtain ⟨i,j,hi,hj,hrk,_,_,hgo⟩ := next_pair hr (show 2 ≤ a by omega) hb
        exact ⟨i,j,hi,hj,by omega,hg.trans hgo⟩
  obtain ⟨B,hB⟩ := bounded tab (pair entry p q) entry t
  obtain ⟨a,b,_,_,hn,hg⟩ := large (B+1)
  obtain ⟨i,hi,e,hi'⟩ := (cycle_cut ht he hg).1
  have := hB i hi e a b hi'
  omega

theorem pair_end (hr : Rules tab entry stop) (p q m : ℕ) (hp : 1 ≤ p) (hq : 2 ≤ q)
    (h : Go tab (pair entry p q) (out stop m)) : p+q ≤ m ∧ (p+q) % 2 = m % 2 := by
  obtain ⟨t,ht,d,he⟩ := h
  induction t using Nat.strong_induction_on generalizing p q d with
  | ind t ih =>
    by_cases h : p = 1
    · subst p
      obtain ⟨u,hu,e,he'⟩ := hr.last q hq
      rcases lt_trichotomy t u with h|h|h
      · exact (stop_no (hr.halt m) ⟨u-t,by omega,e-d,run_tail he he' h.le⟩).elim
      · subst u
        rw [he,Option.some.injEq,Prod.mk.injEq] at he'
        have := out_ident he'.2
        omega
      · exact (stop_no (hr.halt _) ⟨t-u,by omega,d-e,run_tail he' he h.le⟩).elim
    obtain ⟨i,j,hi,hj,_,hs,hpar,u,hu,e,he'⟩ := next_pair hr (show 2 ≤ p by omega) hq
    rcases lt_trichotomy t u with h|h|h
    · exact (stop_no (hr.halt m) ⟨u-t,by omega,e-d,run_tail he he' h.le⟩).elim
    · subst u
      rw [he,Option.some.injEq,Prod.mk.injEq] at he'
      exact (hr.ne (congrArg Prod.fst he'.2).symm).elim
    · have hh := ih (t-u) (by omega) i j hi hj (by omega) (d-e) (run_tail he' he h.le)
      exact ⟨hs.trans hh.1,hpar.trans hh.2⟩
end Port
end

section
namespace Port
variable {k : ℕ}
def rayR (entry : Fin k) (p : ℕ) : Cfg k :=
      (entry, fun i : ℤ => decide (0 ≤ i ∧ i ≠ (p : ℤ) + 1))
def cut (x : Cfg k) (h : ℤ) (N : ℕ) : Cfg k :=
      (x.1, fun j : ℤ => if j+h ≤ (N : ℤ)+2 then x.2 j else false)
def del (tab : Tab k) (entry : Fin k) (x : Cfg k) (h : ℤ) (p N t : ℕ) :=
      ∃ d : ℤ, run tab (cut x h N) t = some (d,pair entry p (N-p))
end Port
end

section
namespace Port
variable {k : ℕ} {tab : Tab k} {entry stop : Fin k}

private lemma end_tail (hr : Rules tab entry stop) {x : Cfg k} {a b N : ℕ}
    (hs : Go tab x (pair entry a b)) (he : Go tab x (out stop N)) :
    Go tab (pair entry a b) (out stop N) := by
  obtain ⟨i,_,d,hi⟩ := hs
  obtain ⟨j,_,e,hj⟩ := he
  rcases lt_trichotomy i j with ht|ht|ht
  · exact before hi hj ht
  · subst j
    rw [hi,Option.some.injEq,Prod.mk.injEq] at hj
    exact (hr.ne (congrArg Prod.fst hj.2)).elim
  · exact (stop_no (hr.halt _) (before hj hi ht)).elim

theorem end_iff (hr : Rules tab entry stop) (p N : ℕ) (hp : 1 ≤ p) (hn : p+2 ≤ N) :
    Go tab (pair entry p (N-p)) (out stop N) ↔
      ∀ j : ℕ, 1 ≤ j → j ≤ p → ¬(Nat.Prime j ∧ Nat.Prime (N-j)) := by
  induction p, hp using Nat.le_induction with
  | base =>
    constructor
    · rintro _ j _ _ ⟨hj,_⟩
      have := hj.two_le
      omega
    · intro _
      have h := hr.last (N-1) (by omega)
      rwa [show N-1+1 = N by omega] at h
  | succ p hp ih =>
    specialize ih (by omega)
    obtain ⟨ha,hb⟩ := hr.step (p+1) (N-(p+1)) (by omega) (by omega)
    rw [Nat.add_sub_cancel,show N-(p+1)+1 = N-p by omega] at hb
    constructor
    · intro he
      have hnp : ¬((p+1).Prime ∧ (N-(p+1)).Prime) := by
        intro hh
        have h := (pair_end hr _ _ N (by omega) le_rfl (end_tail hr (ha hh) he)).1
        omega
      intro j hj hj'
      rcases Nat.eq_or_lt_of_le hj' with rfl|h
      · exact hnp
      · exact ih.mp (end_tail hr (hb hnp) he) j hj (by omega)
    · intro h
      exact (hb (h _ (by omega) le_rfl)).trans
        (ih.mpr (fun j hj hj' => h j hj (by omega)))

theorem gap (B P : ℕ) : ∃ q : ℕ, B ≤ q ∧ q.Prime ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ P → ¬ (q+j).Prime := by
  obtain ⟨a,ha,hpa⟩ := Nat.exists_infinite_primes B
  let t := (a+P+2).factorial
  have ht : a+P+2 ≤ t := Nat.self_le_factorial _
  let S := (Finset.range (t+2)).filter Nat.Prime
  have hS : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hpa⟩
  let q := S.max' ⟨a,hS⟩
  have hq : q ∈ S := Finset.max'_mem _ _
  obtain ⟨hq',hqp⟩ := Finset.mem_filter.mp hq
  have hqt := Finset.mem_range.mp hq'
  refine ⟨q,ha.trans (Finset.le_max' _ _ hS),hqp,?_⟩
  intro j hj hJ hpr
  by_cases h : q+j < t+2
  · have hx : q+j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h,hpr⟩
    have : q+j ≤ q := Finset.le_max' _ _ hx
    omega
  · let d := q+j-t
    have hd : 2 ≤ d := by unfold d; omega
    have hd' : d ≤ a+P+2 := by unfold d;omega
    have hdt : d ∣ t := Nat.dvd_factorial (by omega) hd'
    have hdd : d ∣ q+j := by
      have he : t+d = q+j := by unfold d;omega
      exact he ▸ dvd_add hdt (dvd_refl d)
    have := hpr.eq_one_or_self_of_dvd d hdd
    unfold d at *
    omega
end Port
end

section
namespace Port
variable {k : ℕ} {tab : Tab k} {x c : Cfg k} {u : ℕ} {d : ℤ}

lemma trace_ceiling (hr : run tab x u = some (d,c)) : d ≤ (u:ℤ) := by
  induction u generalizing d c with
  | zero =>
    change some ((0:ℤ),x) = some (d,c) at hr
    rw [Option.some.injEq,Prod.mk.injEq] at hr
    omega
  | succ u ih =>
    rw [rs] at hr
    obtain ⟨⟨e,y⟩,hs,hz⟩ := Option.bind_eq_some_iff.mp hr
    have hi := ih hs
    dsimp only [tick] at hz
    obtain ⟨⟨b,r,q⟩,_,he⟩ := Option.map_eq_some_iff.mp hz
    have hd : e + (if r then (1:ℤ) else -1) = d := congrArg Prod.fst he
    split at hd <;> omega

lemma trace_cut (tab : Tab k) (x : Cfg k) (h : ℤ) (N u : ℕ) (hu : h + (u:ℤ) ≤ (N:ℤ)+2) :
    run tab (cut x h N) u = (run tab x u).map (fun z => (z.1,cut z.2 (h+z.1) N)) := by
  induction u with
  | zero =>
    change some ((0:ℤ),cut x h N) = some (0,cut x (h+0) N)
    rw [add_zero]
  | succ u ih =>
    rw [rs,rs,ih (by omega)]
    cases he : run tab x u with
    | none => rfl
    | some z =>
      obtain ⟨e,q,g⟩ := z
      have hi := trace_ceiling he
      have hc : 0 + (h+e) ≤ (N:ℤ)+2 := by omega
      simp only [Option.map_some,Option.bind_some,tick,cut,ite_eq_left hc]
      cases tab q (g 0) with
      | none => rfl
      | some v =>
        obtain ⟨b,r,s⟩ := v
        simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq,true_and]
        funext j
        split_ifs <;> first | rfl | omega

theorem cut_run (h : ℤ) (N : ℕ) (hu : h + (u:ℤ) ≤ (N:ℤ)+2)
    (hr : run tab x u = some (d,c)) :
    run tab (cut x h N) u = some (d,cut c (h+d) N) := by
  rw [trace_cut tab x h N u hu,hr];rfl

theorem cut_ray (entry : Fin k) (a N : ℕ) (ha : a+2 ≤ N) :
    cut (rayR entry a) 0 N = pair entry a (N-a) := by
  refine Prod.ext rfl ?_
  funext j
  simp only [cut,rayR,pair,add_zero]
  split
  · apply decide_eq_decide.mpr;omega
  · rw [eq_comm,decide_eq_false_iff_not];omega

theorem lift_often {h : ℤ} {p : ℕ} {entry : Fin k}
    (hd : ∃ᶠ N : ℕ in Filter.atTop, del tab entry x h p N u) :
    run tab x u = some (-h,rayR entry p) := by
  have hB := Filter.frequently_atTop.mp hd
  let M := p + u + h.toNat + 2
  obtain ⟨A,hA,hA'⟩ := hB M
  have hf (N : ℕ) (hn : M ≤ N) (hD : del tab entry x h p N u) :
      ∃ d : ℤ, (run tab x u).map (fun z => (z.1,cut z.2 (h+z.1) N)) =
        some (d,cut (rayR entry p) 0 N) := by
    unfold M at hn
    obtain ⟨d,he⟩ := hD
    rw [trace_cut tab x h N u (by omega),←cut_ray entry p N (by omega)] at he
    exact ⟨d,he⟩
  cases hr : run tab x u with
  | none =>
    obtain ⟨_,he⟩ := hf A hA hA'
    rw [hr] at he;contradiction
  | some z =>
    obtain ⟨e,y⟩ := z
    have he (N : ℕ) (hn : M ≤ N) (hD : del tab entry x h p N u) : cut y (h+e) N = cut (rayR entry p) 0 N := by
      obtain ⟨d,hd'⟩ := hf N hn hD
      rw [hr,Option.map_some,Option.some.injEq,Prod.mk.injEq] at hd'
      exact hd'.2
    have hy : y = rayR entry p := by
      have hq := congrArg Prod.fst (he A hA hA')
      refine Prod.ext hq ?_
      funext j
      obtain ⟨N,hN,hN'⟩ := hB (M + j.toNat + (h+e).toNat)
      have hh := congrArg (fun z : Cfg k => z.2 j) (he N (by omega) hN')
      simpa only [cut,ite_eq_left (show j+(h+e) ≤ (N:ℤ)+2 by omega),
        ite_eq_left (show j+0 ≤ (N:ℤ)+2 by omega)] using hh
    subst y
    have side (j : ℤ) (hj : (A:ℤ)+2 ≤ j) : j+(h+e) ≤ (A:ℤ)+2 ↔ j ≤ (A:ℤ)+2 := by
      have hg : 0 ≤ j ∧ j ≠ (p:ℤ)+1 := by unfold M at hA;omega
      have hh := congrArg (fun z : Cfg k => z.2 j) (he A hA hA')
      simp only [cut,rayR,decide_eq_true hg,add_zero] at hh
      split_ifs at hh <;> omega
    have hl := side ((A:ℤ)+2) le_rfl
    have hu := side ((A:ℤ)+3) (by omega)
    rw [show e = -h by omega]

theorem lift_run {h : ℤ} {p : ℕ} {entry : Fin k}
    (hd : ∀ᶠ N : ℕ in Filter.atTop, del tab entry x h p N u) :
    run tab x u = some (-h,rayR entry p) := lift_often hd.frequently

end Port
end

section
namespace Port
variable {k : ℕ} {tab : Tab k} {entry stop : Fin k}

theorem sweep (hr : Rules tab entry stop) (t : ℕ) (ht : 5 ≤ t) (ho : Odd t) (hc : ¬t.Prime) :
    Go tab (pair entry t 2) (out stop (t+2)) := by
  have all (p : ℕ) : ∀ q : ℕ, 1 ≤ p → 2 ≤ q → p+q = t+2 →
      Go tab (pair entry p q) (out stop (t+2)) := by
    induction p with
    | zero => intro q hp; omega
    | succ p ih =>
      intro q hp hq he
      by_cases h : p = 0
      · subst p
        rw [show t+2 = q+1 by omega]
        exact hr.last q hq
      have hn : ¬ ((p+1).Prime ∧ q.Prime) := by
        rintro ⟨hp',hq'⟩
        by_cases ha : p+1 = 2
        · exact hc ((show q = t by omega) ▸ hq')
        by_cases hb : q = 2
        · exact hc ((show p+1 = t by omega) ▸ hp')
        obtain ⟨i,hi⟩ := hp'.odd_of_ne_two ha
        obtain ⟨j,hj⟩ := hq'.odd_of_ne_two hb
        obtain ⟨l,hl⟩ := ho
        omega
      exact ((hr.step _ _ (by omega) hq).2 hn).trans (ih (q+1) (by omega) (by omega) (by omega))
  exact all t 2 (by omega) le_rfl rfl

theorem odd_end (hr : Rules tab entry stop) (t : ℕ) (ht : 5 ≤ t) (ho : Odd t) :
    ∃ m, Go tab (pair entry t 2) (out stop m) := by
  by_cases hp : t.Prime
  · have step := (hr.step t 2 (by omega) le_rfl).1 ⟨hp,Nat.prime_two⟩
    have ho' : Odd (t+2) := by
      obtain ⟨i,hi⟩ := ho
      exact ⟨i+1,by omega⟩
    by_cases hp' : (t+2).Prime
    · have step' := (hr.step (t+2) 2 (by omega) le_rfl).1 ⟨hp',Nat.prime_two⟩
      refine ⟨_,step.trans (step'.trans (sweep hr (t+2+2) (by omega) ?_ ?_))⟩
      · obtain ⟨i,hi⟩ := ho'
        exact ⟨i+1,by omega⟩
      · intro hp''
        have mod3 (n : ℕ) (h : 5 ≤ n) (hn : n.Prime) : n  %  3 ≠ 0 := by
          intro hm
          have hx := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hn).mp
            (Nat.dvd_of_mod_eq_zero hm)
          omega
        have h₁ := mod3 t ht hp
        have h₂ := mod3 _ (by omega) hp'
        have h₃ := mod3 _ (by omega) hp''
        omega
    · exact ⟨_,step.trans (sweep hr _ (by omega) ho' hp')⟩
  · exact ⟨_,sweep hr t ht ho hp⟩
end Port
end

section
namespace Port
variable {k : ℕ} {tab : Tab k} {entry stop : Fin k}

theorem ends_unique {x : Cfg k} {m n : ℕ} (hr : Rules tab entry stop)
    (hm : Go tab x (out stop m)) (hn : Go tab x (out stop n)) : m=n := by
  obtain ⟨i,_,d,hi⟩ := hm
  obtain ⟨j,_,e,hj⟩ := hn
  rcases lt_trichotomy i j with h|h|h
  · exact (stop_no (hr.halt _) (before hi hj h)).elim
  · subst j
    rw [hi,Option.some.injEq,Prod.mk.injEq] at hj
    have eq (z : ℤ) : (z = -1 ∨ 1 ≤ z ∧ z ≤ (m:ℤ)) ↔ (z = -1 ∨ 1 ≤ z ∧ z ≤ (n:ℤ)) := by
      exact decide_eq_decide.mp (congrArg (fun c : Cfg k => c.2 z) hj.2)
    have hm := eq m
    have hn := eq n
    omega
  · exact (stop_no (hr.halt _) (before hj hi h)).elim

theorem finish (hr : Rules tab entry stop) (b : Prop) [Decidable b] (w n m : ℕ)
    (hw : w ≤ 1) (hn : 5 ≤ n)
    (h : Go tab (if b then pair entry (n-w+2) 2 else pair entry 1 (n+1)) (out stop m)) :
    Finish b w n m := by
  constructor
  · intro hb
    rw [ite_eq_left hb] at h
    have hw' : 5 ≤ n-w+2 := by omega
    obtain ⟨ha,hb'⟩ := pair_end hr _ _ _ (by omega) le_rfl h
    refine ⟨ha,hb',fun ho hc => ends_unique hr h (sweep hr _ hw' ho hc),?_⟩
    intro hp
    obtain ⟨i,_,d,hi⟩ := (hr.step (n-w+2) 2 (by omega) le_rfl).1 ⟨hp,Nat.prime_two⟩
    obtain ⟨j,_,e,hj⟩ := h
    rcases lt_trichotomy i j with ht|ht|ht
    · exact (pair_end hr _ _ _ (by omega) le_rfl (before hi hj ht)).1
    · subst j
      rw [hi,Option.some.injEq,Prod.mk.injEq] at hj
      exact (hr.ne (congrArg Prod.fst hj.2)).elim
    · exact (stop_no (hr.halt _) (before hj hi ht)).elim
  · intro hb
    rw [ite_eq_right hb] at h
    exact ends_unique hr h (hr.last (n+1) (by omega))

theorem terminal (hr : Rules tab entry stop) (b : Prop) [Decidable b] (w n : ℕ)
    (hw : w ≤ 1) (hn : 5 ≤ n) (h : b → Odd (n-w+2)) :
    ∃ m, Go tab (if b then pair entry (n-w+2) 2 else pair entry 1 (n+1)) (out stop m) := by
  by_cases hb : b
  · rw [ite_eq_left hb]
    exact odd_end hr _ (by omega) (h hb)
  · rw [ite_eq_right hb]
    exact ⟨_,hr.last (n+1) (by omega)⟩

end Port
end

section
namespace Port
variable {k : ℕ} {tab : Tab k} {entry stop : Fin k} {x y c : Cfg k} {h l d e : ℤ} {i j u v p a B : ℕ}

def term (tab : Tab k) (stop : Fin k) (x : Cfg k) (m : ℕ) :=
  ∃ t f, run tab x t = some (f,out stop m)

theorem transit (hr : Rules tab entry stop) (r : run tab x i = some (d,y)) (m : ℕ) :
    term tab stop x m ↔ term tab stop y m := by
  constructor
  · rintro ⟨j,e,hj⟩
    rcases le_or_gt i j with h|h
    · exact ⟨_,_,run_tail r hj h⟩
    · exact False.elim (stop_no (hr.halt m) (before hj r h))
  · rintro ⟨j,e,hj⟩
    exact ⟨_,_,run_add r hj⟩

theorem term_pair (hr : Rules tab entry stop) (entryP q m : ℕ) :
    term tab stop (pair entry entryP q) m ↔ Go tab (pair entry entryP q) (out stop m) := by
  constructor
  · rintro ⟨t,f,h⟩
    refine ⟨t,?_,f,h⟩
    by_contra! ht
    have he : t = 0 := by omega
    subst t
    have ee : (0,pair entry entryP q) = (f,out stop m) := Option.some.inj h
    exact hr.ne (congrArg (fun x : ℤ × Cfg k => x.2.1) ee)
  · rintro ⟨t,_,f,h⟩
    exact ⟨t,f,h⟩

theorem to_pair (hr : Rules tab entry stop) (r : run tab x u = some (d,c))
    (N : ℕ) (hn : h + (u:ℤ) ≤ (N:ℤ)+2) (hg : ∃ i, del tab entry x h p N i) (m : ℕ) :
    Go tab (pair entry p (N-p)) (out stop m) ↔ term tab stop (cut c (h+d) N) m := by
  obtain ⟨i,f,hi⟩ := hg
  exact (term_pair hr ..).symm.trans ((transit hr hi m).symm.trans (transit hr (cut_run h N hn r) m))

theorem agrees (hr : Rules tab entry stop)
    (hg : ∀ N, B ≤ N → p+2 ≤ N → (∃ t, del tab entry x h p N t) ∧ (∃ t, del tab entry y l a N t))
    (r : run tab x u = some (d,c)) (s : run tab y v = some (e,c))
    (N M : ℕ) (hn : B ≤ N) (hm : B ≤ M) (hn' : p+2 ≤ N) (hm' : p+2 ≤ M)
    (hu : h+(u:ℤ) ≤ (N:ℤ)+2) (hv : l+(v:ℤ) ≤ (M:ℤ)+2)
    (he : (N:ℤ)-(h+d)=(M:ℤ)-(l+e)) (m : ℕ) :
    Go tab (pair entry p (N-p)) (out stop m) ↔ Go tab (pair entry a (M-a)) (out stop m) := by
  rw [to_pair hr r N hu (hg _ hn hn').1,to_pair hr s M hv (hg _ hm hm').2]
  have hc : cut c (h+d) N = cut c (l+e) M := by
    unfold cut
    congr 1
    funext t
    split_ifs <;> first | rfl | omega
  rw [hc]

theorem identify (hr : Rules tab entry stop) (ha : 1 ≤ a) (hp : a ≤ p)
    (hg : ∀ N, B ≤ N → p+2 ≤ N → (∃ t, del tab entry x h p N t) ∧ (∃ t, del tab entry y l a N t))
    (r : run tab x u = some (d,c)) (s : run tab y v = some (e,c)) :
    h+d=l+e ∧ ∀ j : ℕ, a < j → j ≤ p → ¬ Nat.Prime j := by
  let C := B+p+u+v+h.natAbs+l.natAbs+10
  let b := (h+d-(l+e)).toNat
  let f := (l+e-(h+d)).toNat
  obtain ⟨q,hq,_,hq'⟩ := gap C (p+1+b+f)
  let N := q+p+1+b
  let M := q+p+1+f
  have hbig : C ≤ N ∧ C ≤ M := by unfold N M;omega
  have hshift : (N:ℤ)-(h+d)=(M:ℤ)-(l+e) := by unfold N M b f;omega
  unfold C at hbig
  have hN := (end_iff hr p N (by omega) (by omega)).2 (by
    intro i hi hi' he
    have hx := hq' (p+1+b-i) (by omega) (by omega)
    exact hx (by rw [show q+(p+1+b-i)=N-i by unfold N;omega];exact he.2))
  have hM := (end_iff hr a M ha (by omega)).2 (by
    intro i hi hi' he
    have hx := hq' (p+1+f-i) (by omega) (by omega)
    exact hx (by rw [show q+(p+1+f-i)=M-i by unfold M;omega];exact he.2))
  have eq := ends_unique hr ((agrees hr hg r s N M (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) hshift N).mp hN) hM
  refine ⟨by omega,?_⟩
  intro j hj hjp hj'
  obtain ⟨q',hq1,hq2,hq3⟩ := gap C p
  unfold C at hq1
  have hb := (end_iff hr a (q'+j) ha (by omega)).2 (by
    intro i hi hi' he
    have hh := hq3 (j-i) (by omega) (by omega)
    exact hh (by rw [show q'+(j-i)=q'+j-i by omega];exact he.2))
  have hx := (agrees hr hg r s (q'+j) (q'+j) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (q'+j)).mpr hb
  exact (end_iff hr p (q'+j) (by omega) (by omega)).mp hx j (by omega) hjp
    ⟨hj',by rwa [Nat.add_sub_cancel]⟩
end Port
end

section
namespace Port
open Filter Finset

theorem limits {k : ℕ} {tab : Tab k} {x : Cfg k} {h : ℤ} {entry : Fin k} (p u : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ j ≤ p, ∀ t ≤ u, del tab entry x h j N t →
      run tab x t = some (-h,rayR entry j) := by
  have hu : ∀ᶠ N : ℕ in atTop, ∀ j ∈ Iic p, ∀ t ∈ Iic u, del tab entry x h j N t →
      run tab x t = some (-h,rayR entry j) := by
    refine (eventually_all_finset _).mpr fun j _ => (eventually_all_finset _).mpr fun t _ => ?_
    by_cases hdel : ∃ᶠ N : ℕ in atTop, del tab entry x h j N t
    · exact Eventually.of_forall (fun _ _ => lift_often hdel)
    · filter_upwards [not_frequently.mp hdel] with N hn
      exact fun hd => False.elim (hn hd)
  simpa only [mem_Iic] using hu

end Port
end

section
namespace Port
variable {k : ℕ} {tab : Tab k} {entry stop : Fin k}

private lemma cycle_after {x y : Cfg k} (hx : Go tab x x) (hy : Go tab x y) :
    Go tab y y := by
  apply Go.trans _ hy
  obtain ⟨t,ht,d,he⟩ := hx
  obtain ⟨u,hpos,e,h⟩ := hy
  clear hpos
  induction u using Nat.strong_induction_on generalizing e with
  | ind u ih =>
    by_cases hu : u < t
    · exact before h he hu
    · exact ih (u-t) (by omega) _ (run_tail he h (by omega))

private lemma path_not_cycle (hr : Rules tab entry stop) {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q)
    {i : ℕ} {d : ℤ} {z : Cfg k} (hi : run tab (pair entry p q) i = some (d,z)) :
    ¬ Go tab z z := by
  intro hz
  induction i using Nat.strong_induction_on generalizing p q d with
  | ind i ih =>
    by_cases h : p = 1
    · subst p
      obtain ⟨t,_,e,he⟩ := hr.last q hq
      rcases lt_trichotomy i t with h|h|h
      · exact stop_no (hr.halt _) (cycle_after hz (before hi he h))
      · subst t
        rw [hi,Option.some.injEq,Prod.mk.injEq] at he
        rw [he.2] at hz
        exact stop_no (hr.halt _) hz
      · exact stop_no (hr.halt _) (before he hi h)
    have hs : ∃ a b, 1 ≤ a ∧ 2 ≤ b ∧ Go tab (pair entry p q) (pair entry a b) := by
      obtain ⟨ha,hb⟩ := hr.step p q (by omega) hq
      by_cases h' : p.Prime ∧ q.Prime
      · exact ⟨p+q,2,by omega,le_rfl,ha h'⟩
      · exact ⟨p-1,q+1,by omega,by omega,hb h'⟩
    obtain ⟨a,b,ha,hb,t,ht,e,he⟩ := hs
    rcases lt_or_ge i t with h|h
    · exact no_loop hr a b ha hb (cycle_after hz (before hi he h))
    · exact ih (i-t) (by omega) ha hb (run_tail he hi h)

theorem pair_simple (hr : Rules tab entry stop) {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q)
    {i j : ℕ} {d e : ℤ} {z : Cfg k}
    (hi : run tab (pair entry p q) i = some (d,z))
    (hj : run tab (pair entry p q) j = some (e,z)) : i=j :=
  time_unique hi hj (path_not_cycle hr hp hq hi)

theorem clock (hr : Rules tab entry stop) {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q)
    {i j u v : ℕ} {d e f g : ℤ} {x y z : Cfg k}
    (hi : run tab x i = some (d,pair entry p q)) (hj : run tab y j = some (e,pair entry p q))
    (hu : run tab x u = some (f,z)) (hv : run tab y v = some (g,z)) : i+v=j+u := by
  rcases le_total u i with h|h
  · have := time_unique (run_add hv (run_tail hu hi h)) hj (no_loop hr p q hp hq)
    omega
  rcases le_total v j with h'|h'
  · have := time_unique (run_add hu (run_tail hv hj h')) hi (no_loop hr p q hp hq)
    omega
  · have := pair_simple hr hp hq (run_tail hi hu h) (run_tail hj hv h')
    omega

end Port
end

section
namespace Port

lemma outside_right {k t : ℕ} {tab : Tab k} {x y : Cfg k} {d : ℤ}
    (hr : run tab x t = some (d,y)) :
    d ≤ (t:ℤ) ∧ ∀ i : ℤ, (t:ℤ)+d < 2*i → y.2 (i-d) = x.2 i := by
  induction t generalizing d y with
  | zero =>
    change some ((0:ℤ),x) = some (d,y) at hr
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hr)
    simp
  | succ t ih =>
    change (run tab x t).bind (tick tab) = _ at hr
    obtain ⟨⟨e,z⟩,hs,hz⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨he,hu⟩ := ih hs
    dsimp only [tick] at hz
    obtain ⟨⟨b,r,q⟩,_,hw⟩ := Option.map_eq_some_iff.mp hz
    obtain ⟨hd,hy⟩ := Prod.mk.inj hw
    let s : ℤ := if r then 1 else -1
    change e+s = d at hd
    have h1 : -1 ≤ s ∧ s ≤ 1 := by unfold s;split <;> omega
    refine ⟨by omega,fun i hi => ?_⟩
    rw [←hy]
    change (if i-d+s=0 then b else z.2 (i-d+s)) = _
    rw [show i-d+s=i-e by omega,ite_eq_right (by omega : ¬ i-e=0)]
    exact hu i (by omega)

theorem step_min {k : ℕ} {tab : Tab k} {entry : Fin k} {j N t : ℕ} {d : ℤ}
    (hj : 2 ≤ j) (hn : j+2 ≤ N)
    (ht : run tab (pair entry j (N-j)) t = some (d,pair entry (j-1) (N-(j-1)))) :
    2*(j+1) ≤ t := by
  by_contra! h
  have hr := (outside_right ht).2
  rcases lt_trichotomy d 0 with hd|hd|hd
  · have he := hr ((N:ℤ)+2) (by omega)
    simp only [pair,decide_eq_decide] at he
    omega
  · have he := hr ((j:ℤ)+1) (by omega)
    simp only [pair,decide_eq_decide] at he
    omega
  · have he := hr ((N:ℤ)+2+d) (by omega)
    simp only [pair,decide_eq_decide] at he
    omega

theorem inject_end {k : ℕ} {tab : Tab k} {entry : Fin k} {t p N M : ℕ}
    {x : Cfg k} {d e : ℤ} (hn : p+2 ≤ N) (hm : p+2 ≤ M)
    (ha : run tab x t = some (d,pair entry p (N-p)))
    (hb : run tab x t = some (e,pair entry p (M-p))) : N=M := by
  have he := (Prod.mk.inj (Option.some.inj (ha.symm.trans hb))).2
  have hn' := congrArg (fun z : Cfg k => z.2 ((N:ℤ)+2)) he
  have hm' := congrArg (fun z : Cfg k => z.2 ((M:ℤ)+2)) he
  simp only [pair,decide_eq_decide] at hn' hm'
  omega

end Port
end

section
namespace Port
open Finset

theorem descend {k : ℕ} {tab : Tab k} {entry stop : Fin k} (hr : Rules tab entry stop)
    {p a N : ℕ} (ha : 1 ≤ a) (hp : a ≤ p) (hn : p+2 ≤ N)
    (hc : ∀ j : ℕ, a < j → j ≤ p → ¬ Nat.Prime j) :
    ∃ T : ℕ → ℕ, T p = 0 ∧ (∀ j : ℕ, a ≤ j → j ≤ p → T j ≤ T a ∧
      ∃ f : ℤ, run tab (pair entry p (N-p)) (T j) = some (f,pair entry j (N-j))) ∧
      (∀ j : ℕ, a < j → j ≤ p → T j + 2*(j+1) ≤ T (j-1)) := by
  have next (j : ℕ) (haj : a < j) (hjp : j ≤ p) :
      ∃ t : ℕ, ∃ d : ℤ, run tab (pair entry j (N-j)) t =
        some (d,pair entry (j-1) (N-(j-1))) := by
    obtain ⟨t,_,d,ht⟩ := (hr.step j (N-j) (by omega) (by omega)).2
      (fun h => hc j haj hjp h.1)
    exact ⟨t,d,by rwa [show N-(j-1) = N-j+1 by omega]⟩
  choose! t d H using next
  let S (j : ℕ) := ∑ i ∈ range (j+1), t i
  have mono : Monotone S := fun _ _ h =>
    sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ h)) (fun _ _ _ => Nat.zero_le _)
  let T (j : ℕ) := S p - S j
  have hz : T p = 0 := Nat.sub_self _
  have eq (j : ℕ) (haj : a < j) (hjp : j ≤ p) : T j + t j = T (j-1) := by
    have he : S j = S (j-1) + t j := by
      unfold S
      rw [show j-1+1 = j by omega,sum_range_succ]
    have := mono hjp
    unfold T
    omega
  refine ⟨T,hz,?_,?_⟩
  · intro j haj hjp
    refine ⟨Nat.sub_le_sub_left (mono haj) _,?_⟩
    induction hjp using Nat.decreasingInduction with
    | self => exact ⟨0,by rw [hz];rfl⟩
    | of_succ j hjp ih =>
      obtain ⟨f,hf⟩ := ih (by omega)
      have hstep := run_add hf (H (j+1) (by omega) hjp)
      rw [eq (j+1) (by omega) hjp,Nat.add_sub_cancel] at hstep
      exact ⟨_,hstep⟩
  · intro j haj hjp
    rw [← eq j haj hjp]
    exact Nat.add_le_add_left (step_min (by omega) (by omega) (H j haj hjp)) _

end Port
end

section
open Port Filter

theorem Conjectures.Goldbach.TmRayDescentClock : (by
  classical
  exact
    ∀ (k : ℕ) (tab : Fin k → Bool → Option (Bool × Bool × Fin k)) (entry stop : Fin k),
    let Cfg := Fin k × (ℤ → Bool)
    let tick := fun z : ℤ × Cfg =>
      (tab z.2.1 (z.2.2 0)).map fun (b, right, s) =>
        let d : ℤ := if right then 1 else -1
        (z.1 + d, s, fun i : ℤ => if i + d = 0 then b else z.2.2 (i + d))
    let run := fun (x : Cfg) (t : ℕ) =>
      Nat.rec (motive := fun _ => Option (ℤ × Cfg)) (some (0, x))
        (fun _ prev => prev.bind tick) t
    let go := fun x y : Cfg => ∃ t : ℕ, 0 < t ∧ ∃ d : ℤ, run x t = some (d, y)
    let pair := fun p q : ℕ =>
      (entry, fun i : ℤ => decide ((0 ≤ i ∧ i ≤ (p : ℤ)) ∨
        ((p : ℤ) + 2 ≤ i ∧ i ≤ (p : ℤ) + (q : ℤ) + 2)))
    let out := fun n : ℕ =>
      (stop, fun i : ℤ => decide (i = -1 ∨ (1 ≤ i ∧ i ≤ (n : ℤ))))
    entry ≠ stop →
    (∀ p q : ℕ, 2 ≤ p → 2 ≤ q →
      (Nat.Prime p ∧ Nat.Prime q → go (pair p q) (pair (p+q) 2)) ∧
      (¬ (Nat.Prime p ∧ Nat.Prime q) → go (pair p q) (pair (p-1) (q+1)))) →
    (∀ q : ℕ, 2 ≤ q → go (pair 1 q) (out (q+1))) →
    (∀ n : ℕ, tick (0, out n) = none) →
    let ray := fun p : ℕ =>
      (entry, fun i : ℤ => decide (0 ≤ i ∧ i ≠ (p : ℤ) + 1))
    let cut := fun (x : Cfg) (h : ℤ) (N : ℕ) =>
      (x.1, fun j : ℤ => if j+h ≤ (N : ℤ)+2 then x.2 j else false)
    let delivers := fun (x : Cfg) (h : ℤ) (p N t : ℕ) =>
      ∃ d : ℤ, run (cut x h N) t = some (d,pair p (N-p))
    ∀ (x y : Cfg) (h l : ℤ) (p a B : ℕ), 1 ≤ a → a ≤ p →
      (∀ N : ℕ, B ≤ N → p+2 ≤ N →
        (∃ t, delivers x h p N t) ∧ (∃ t, delivers y l a N t)) →
      ∀ (u v : ℕ) (d e : ℤ) (c : Cfg),
        run x u = some (d,c) → run y v = some (e,c) →
        h + d = l + e ∧ (∀ j : ℕ, a < j → j ≤ p → ¬ Nat.Prime j) ∧
        (x = y → h = l → u = v) ∧
        (∀ N : ℕ, p+2 ≤ N → h + (u : ℤ) ≤ (N : ℤ)+2 → l + (v : ℤ) ≤ (N : ℤ)+2 →
          ∀ i j : ℕ, delivers x h p N i → delivers y l a N j →
            ∃ (r : ℕ) (f : ℤ), i + r + v = j + u ∧
              run (pair p (N-p)) r = some (f,pair a (N-a))) ∧
        (y = ray a → l = 0 →
          ∃ T : ℕ → ℕ, T a + v = u ∧
            (∀ j : ℕ, a ≤ j → j ≤ p →
              T j ≤ u ∧ run x (T j) = some (-h,ray j) ∧
              ∀ N : ℕ, p+2 ≤ N → h + (u : ℤ) ≤ (N : ℤ)+2 →
                run (cut x h N) (T j) = some (-h,pair j (N-j))) ∧
            (∀ j : ℕ, a < j → j ≤ p → T j + 2*(j+1) ≤ T (j-1)))) := by
  classical
  intro k tab entry stop cfg tick₀ run₀ go₀ pair₀ out₀ hne ht hs he ray₀ cut₀ del₀
    x y h l p a B ha hp hg u v d e c ra rb
  have rule : Rules tab entry stop := ⟨hne,ht,hs,he⟩
  change run tab x u = some (d,c) at ra
  change run tab y v = some (e,c) at rb
  change ∀ N, B ≤ N → p+2 ≤ N → (∃ t, del tab entry x h p N t) ∧ (∃ t, del tab entry y l a N t) at hg
  obtain ⟨hal,hc⟩ := identify rule ha hp hg ra rb
  let C := B+p+2+u+v+h.natAbs+l.natAbs
  have ctl (N : ℕ) (hu : h+(u:ℤ) ≤ (N:ℤ)+2) (hv : l+(v:ℤ) ≤ (N:ℤ)+2)
      {i j : ℕ} (hn : p+2 ≤ N)
      (hi : del tab entry x h a N i) (hj : del tab entry y l a N j) :
      i + v = j + u := by
    obtain ⟨f,hi⟩ := hi
    obtain ⟨g,hj⟩ := hj
    have h1 := cut_run h N hu ra
    rw [hal] at h1
    exact Port.clock rule ha (by omega) hi hj h1 (cut_run l N hv rb)
  refine ⟨hal,hc,?_,?_,?_⟩
  · intro hxy hhl
    obtain ⟨i,f,hi⟩ := (hg C (by unfold C;omega) (by unfold C;omega)).1
    have h1 := cut_run h C (by unfold C;omega) ra
    have h2 := cut_run l C (by unfold C;omega) rb
    rw [hal] at h1
    rw [←hxy,←hhl] at h2
    rw [←hhl] at h1
    have he' := Port.clock rule (by omega) (by unfold C;omega) hi hi h1 h2
    omega
  · intro N hn hu hv i j hi hj
    obtain ⟨T,_,hT,_⟩ := descend rule ha hp hn hc
    obtain ⟨_,f,hf⟩ := hT a le_rfl hp
    obtain ⟨g,hi⟩ := hi
    exact ⟨T a,f,ctl N hu hv hn ⟨_,run_add hi hf⟩ hj,hf⟩
  · intro hy hl
    obtain ⟨N,hN,lim⟩ := ((eventually_ge_atTop C).and
      (limits (tab:=tab) (entry:=entry) (x:=x) (h:=h) p u)).exists
    have hn : p+2 ≤ N := by unfold C at hN;omega
    obtain ⟨i,f,hi⟩ := (hg N (by unfold C at hN;omega) hn).1
    obtain ⟨T,_,hT,hstep⟩ := descend rule ha hp hn hc
    have go (j : ℕ) (hj : a ≤ j) (hj' : j ≤ p) : del tab entry x h j N (i+T j) := by
      obtain ⟨_,g,he'⟩ := hT j hj hj'
      exact ⟨_,run_add hi he'⟩
    have h0 : del tab entry y l a N 0 := by
      change y = rayR entry a at hy
      rw [hy,hl,del,cut_ray entry a N (by omega)]
      exact ⟨0,rfl⟩
    have he' := ctl N (by unfold C at hN;omega) (by unfold C at hN;omega) hn (go a le_rfl hp) h0
    refine ⟨fun j => i+T j,by dsimp;omega,?_,?_⟩
    · intro j hj hj'
      have htj : i + T j ≤ u := by have := (hT j hj hj').1;omega
      have hu := lim j hj' (i+T j) htj (go j hj hj')
      refine ⟨htj,hu,?_⟩
      intro M hm hl'
      have hx := cut_run h M (by omega) hu
      rw [add_neg_cancel,cut_ray _ _ _ (by omega)] at hx
      exact hx
    · intro j hj hj'
      dsimp only
      have := hstep j hj hj'
      omega
end
