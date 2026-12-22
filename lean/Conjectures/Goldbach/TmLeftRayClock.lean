import Mathlib

/- Prove alignment of truncated rays by terminal clocks and composite sweeps. -/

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

lemma aligned_one (a b : Prop) (w x y C : ℕ) (hw : w ≤ 1)
    (h : ∀ s : ℕ, C ≤ s → (a → Odd (s+x-w+2)) →
      ∃ m, Finish a w (s+x) m ∧ Finish b w (s+y) m) (ha : a) : b ∧ y ≤ x := by
  let k := C+x+3
  let t := 3*(2*k+1)
  let s := t+w-2-x
  have hk : 3 ≤ k := by unfold k; omega
  have hs : C+2 ≤ s := by unfold s t k; omega
  have he : s+x-w+2=t := by unfold s t k; omega
  have ht : Odd t := ⟨3*k+1,by unfold t;omega⟩
  have hn : ¬ t.Prime := by
    apply (Nat.not_prime_iff_exists_mul_eq (show 1 < t by unfold t;omega)).mpr
    exact ⟨3,2*k+1,by unfold t;omega,by unfold t;omega,rfl⟩
  obtain ⟨m,hm,hb⟩ := h s (by omega) (fun _ => he.symm ▸ ht)
  have hg := hm.1 ha
  rw [he] at hg
  have hmt := hg.2.2.1 ht hn
  have hb' : b := by
    by_contra hnb
    have hm' := hb.2 hnb
    obtain ⟨p,hl,hp⟩ := Nat.exists_infinite_primes (C+x+6)
    let r := p+w-2-x
    have hr : C+2 ≤ r := by unfold r;omega
    have he' : r+x-w+2=p := by unfold r;omega
    obtain ⟨n,ha',hb''⟩ := h r (by omega) (fun _ => he'.symm ▸ hp.odd_of_ne_two (by omega))
    have hne := hb''.2 hnb
    have hs' := ha'.1 ha
    rw [he'] at hs'
    have := hs'.2.2.2 hp
    omega
  have := (hb.1 hb').1
  exact ⟨hb',by omega⟩

theorem align (a b : Prop) (w x y C : ℕ) (hw : w ≤ 1)
    (h : ∀ s : ℕ, C ≤ s →
      ((a → Odd (s+x-w+2)) → ∃ m, Finish a w (s+x) m ∧ Finish b w (s+y) m) ∧
      ((b → Odd (s+y-w+2)) → ∃ m, Finish a w (s+x) m ∧ Finish b w (s+y) m)) :
    (a ↔ b) ∧ x=y := by
  have ha := aligned_one a b w x y C hw (fun s hs => (h s hs).1)
  have hb := aligned_one b a w y x C hw (by
    intro s hs ho
    obtain ⟨m,h₁,h₂⟩ := (h s hs).2 ho
    exact ⟨m,h₂,h₁⟩)
  have he : a ↔ b := ⟨fun h => (ha h).1,fun h => (hb h).1⟩
  refine ⟨he,?_⟩
  by_cases h₁ : a
  · exact le_antisymm (hb (he.mp h₁)).2 (ha h₁).2
  have h₂ : ¬ b := mt he.mpr h₁
  obtain ⟨m,hx,hy⟩ := (h C le_rfl).1 (fun hu => False.elim (h₁ hu))
  have := (hx.2 h₁).symm.trans (hy.2 h₂)
  omega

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

lemma run_floor {k t : ℕ} {tab : Tab k} {x y : Cfg k} {d : ℤ}
    (hr : run tab x t = some (d,y)) : -(t:ℤ) ≤ d := by
  induction t generalizing d y with
  | zero =>
    change some ((0:ℤ),x) = some (d,y) at hr
    rw [Option.some.injEq,Prod.mk.injEq] at hr
    omega
  | succ t ih =>
    change (run tab x t).bind (tick tab) = _ at hr
    obtain ⟨⟨e,z⟩,hs,hz⟩ := Option.bind_eq_some_iff.mp hr
    have hi := ih hs
    dsimp only [tick] at hz
    obtain ⟨⟨b,r,q⟩,_,he⟩ := Option.map_eq_some_iff.mp hz
    have hd : e + (if r then (1:ℤ) else -1) = d := congrArg Prod.fst he
    split at hd <;> omega

theorem coupled {k : ℕ} {tab : Tab k} {q : Fin k} {h : ℤ} {w n u i : ℕ} {d f : ℤ}
    {z dst : Cfg k} (hw : w ≤ 1) (hn : -(n:ℤ) < h)
    (hd : ∀ j : ℤ, j < 0 → dst.2 j = false)
    (hgo : run tab (src q h w n) i = some (f,dst))
    (hr : run tab (ray q h) u = some (d,z)) (hu : (u:ℤ) < n+h) :
    u < i ∧ run tab (src q h w n) u = some (d,patch q h w n d z) := by
  obtain ⟨t,y,ht,_,hi,hpre⟩ := reach tab q h w n hw hn dst hd ⟨i,f,hgo⟩
  have ht' := run_floor ht
  have hut : u < t := by omega
  refine ⟨hut.trans (hi i f hgo),?_⟩
  obtain ⟨a,b,hg,_⟩ := hpre u hut.le
  have he := hg.1
  rw [hr,Option.some.injEq,Prod.mk.injEq] at he
  rw [he.1,he.2]
  exact hg.2.2.2 n le_rfl

theorem patch_eq {k : ℕ} {q q' : Fin k} {h h' d e : ℤ} {w n m : ℕ} {z : Cfg k}
    (he : (n:ℤ)+h+d=(m:ℤ)+h'+e) (hn : -(n:ℤ) ≤ 0) :
    patch q h w n d z = patch q' h' w m e z := by
  simp only [patch,src,Prod.mk.injEq,true_and]
  funext j
  split_ifs with ha hb hb
  · apply decide_eq_decide.mpr
    omega
  · omega
  · omega
  · rfl
end Port
end

section
namespace Port
variable {k : ℕ} {tab : Tab k} {entry stop : Fin k} {w : ℕ}
def goal (entry : Fin k) (b : Prop) [Decidable b] (w n : ℕ) :=
  if b then pair entry (n-w+2) 2 else pair entry 1 (n+1)
theorem goal_fst (entry : Fin k) (b : Prop) [Decidable b] (w n : ℕ) :
    (goal entry b w n).1 = entry := by unfold goal;split <;> rfl
theorem goal_left (entry : Fin k) (b : Prop) [Decidable b] (w n : ℕ) (j : ℤ) (hj : j < 0) :
    (goal entry b w n).2 j = false := by
  unfold goal;split <;> simp only [pair,decide_eq_false_iff_not] <;> omega

theorem pass (hr : Rules tab entry stop) {x y : Cfg k} {b : Prop} [Decidable b] {n m : ℕ}
    (hy : Go tab x y) (hz : Go tab x (goal entry b w n)) (he : Go tab y (out stop m)) :
    Go tab (goal entry b w n) (out stop m) := by
  obtain ⟨s,_,d,hs⟩ := hy.trans he
  obtain ⟨t,_,e,ht⟩ := hz
  rcases lt_trichotomy t s with h|h|h
  · exact before ht hs h
  · subst t
    rw [hs,Option.some.injEq,Prod.mk.injEq] at ht
    apply False.elim
    apply hr.ne
    rw [←goal_fst entry b w n,←ht.2];rfl
  · exact False.elim (stop_no (hr.halt m) (before hs ht h))

theorem bridge {q : Fin k} {h : ℤ} {u : ℕ} {d : ℤ} {c : Cfg k}
    (entry : Fin k) (b : Prop) [Decidable b] (hw : w ≤ 1)
    (r : run tab (ray q h) u = some (d,c)) (n : ℕ) (hu : (u:ℤ) < n+h)
    (hg : ∃ i f, run tab (src q h w n) i = some (f,goal entry b w n)) :
    Go tab (patch q h w n d c) (goal entry b w n) := by
  obtain ⟨i,f,hg⟩ := hg
  obtain ⟨lt,e⟩ := coupled hw (by omega) (goal_left entry b w n) hg r hu
  exact before e hg lt
theorem synchronize {q q' : Fin k} {h l : ℤ} {u v : ℕ} {d e : ℤ} {c : Cfg k}
    (hw : w ≤ 1) (r : run tab (ray q h) u = some (d,c)) (s : run tab (ray q' l) v = some (e,c))
    (n : ℕ) (hu : (u:ℤ) < n+h) (hv : (v:ℤ) < n+l) (he : h+d=l+e)
    (y : Cfg k) (hd : ∀ j : ℤ, j < 0 → y.2 j = false) (hy : ¬Go tab y y)
    (i j : ℕ) (f g : ℤ)
    (hi : run tab (src q h w n) i = some (f,y))
    (hj : run tab (src q' l w n) j = some (g,y)) : u+j=v+i := by
  obtain ⟨h1,c1⟩ := coupled hw (by omega) hd hi r hu
  obtain ⟨h2,c2⟩ := coupled hw (by omega) hd hj s hv
  have a := run_tail c1 hi h1.le
  have b := run_tail c2 hj h2.le
  have kp : patch q h w n d c = patch q' l w n e c := patch_eq (by omega) (by omega)
  rw [kp] at a
  have := time_unique a b hy
  omega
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
open Port

theorem Conjectures.Goldbach.TmLeftRayClock : (by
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
    ∀ (w : ℕ) (cross : Fin k), w ≤ 1 →
    let PP := fun a : Option ℕ => a = none
    let h := fun a : Option ℕ => if PP a then 2 - (w : ℤ) else -((a.getD 0 : ℕ) : ℤ)
    let state := fun a : Option ℕ => if PP a then entry else cross
    let ok := fun (a : Option ℕ) (n : ℕ) =>
      if PP a then 2+w ≤ n else 2*(a.getD 0)+4 ≤ n
    let ray := fun a : Option ℕ =>
      (state a, fun j : ℤ => decide (j + h a ≤ 0))
    let src := fun (a : Option ℕ) (n : ℕ) =>
      (state a, fun j : ℤ =>
        let i := j + h a
        decide ((-(n : ℤ)-3 ≤ i ∧ i ≤ -(n : ℤ)-2+w) ∨
          (1-(n : ℤ) ≤ i ∧ i ≤ 0)))
    let dst := fun (a : Option ℕ) (n : ℕ) =>
      if PP a then pair (n-w+2) 2 else pair 1 (n+1)
    (∀ (a : Option ℕ) (n : ℕ), ok a n → ∃ (t : ℕ) (d : ℤ),
      run (src a n) t = some (d, dst a n)) →
    ∀ (a b : Option ℕ) (u v : ℕ) (d e : ℤ) (c : Cfg),
      run (ray a) u = some (d,c) → run (ray b) v = some (e,c) →
      (PP a ↔ PP b) ∧ h a + d = h b + e ∧ (a = b → u = v) ∧
      ∀ n : ℕ, ok a n → ok b n → (u : ℤ) < n + h a → (v : ℤ) < n + h b →
        ∀ (i j : ℕ) (f g : ℤ), run (src a n) i = some (f, dst a n) →
          run (src b n) j = some (g, dst b n) → u + j = v + i) := by
  classical
  intro k tab entry stop cfg tick₀ run₀ go₀ pair₀ out₀ hne ht hs he w cross hw
    PP h state ok ray₀ src₀ dst hg a b u v d e c ra rb
  have rule : Rules tab entry stop := ⟨hne,ht,hs,he⟩
  change run tab (ray (state a) (h a)) u = some (d,c) at ra
  change run tab (ray (state b) (h b)) v = some (e,c) at rb
  let x := (h b+e-(h a+d)).toNat
  let y := (h a+d-(h b+e)).toNat
  let C := u+v+2*a.getD 0+2*b.getD 0+(h a).natAbs+(h b).natAbs+10
  have big (s : ℕ) (hh : C ≤ s) :
      5 ≤ s ∧ ok a (s+x) ∧ ok b (s+y) ∧ (u:ℤ) < (s+x:ℕ)+h a ∧ (v:ℤ) < (s+y:ℕ)+h b := by
    unfold C at hh
    simp only [ok]
    split_ifs <;> omega
  have ha : (PP a ↔ PP b) ∧ x=y := by
    apply align (PP a) (PP b) w x y C hw
    intro s hh
    obtain ⟨hs,oa,ob,ua,ub⟩ := big s hh
    have ga := bridge entry (PP a) hw ra (s+x) ua (hg a (s+x) oa)
    have gb := bridge entry (PP b) hw rb (s+y) ub (hg b (s+y) ob)
    have hp : patch (state a) (h a) w (s+x) d c = patch (state b) (h b) w (s+y) e c :=
      patch_eq (by unfold x y;omega) (by omega)
    rw [hp] at ga
    constructor
    · intro ho
      obtain ⟨m,hm⟩ := terminal rule (PP a) w (s+x) hw (by omega) ho
      exact ⟨m,finish rule (PP a) w (s+x) m hw (by omega) hm,
        finish rule (PP b) w (s+y) m hw (by omega) (pass rule ga gb hm)⟩
    · intro ho
      obtain ⟨m,hm⟩ := terminal rule (PP b) w (s+y) hw (by omega) ho
      exact ⟨m,finish rule (PP a) w (s+x) m hw (by omega) (pass rule gb ga hm),
        finish rule (PP b) w (s+y) m hw (by omega) hm⟩
  have hal : h a+d=h b+e := by have := ha.2;unfold x y at this;omega
  have sync (n : ℕ) (oa : ok a n) (_ob : ok b n) (ua : (u:ℤ) < n+h a) (ub : (v:ℤ) < n+h b)
      (i j : ℕ) (f g : ℤ) (hi : run₀ (src₀ a n) i = some (f,dst a n))
      (hj : run₀ (src₀ b n) j = some (g,dst b n)) : u+j=v+i := by
    have ee : dst a n = dst b n := by
      dsimp only [dst]
      split_ifs <;> first | rfl | tauto
    rw [←ee] at hj
    have hnl : ¬Go tab (dst a n) (dst a n) := by
      dsimp only [dst]
      simp only [ok] at oa
      split_ifs at * <;> exact no_loop rule _ _ (by omega) (by omega)
    exact synchronize hw ra rb n ua ub hal (dst a n) (goal_left entry (PP a) w n) hnl i j f g hi hj
  refine ⟨ha.1,hal,?_,sync⟩
  intro hab
  obtain ⟨_,oa,ob,ua,ub⟩ := big C le_rfl
  rw [←ha.2] at ob ub
  obtain ⟨i,f,hi⟩ := hg a (C+x) oa
  have hj : run₀ (src₀ b (C+x)) i = some (f,dst b (C+x)) := by rw [←hab];exact hi
  have := sync (C+x) oa ob ua ub i i f f hi hj
  omega
end
