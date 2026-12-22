import Mathlib

/- Couple finite tapes to a ray up to the first passage and count distinct right traces. -/

section
namespace Port

theorem card {k : ℕ} (T : ℕ → ℕ) (C : ℕ → Fin k × (ℤ → Bool)) (ok : ℕ → Prop)
    (hm : ∀ n, ok n → ∀ m, n < m → T n < T m)
    (ht : ∀ n, ok n → ∀ j : ℤ, j ≤ 0 → (C n).2 j = true)
    (hu : ∀ n m, ok n → ok m → C n = C m → T n = T m) :
    ∀ B m : ℕ, k * 2^B < m → ∀ f : Fin m → ℕ, Function.Injective f → (∀ i, ok (f i)) →
    ∃ (i : Fin m) (j : ℤ), (B : ℤ) < j ∧ (C (f i)).2 j = true := by
  intro B m h f hf ho
  by_contra! hw
  let enc : Fin m → Fin k × (Fin B → Bool) :=
    fun i => ((C (f i)).1,fun j => (C (f i)).2 ((j.val:ℤ)+1))
  have hi : Function.Injective enc := by
    intro i j he
    have hc : C (f i) = C (f j) := by
      have hstate := congrArg Prod.fst he
      refine Prod.ext hstate ?_
      funext x
      by_cases h0 : x ≤ 0
      · rw [ht _ (ho i) _ h0,ht _ (ho j) _ h0]
      by_cases hb : (B:ℤ) < x
      · simp [hw i x hb,hw j x hb]
      have hx := congrFun (congrArg Prod.snd he) (⟨(x-1).toNat,by omega⟩ : Fin B)
      change (C (f i)).2 (((x-1).toNat:ℤ)+1) = (C (f j)).2 (((x-1).toNat:ℤ)+1) at hx
      rwa [show ((x-1).toNat:ℤ)+1 = x by omega] at hx
    have he' := hu _ _ (ho i) (ho j) hc
    apply hf
    rcases lt_trichotomy (f i) (f j) with hl|hl|hl
    · exact False.elim ((hm _ (ho i) _ hl).ne he')
    · exact hl
    · exact False.elim ((hm _ (ho j) _ hl).ne he'.symm)
  apply h.not_ge
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective enc hi

end Port
end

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
theorem Conjectures.Goldbach.TmPortFirstPassage : (by
  classical
  exact
    ∀ (k : ℕ) (tab : Fin k → Bool → Option (Bool × Bool × Fin k)) (entry : Fin k),
    let Cfg := Fin k × (ℤ → Bool)
    let tick := fun z : ℤ × Cfg =>
      (tab z.2.1 (z.2.2 0)).map fun (b, right, s) =>
        let d : ℤ := if right then 1 else -1
        (z.1 + d, s, fun i : ℤ => if i + d = 0 then b else z.2.2 (i + d))
    let run := fun (x : Cfg) (t : ℕ) =>
      Nat.rec (motive := fun _ => Option (ℤ × Cfg)) (some (0, x))
        (fun _ prev => prev.bind tick) t
    let pair := fun p q : ℕ =>
      (entry, fun i : ℤ => decide ((0 ≤ i ∧ i ≤ (p : ℤ)) ∨
        ((p : ℤ) + 2 ≤ i ∧ i ≤ (p : ℤ) + (q : ℤ) + 2)))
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
    ∀ (a : Option ℕ),
      (∀ n : ℕ, ok a n → ∃ (t : ℕ) (d : ℤ),
        run (src a n) t = some (d, dst a n)) →
      ∃ (T : ℕ → ℕ) (C : ℕ → Cfg),
        (∀ n : ℕ, ok a n →
          run (ray a) (T n) = some (-(n : ℤ)-h a,C n) ∧
          (∀ j : ℤ, j ≤ 0 → (C n).2 j = true) ∧
          (∀ (t : ℕ) (d : ℤ), run (src a n) t = some (d,dst a n) → T n < t) ∧
          (∀ m : ℕ, n < m → T n < T m) ∧
          ∀ r : ℕ, r ≤ T n → ∃ (d : ℤ) (z : Cfg),
            run (ray a) r = some (d,z) ∧
            (r < T n → -(n : ℤ) < h a + d) ∧
            ∀ m : ℕ, n ≤ m →
              run (src a m) r = some (d,z.1,fun j : ℤ =>
                if j + d + h a ≤ -(m : ℤ) then (src a m).2 (j+d) else z.2 j)) ∧
        ((∀ (u v : ℕ) (d e : ℤ) (z : Cfg),
          run (ray a) u = some (d,z) → run (ray a) v = some (e,z) → u = v) →
          ∀ B m : ℕ, k * 2^B < m → ∀ f : Fin m → ℕ, Function.Injective f →
            (∀ i, ok a (f i)) → ∃ (i : Fin m) (j : ℤ), (B : ℤ) < j ∧
              (C (f i)).2 j = true)) := by
  classical
  intro k tab entry cfg tick0 run0 pair w cross hw PP h state ok ray0 src0 dst a hg
  have hn (n : ℕ) (ho : ok a n) : -(n:ℤ) < h a := by
    by_cases ha : PP a <;> simp only [ok,h,ha,ite_true,ite_false] at ho ⊢ <;> omega
  have mono (n : ℕ) (ho : ok a n) (m : ℕ) (hlt : n < m) : ok a m := by
    by_cases ha : PP a <;> simp only [ok,ha,ite_true,ite_false] at ho ⊢ <;> omega
  have hd (n : ℕ) (j : ℤ) (hj : j < 0) : (dst a n).2 j = false := by
    dsimp only [dst,pair]
    split <;> simp only [decide_eq_false_iff_not] <;> omega
  let : Nonempty (Port.Cfg k) := ⟨Port.ray entry 0⟩
  choose! T C H using fun (n : ℕ) (ho : ok a n) =>
    Port.reach tab (state a) (h a) w n hw (hn n ho) (dst a n) (hd n) (hg n ho)
  have strict (n : ℕ) (ho : ok a n) (m : ℕ) (hlt : n < m) : T n < T m := by
    by_contra! hle
    obtain ⟨d,y,hy,_⟩ := (H n ho).2.2.2 (T m) hle
    have he := hy.1
    rw [(H m (mono n ho m hlt)).1] at he
    have he' := (Prod.mk.inj (Option.some.inj he)).1
    have hh := hy.2.1
    omega
  refine ⟨T,C,?_,?_⟩
  · intro n ho
    obtain ⟨h₁,h₂,h₃,h₄⟩ := H n ho
    refine ⟨h₁,h₂,h₃,strict n ho,?_⟩
    intro r hr
    obtain ⟨d,y,hy,hlt⟩ := h₄ r hr
    exact ⟨d,y,hy.1,hlt,hy.2.2.2⟩
  · intro hinj
    apply Port.card T C (ok a) strict (fun n ho => (H n ho).2.1)
    intro n m h₁ h₂ he
    have hh := (H n h₁).1
    rw [he] at hh
    exact hinj _ _ _ _ _ hh (H m h₂).1
end
