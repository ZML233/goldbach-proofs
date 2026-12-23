import Mathlib

set_option maxHeartbeats 8000000 in

theorem Conjectures.CenterManuscripts.FieldRelativeEquivalence : (by
  classical
  exact let Red := fun (A B : ℕ → ℕ → Prop) => ∃ step : (ℕ × List ℕ) →. (ℕ ⊕ ℕ), Partrec step ∧ ∀ o : ℕ → ℕ, (∀ q, (∃ z, B q z) → B q (o q)) → ∀ x, (∃ v, A x v) → ∃ (l : List ℕ) (v : ℕ), A x v ∧ Sum.inr v ∈ step (x,l) ∧ ∀ i : Fin l.length, ∃ q, Sum.inl q ∈ step (x,l.take i.val) ∧ (∃ z, B q z) ∧ l.get i = o q; let Join := fun (A B : ℕ → ℕ → Prop) (x v : ℕ) => if x % 2 = 0 then A (x/2) v else B (x/2) v; ∀ D P H T R : ℕ → ℕ → Prop, Red P D → Red H P → Red T P → Red R T → Red T R → Red D (Join H T) → (Red D P ∧ Red P D) ∧ (Red P (Join H T) ∧ Red (Join H T) P) ∧ (Red (Join H T) (Join H R) ∧ Red (Join H R) (Join H T))) := by
  intro Red Join D P H T R pd hp tp rt tr dj
  have comp : ∀ A B C, Red A B → Red B C → Red A C := by
    intro A B C ab bc
    obtain ⟨f,cf,hf⟩ := ab
    obtain ⟨g,cg,hg⟩ := bc
    let V := ℕ ⊕ ℕ
    let S := (ℕ × List ℕ) × List ℕ × List ℕ
    let ask := fun (s : S) (q : ℕ) =>
      List.casesOn (motive := fun _ => V ⊕ S) s.2.2 (.inl (.inl q))
        (fun b bs => .inr (s.1,s.2.1 ++ [b],bs))
    have ca : Primrec₂ ask := by
      refine Primrec.list_casesOn (f := fun p : S × ℕ => p.1.2.2)
        (g := fun p => Sum.inl (Sum.inl p.2))
        (h := fun p bl => Sum.inr (p.1.1,p.1.2.1 ++ [bl.1],bl.2))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.sumInl.comp (Primrec.sumInl.comp Primrec.snd)) ?_
      exact Primrec.sumInr.comp (Primrec.pair
        (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.pair (Primrec.list_concat.comp
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)))
    let act := fun (s : S) (w : V) =>
      Sum.casesOn (motive := fun _ => V ⊕ S) w (ask s)
        (fun b => .inr ((s.1.1,s.1.2 ++ [b]),[],s.2.2))
    have ct : Primrec₂ act := by
      refine Primrec.sumCasesOn (f := fun p : S × V => p.2) (g := fun p q => ask p.1 q)
        (h := fun p b => Sum.inr ((p.1.1.1,p.1.1.2 ++ [b]),[],p.1.2.2)) Primrec.snd
        (ca.comp (Primrec.fst.comp Primrec.fst) Primrec.snd) ?_
      have st : Primrec (fun p : (S × V) × ℕ => p.1.1) := Primrec.fst.comp Primrec.fst
      exact Primrec.sumInr.comp (Primrec.pair
        (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp st))
          (Primrec.list_concat.comp (Primrec.snd.comp (Primrec.fst.comp st)) Primrec.snd))
        (Primrec.pair (Primrec.const []) (Primrec.snd.comp (Primrec.snd.comp st))))
    let F := fun s : S => (f s.1).bind fun w =>
      Sum.casesOn (motive := fun _ => Part (V ⊕ S)) w
        (fun q => (g (q,s.2.1)).map (act s)) (fun v => Part.some (.inl (.inr v)))
    have cF : Partrec F := by
      refine Partrec.bind (cf.comp Computable.fst) ?_
      refine Partrec.sumCasesOn_left (f := fun p : S × V => p.2)
        (g := fun p q => (g (q,p.1.2.1)).map (act p.1))
        (h := fun _ b => Sum.inl (Sum.inr b)) Computable.snd ?_
        (Computable.sumInl.comp (Computable.sumInr.comp Computable.snd))
      have st : Computable (fun p : (S × V) × ℕ => p.1.1) := Computable.fst.comp Computable.fst
      exact (cg.comp (Computable.snd.pair (Computable.fst.comp (Computable.snd.comp st)))).map
        (ct.to_comp.comp (st.comp Computable.fst) Computable.snd)
    let step := fun p : ℕ × List ℕ => PFun.fix F ((p.1,[]),[],p.2)
    have cstep : Partrec step := cF.fix.comp
      ((Computable.fst.pair (Computable.const [])).pair ((Computable.const []).pair Computable.snd))
    refine ⟨step, cstep, ?_⟩
    intro o ho x hx
    have pick (q : ℕ) : ∃ b : ℕ, (∃ z, B q z) →
        B q b ∧ ∃ l : List ℕ, Sum.inr b ∈ g (q,l) ∧
          ∀ i : Fin l.length, ∃ t, Sum.inl t ∈ g (q,l.take i.val) ∧
            (∃ z, C t z) ∧ l.get i = o t := by
      by_cases h : ∃ z, B q z
      · obtain ⟨l,v,hv,hg',u⟩ := hg o ho q h
        exact ⟨v, fun _ => ⟨hv,l,hg',u⟩⟩
      · exact ⟨0,fun e => (h e).elim⟩
    choose b hb using pick
    obtain ⟨l,v,hv,final,queries⟩ := hf b (fun q h => (hb q h).1) x hx
    let valid := fun w : List ℕ => ∀ i : Fin w.length, ∃ t,
      Sum.inl t ∈ step (x,w.take i.val) ∧ (∃ z, C t z) ∧ w.get i = o t
    let reach := fun (m a : List ℕ) => ∃ w, valid w ∧
      ∀ rest, step (x,w ++ rest) = PFun.fix F ((x,m),a,rest)
    have extend (m a : List ℕ) (q t : ℕ) (h : reach m a)
        (h1 : Sum.inl q ∈ f (x,m)) (h2 : Sum.inl t ∈ g (q,a)) (dom : ∃ z, C t z) :
        reach m (a ++ [o t]) := by
      obtain ⟨w,hw,eq⟩ := h
      refine ⟨w ++ [o t], ?_, ?_⟩
      · intro i
        by_cases hi : i.val < w.length
        · obtain ⟨u,hu,du,eu⟩ := hw ⟨i.val,hi⟩
          exact ⟨u,by rw [List.take_append_of_le_length hi.le]; exact hu, du,
            by rw [List.get_eq_getElem, List.getElem_append_left hi]; exact eu⟩
        · have ei : i.val = w.length := by have := i.isLt; simp at this; omega
          refine ⟨t, ?_, dom, by simp [List.get_eq_getElem, ei]⟩
          rw [ei, List.take_append_length, show step (x,w) = _ from by simpa using eq []]
          apply PFun.fix_stop
          simp [F,Part.eq_some_iff.mpr h1, Part.eq_some_iff.mpr h2,act,ask]
      · intro rest
        rw [List.append_assoc,eq]
        apply PFun.fix_fwd_eq
        simp [F,Part.eq_some_iff.mpr h1, Part.eq_some_iff.mpr h2,act,ask]
    have outer (i : ℕ) (hi : i ≤ l.length) : reach (l.take i) [] := by
      induction i with
      | zero => exact ⟨[],by simp [valid],fun rest => rfl⟩
      | succ i ih =>
        have il : i < l.length := hi
        obtain ⟨q,hq,dq,eq⟩ := queries ⟨i,il⟩
        obtain ⟨z,hz,hqs⟩ := (hb q dq).2
        have inner (j : ℕ) (hj : j ≤ z.length) : reach (l.take i) (z.take j) := by
          induction j with
          | zero => simpa using ih il.le
          | succ j ij =>
            have jl : j < z.length := hj
            obtain ⟨t,ht,dt,et⟩ := hqs ⟨j,jl⟩
            rw [List.take_succ_eq_append_getElem jl, show z[j] = o t from et]
            exact extend _ _ q t (ij jl.le) hq ht dt
        obtain ⟨w,hw,ew⟩ : reach (l.take i) z := by simpa using inner z.length le_rfl
        rw [List.take_succ_eq_append_getElem il, show l[i] = b q from eq]
        refine ⟨w,hw,fun rest => (ew rest).trans ?_⟩
        apply PFun.fix_fwd_eq
        change Sum.inl q ∈ f (x,l.take i) at hq
        simp [F, Part.eq_some_iff.mpr hq, Part.eq_some_iff.mpr hz, act]
    obtain ⟨w,hw,ew⟩ : reach l [] := by simpa using outer l.length le_rfl
    refine ⟨w,v,hv,?_,hw⟩
    have e := ew []
    rw [List.append_nil] at e
    rw [e]
    apply PFun.fix_stop
    simp [F,Part.eq_some_iff.mpr final]
  have tag (A B : ℕ → ℕ → Prop) (e : ℕ → ℕ) (pe : Primrec e)
      (eq : ∀ x v, B (e x) v ↔ A x v) : Red A B := by
    let step := fun p : ℕ × List ℕ =>
      List.casesOn (motive := fun _ => ℕ ⊕ ℕ) p.2 (Sum.inl (e p.1)) (fun v _ => Sum.inr v)
    have c : Primrec step := by
      exact Primrec.list_casesOn (h := fun _ p => Sum.inr p.1)
        Primrec.snd (Primrec.sumInl.comp (pe.comp Primrec.fst))
        (Primrec.sumInr.comp (Primrec.fst.comp Primrec.snd))
    refine ⟨fun p => Part.some (step p), c.to_comp.partrec, ?_⟩
    intro o ho x hx
    have dom : ∃ v, B (e x) v := by simpa only [eq] using hx
    refine ⟨[o (e x)], o (e x), (eq x _).mp (ho _ dom), Part.mem_some _, ?_⟩
    intro i
    refine ⟨e x, ?_, dom, ?_⟩ <;> simp [step]
  have L (A B) : Red A (Join A B) := by
    apply tag _ _ (fun x => 2*x) Primrec.nat_double
    intro x v
    simp [Join]
  have R' (A B) : Red B (Join A B) := by
    apply tag _ _ (fun x => 2*x+1) Primrec.nat_double_succ
    intro x v
    have h : (2*x+1) / 2 = x := by omega
    simp [Join,h]
  have join (A B C) (ac : Red A C) (bc : Red B C) : Red (Join A B) C := by
    obtain ⟨a,ca,ha⟩ := ac
    obtain ⟨b,cb,hb⟩ := bc
    let idx := fun p : ℕ × List ℕ => (p.1 / 2,p.2)
    let test := fun p : ℕ × List ℕ => decide (p.1 % 2 = 0)
    have ci : Computable idx := ((Primrec.nat_div.comp Primrec.fst
      (Primrec.const 2)).pair Primrec.snd).to_comp
    have ct : Computable test := (Primrec.eq.comp (Primrec.nat_mod.comp
      Primrec.fst (Primrec.const 2)) (Primrec.const 0)).decide.to_comp
    refine ⟨_, Partrec.cond ct (ca.comp ci) (cb.comp ci), ?_⟩
    intro o ho x hx
    by_cases h : x % 2 = 0
    · simp [Join,h] at hx
      simpa [Join,idx,test,h] using ha o ho (x/2) hx
    · simp [Join,h] at hx
      simpa [Join,idx,test,h] using hb o ho (x/2) hx
  have jp := join _ _ _ hp tp
  exact ⟨⟨comp _ _ _ dj jp,pd⟩, ⟨comp _ _ _ pd dj,jp⟩,
    ⟨join _ _ _ (L H R) (comp _ _ _ tr (R' H R)),
     join _ _ _ (L H T) (comp _ _ _ rt (R' H T))⟩⟩
