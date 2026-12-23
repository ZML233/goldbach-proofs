import Mathlib

theorem Conjectures.CenterManuscripts.FieldClassRepresentatives : (by
  classical
  exact ∀ c : ℕ × ℕ → Bool, Computable c → ∃ f : ℕ →. List ℕ, Partrec f ∧ ∀ (T : Type) [Finite T] (e : ℕ → T), Function.Surjective e → (∀ i j, (c (i,j) = true ↔ e i = e j)) → ∃ v ∈ f (Nat.card T), (v.map e).Nodup ∧ ∀ t, t ∈ v.map e) := by
  classical
  intro c hc
  have all_comp {A : Type} [Primcodable A] (p : A × ℕ → Bool) (b : A → ℕ)
      (hp : Computable p) (hb : Computable b) :
      Computable (fun a => (List.range (b a)).all (fun j => p (a,j))) := by
    have h : Computable₂ (fun (a : A) (s : ℕ × Bool) => cond s.2 (p (a,s.1)) false) :=
      (Computable.cond (Computable.snd.comp Computable.snd)
        (hp.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))
        (Computable.const false)).to₂
    apply (Computable.nat_rec hb (Computable.const true) h).of_eq
    intro a
    induction b a with
    | zero => simp
    | succ n ih =>
      simp only [List.range_succ,List.all_append,List.all_cons,List.all_nil, Bool.and_true]
      rw [ih]
      cases (List.range n).all (fun j => p (a,j)) <;> simp
  let pred := fun v : List ℕ => (List.range v.length).all fun i =>
    (List.range v.length).all fun j =>
      cond (c (v.getD i 0,v.getD j 0)) (decide (i = j)) true
  have ceq : Computable₂ (fun i j : ℕ => decide (i = j)) := Primrec.eq.decide.to_comp
  have cp : Computable pred := by
    apply all_comp (fun s : List ℕ × ℕ => (List.range s.1.length).all fun j =>
      cond (c (s.1.getD s.2 0,s.1.getD j 0)) (decide (s.2 = j)) true)
      List.length _ Computable.list_length
    apply all_comp (fun s : (List ℕ × ℕ) × ℕ =>
      cond (c (s.1.1.getD s.1.2 0,s.1.1.getD s.2 0)) (decide (s.1.2 = s.2)) true)
      (fun s => s.1.length) _ (Computable.list_length.comp Computable.fst)
    have get := (Primrec.list_getD (0:ℕ)).to_comp
    exact Computable.cond (hc.comp ((get.comp (Computable.fst.comp Computable.fst)
      (Computable.snd.comp Computable.fst)).pair (get.comp (Computable.fst.comp Computable.fst)
      Computable.snd))) (ceq.comp (Computable.snd.comp Computable.fst) Computable.snd)
      (Computable.const true)
  let dec := Denumerable.ofNat (List ℕ)
  let test := fun n k : ℕ => cond (decide ((dec k).length = n)) (pred (dec k)) false
  have ct : Computable₂ test := by
    have d : Computable (fun s : ℕ × ℕ => dec s.2) :=
      (Computable.ofNat (List ℕ)).comp Computable.snd
    exact (Computable.cond (ceq.comp (Computable.list_length.comp d) Computable.fst)
      (cp.comp d) (Computable.const false)).to₂
  refine ⟨fun n => Part.map dec (Nat.rfind (test n)), ?_, ?_⟩
  · exact (Partrec.rfind ct.partrec₂).map
      (((Computable.ofNat (List ℕ)).comp Computable.snd).to₂)
  intro T _ e sur h
  let _ := Fintype.ofFinite T
  have spec (v : List ℕ) : pred v = true ↔ (v.map e).Nodup := by
    have aux (u v i j : ℕ) : (cond (c (u,v)) (decide (i = j)) true = true) ↔
        (e u = e v → i = j) := by
      by_cases q : e u = e v
      · simp [(h u v).mpr q,q]
      · have q' : c (u,v) = false := Bool.eq_false_iff.mpr (mt (h u v).mp q)
        simp [q',q]
    simp only [pred,List.all_eq_true,List.mem_range,aux,List.nodup_iff_injective_getElem]
    constructor
    · intro ha i j hij
      have hi : i.val < v.length := by simpa using i.isLt
      have hj : j.val < v.length := by simpa using j.isLt
      apply Fin.ext
      apply ha i.val hi j.val hj
      simpa [List.getD, List.getElem?_eq_getElem,hi,hj] using hij
    · intro ha i hi j hj eq
      let a : Fin (v.map e).length := ⟨i,by simpa using hi⟩
      let b : Fin (v.map e).length := ⟨j,by simpa using hj⟩
      have g : (v.map e)[a.val] = (v.map e)[b.val] := by
        simpa [a,b,List.getD,List.getElem?_eq_getElem,hi,hj] using eq
      exact congrArg Fin.val (ha g)
  choose g hg using sur
  let w := (Finset.univ : Finset T).toList.map g
  have ew : w.map e = (Finset.univ : Finset T).toList := by
    simp [w,List.map_map,Function.comp_def,hg]
  have good : test (Nat.card T) (Encodable.encode w) = true := by
    have le : w.length = Nat.card T := by simp [w,Nat.card_eq_fintype_card]
    have nd := (spec w).mpr (by rw [ew];exact Finset.nodup_toList _)
    simp [test,dec,Denumerable.ofNat_encode,le,nd]
  obtain ⟨k,hk,_⟩ := Nat.rfind_min' good
  refine ⟨dec k,by obtain ⟨d,hd⟩ := hk; exact ⟨d,congrArg dec hd⟩,?_⟩
  have ok : test (Nat.card T) k = true := (Part.mem_some_iff.mp (Nat.rfind_spec hk)).symm
  by_cases hn : (dec k).length = Nat.card T
  · have nd := (spec (dec k)).mp (by simpa [test,hn] using ok)
    refine ⟨nd,fun t => ?_⟩
    have he := Finset.eq_univ_of_card ((dec k).map e).toFinset (by
      rw [List.toFinset_card_of_nodup nd,List.length_map,hn,Nat.card_eq_fintype_card])
    exact List.mem_toFinset.mp (he.symm ▸ Finset.mem_univ t)
  · have no : decide ((dec k).length = Nat.card T) = false := decide_eq_false hn
    simp only [test,no,Bool.cond_false,Bool.false_eq_true] at ok
