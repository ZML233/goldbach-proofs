import Mathlib

/- Identify every interior state with its remaining word and return entry. -/

section
namespace RS
def sub {n : ℕ} (Y : Fin n → List Bool) (dest : Fin n → Fin n) (p : List Bool × Fin n) : Prop :=
        p.1 ≠ [] ∧ ∃ (i : Fin n) (a : List Bool), a ≠ [] ∧ Y i = a ++ p.1 ∧ dest i = p.2
def fits {n : ℕ} (k : ℕ) (Y : Fin n → List Bool) (dest : Fin n → Fin n) : Prop :=
∃ (entry : Fin n → Fin k) (D : Fin k → Bool → Fin k) (W : Fin k → Bool → Bool),
        Function.Injective entry ∧ ∀ (i : Fin n) (x : ℕ → Bool),
          ∃ z : ℕ → Fin k, z 0 = entry i ∧ z (Y i).length = entry (dest i) ∧
            (∀ t, t < (Y i).length → z (t+1) = D (z t) (x t) ∧
              (Y i)[t]? = some (W (z t) (x t))) ∧
            (∀ t, 0 < t → t < (Y i).length → ∀ j, z t ≠ entry j)
end RS
end

section
namespace RS
theorem upper {n k : ℕ} (Y : Fin n → List Bool) (dest : Fin n → Fin n)
    (h : ∀ i, Y i ≠ []) (hn : n ≤ k)
    (code : {p : List Bool × Fin n // sub Y dest p} → Fin (k-n))
    (hc : Function.Injective code) : fits k Y dest := by
  classical
  let ent : Fin n → Fin k := fun i => ⟨i.val,by omega⟩
  let enc : List Bool × Fin n → Fin k := fun p =>
    if u : sub Y dest p then ⟨n + (code ⟨p,u⟩).val, by have := (code ⟨p,u⟩).isLt;omega⟩
    else ent p.2
  have ee (p : List Bool × Fin n) (u : sub Y dest p) :
      (enc p).val = n + (code ⟨p,u⟩).val := by simp [enc,u]
  have inj : Function.Injective ent := fun _ _ e => Fin.ext (congrArg (@Fin.val k) e)
  let rem := fun (i : Fin n) (t : ℕ) => ((Y i).drop t, dest i)
  let z := fun (i : Fin n) (t : ℕ) => if t=0 then ent i else enc (rem i t)
  have interior (i : Fin n) (t : ℕ) (a : 0<t) (b : t < (Y i).length) :
      sub Y dest (rem i t) := by
    refine ⟨fun e => ?_, i,(Y i).take t,fun e => ?_,(List.take_append_drop t (Y i)).symm,rfl⟩
    · have := congrArg List.length e
      simp [rem] at this
      omega
    · have := congrArg List.length e
      simp only [List.length_take,List.length_nil] at this
      omega
  have ne (i : Fin n) (t : ℕ) (a : 0<t) (b : t < (Y i).length) (j : Fin n) :
      z i t ≠ ent j := by
    intro e
    rw [show z i t = enc (rem i t) by simp [z,a.ne']] at e
    have u := congrArg Fin.val e
    rw [ee _ (interior i t a b)] at u
    change _ = j.val at u
    omega
  have uniq (i j : Fin n) (t s : ℕ) (a : t < (Y i).length) (b : s < (Y j).length)
      (e : z i t = z j s) : rem i t = rem j s := by
    by_cases u : t = 0
    · subst t
      change ent i = _ at e
      by_cases v : s = 0
      · subst s
        rw [inj e]
      exact (ne j s (by omega) b i e.symm).elim
    by_cases v : s = 0
    · subst s
      exact (ne i t (by omega) a j e).elim
    have w := congrArg Fin.val e
    simp only [z,ite_eq_right u,ite_eq_right v,ee _ (interior i t (by omega) a),
      ee _ (interior j s (by omega) b), Nat.add_right_inj] at w
    exact congrArg Subtype.val (hc (Fin.ext w))
  let dec := fun s : Fin k => if u : ∃ i t, t < (Y i).length ∧ z i t = s then
      some (rem u.choose u.choose_spec.choose) else none
  have ed (i : Fin n) (t : ℕ) (a : t < (Y i).length) : dec (z i t) = some (rem i t) := by
    have u : ∃ j s, s < (Y j).length ∧ z j s = z i t := ⟨i,t,a,rfl⟩
    dsimp only [dec]
    rw [dite_eq_left u,uniq _ _ _ _ u.choose_spec.choose_spec.1 a u.choose_spec.choose_spec.2]
  refine ⟨ent,fun s _ => ((dec s).map fun p => enc (p.1.tail,p.2)).getD s,
    fun s _ => ((dec s).bind fun p => p.1.head?).getD false,
    inj,fun i _ => ⟨z i,rfl,?_,?_,ne i⟩⟩
  · have a := h i
    simp [z, rem, enc, sub,a]
  · intro t a
    simp only [ed i t a]
    constructor
    · simp [z,rem,List.tail_drop]
    · simp [rem,List.head?_drop,a]
end RS
end

section
namespace RS

theorem lower {n k : ℕ} (Y : Fin n → List Bool) (dest : Fin n → Fin n)
    (u : fits k Y dest) :
    n ≤ k ∧ (∃ code : {p : List Bool × Fin n // sub Y dest p} → Fin (k-n),
      Function.Injective code) := by
  classical
  obtain ⟨entry,D,W,he,h⟩ := u
  refine ⟨by simpa using Fintype.card_le_of_injective entry he,?_⟩
  let S := {p : List Bool × Fin n // sub Y dest p}
  choose z hz using fun i => h i (fun _ => false)
  choose i a ha using fun p : S => p.property.2
  let l := fun p : S => p.val.1.length
  let f := fun (p : S) (t : ℕ) => z (i p) ((a p).length + t)
  have hlen (p : S) : (Y (i p)).length = (a p).length + l p := by
    rw [(ha p).2.1,List.length_append]
  have hfin (p : S) : f p (l p) = entry p.val.2 := by
    dsimp only [f]
    rw [← hlen p,(hz _).2.1,(ha p).2.2]
  have hsep (p : S) (t : ℕ) (ht : t < l p) (j : Fin n) : f p t ≠ entry j := by
    have hpos := List.length_pos_iff.mpr (ha p).1
    exact (hz (i p)).2.2.2 _ (by omega) (by rw [hlen]; omega) j
  have hstep (p : S) (t : ℕ) (ht : t < l p) :
      f p (t+1) = D (f p t) false ∧ p.val.1[t]? = some (W (f p t) false) := by
    obtain ⟨hu,hv⟩ := (hz (i p)).2.2.1 ((a p).length+t) (by rw [hlen]; omega)
    rw [(ha p).2.1,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left] at hv
    exact ⟨hu,hv⟩
  let g := fun p : S => f p 0
  have det (p q : S) (hg : g p = g q) (t : ℕ) (hp : t ≤ l p) (hq : t ≤ l q) :
      f p t = f q t := by
    induction t with
    | zero => exact hg
    | succ t ih =>
      rw [(hstep p t hp).1,(hstep q t hq).1,ih (by omega) (by omega)]
  have le (p q : S) (hg : g p = g q) : l p ≤ l q := by
    by_contra! hl
    exact hsep p (l q) hl _ ((det p q hg _ hl.le le_rfl).trans (hfin q))
  have hinj : Function.Injective g := by
    intro p q hg
    have hl : l p = l q := le_antisymm (le p q hg) (le q p hg.symm)
    apply Subtype.ext
    apply Prod.ext
    · apply List.ext_getElem?'
      intro t ht
      change t < max (l p) (l q) at ht
      rw [(hstep p t (by omega)).2, (hstep q t (by omega)).2,
        det p q hg t (by omega) (by omega)]
    · apply he
      rw [← hfin,← hfin,det p q hg _ le_rfl hl.le,hl]
  let _ : Fintype S := Fintype.ofInjective g hinj
  let m : Fin n ⊕ S → Fin k := Sum.elim entry g
  have him : Function.Injective m := by
    rintro (i|p) (j|q) h0
    · exact congrArg Sum.inl (he h0)
    · exact (hsep q 0 (List.length_pos_iff.mpr q.property.1) i h0.symm).elim
    · exact (hsep p 0 (List.length_pos_iff.mpr p.property.1) j h0).elim
    · exact congrArg Sum.inr (hinj h0)
  have hcard : n + Fintype.card S ≤ k := by
    simpa using Fintype.card_le_of_injective m him
  have hk : Fintype.card S ≤ k-n := by omega
  refine ⟨fun p => Fin.castLE hk (Fintype.equivFin S p),?_⟩
  intro p q hpq
  have heq := congrArg Fin.val hpq
  exact (Fintype.equivFin S).injective (Fin.ext heq)

end RS
end

section
theorem Conjectures.Goldbach.TmRecurrentScanSuffixSharing : (by
  exact
    ∀ (n k : ℕ) (Y : Fin n → List Bool) (dest : Fin n → Fin n),
      (∀ i, Y i ≠ []) →
      let sub := fun (p : List Bool × Fin n) =>
        p.1 ≠ [] ∧ ∃ (i : Fin n) (a : List Bool), a ≠ [] ∧ Y i = a ++ p.1 ∧ dest i = p.2
      let fits := ∃ (entry : Fin n → Fin k) (D : Fin k → Bool → Fin k) (W : Fin k → Bool → Bool),
        Function.Injective entry ∧ ∀ (i : Fin n) (x : ℕ → Bool),
          ∃ z : ℕ → Fin k, z 0 = entry i ∧ z (Y i).length = entry (dest i) ∧
            (∀ t, t < (Y i).length → z (t+1) = D (z t) (x t) ∧
              (Y i)[t]? = some (W (z t) (x t))) ∧
            (∀ t, 0 < t → t < (Y i).length → ∀ j, z t ≠ entry j)
      (fits ↔ n ≤ k ∧ (∃ code : {p : List Bool × Fin n // sub p} → Fin (k-n), Function.Injective code))) := by
  intro n k Y dest h
  exact ⟨RS.lower Y dest, fun ⟨hn,c,hc⟩ => RS.upper Y dest h hn c hc⟩
end
