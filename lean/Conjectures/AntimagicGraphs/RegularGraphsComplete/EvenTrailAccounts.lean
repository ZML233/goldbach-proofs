import Conjectures.AntimagicGraphs.RegularGraphsComplete.EvenTrailGroups
import Conjectures.AntimagicGraphs.RegularGraphsComplete.EvenAdjFinish

namespace AntimagicResearch.RegularEven
open SimpleGraph Set RegularOdd

variable {V : Type*} [DecidableEq V] {H : SimpleGraph V}


theorem option_of_small (E : List ℕ) (h : E.length≤1) :
    ∃ e : Option ℕ, e.toList=E ∧ amount e=E.sum := by
  cases E with
  | nil => exact ⟨none,rfl,rfl⟩
  | cons a E =>
    cases E with
    | nil => exact ⟨some a,rfl,by simp [amount]⟩
    | cons b E => simp at h

theorem far_trail_account (U : Set V) (z : V) (hz : z∈U)
    (Q : List (Trail H)) (Bad : Trail H → Prop) [DecidablePred Bad]
    (B b k : ℕ) (f : Sym2 V→ℕ) (notLinked badZ : Prop)
    (hN : Q.Nodup) (hND : (bag H Q).Nodup)
    (hEnd : ∀ t∈Q, ∀u∈Q, t.End H z → u.End H z → t=u)
    (hf : Set.MapsTo f (trailSet Q) (Icc (B+1) (B+b)))
    (hgood : ∀t∈Q, EvenWalkGood U t.p f ((B+1)+(B+b)) (if Bad t then 1 else 0) ∧
      (Bad t → wrapSum t f ≤ (B+1)+(B+b)+1))
    (hBad : ∀t∈Q,Bad t → t.first=t.last ∧ t.first∈U)
    (hcompat : ∀t∈Q,z∈t.p.support → (Bad t ↔ badZ))
    (hdegree : badZ → (vertexTrailEdges z Q).toFinset.card=2*k)
    (hstart : ∀t∈Q,t.first=z → t.last=z → ¬Bad t →
      (vertexTrailEdges z Q).toFinset.card<2*k ∨ notLinked) :
    FarAccount B b k (vertexTrailEdges z Q).toFinset.card
      (∑ e∈(vertexTrailEdges z Q).toFinset,f e) notLinked badZ := by
  classical
  let P := (ps z Q).map (fun p => f p.1+f p.2)
  let E := (es z Q).map f
  let d := (vertexTrailEdges z Q).toFinset.card
  let w := ∑ e∈(vertexTrailEdges z Q).toFinset,f e
  have hC : (B+1)+(B+b)=pairBudget B b := by unfold pairBudget; omega
  obtain ⟨hD,hW⟩ : d=2*P.length+E.length ∧ w=P.sum+E.sum := even_grouped_sums z Q f hND
  have hE : ∀ x∈E, B+1≤x ∧ x≤B+b := ends_in_window z Q f hf
  have hOrdinary (hBz : ¬badZ) (hL : E.length≤1) : FarAccount B b k d w notLinked badZ := by
    obtain ⟨e,he,hv⟩ := option_of_small E hL
    have hP : P.sum≤P.length*pairBudget B b := by
      have h := (pairs_in_window (slack:=0) U z Q f Bad (fun t ht => (hgood t ht).1)
        (fun _ t ht hv => by simp [(hcompat t ht hv).not.mpr hBz])).1 hz
      simpa only [hC,Nat.add_zero] using h
    exact .ordinary P.length P.sum e (by rw [slots,he]; exact hD.symm)
      (by rw [hv]; exact hW) hP (by intro x hx; exact (hE x (he ▸ Option.mem_toList.mpr hx)).2)
  by_cases hZ : badZ
  · have hK := hdegree hZ
    have hP : P.sum≤P.length*(pairBudget B b+1) := by
      have h := (pairs_in_window (slack:=1) U z Q f Bad (fun t ht => (hgood t ht).1)
        (fun _ t ht hv => by simp [(hcompat t ht hv).mpr hZ])).1 hz
      simpa only [hC] using h
    rcases ends_description z Q hN hEnd with he|⟨t,ht,hz',hEndE⟩
    · have h0 : E=[] := by simp [E,he]
      rw [h0,List.length_nil,Nat.add_zero] at hD
      rw [h0,List.sum_nil,Nat.add_zero] at hW
      have hM : k=P.length := by omega
      exact .congested hZ (by change w≤k*(pairBudget B b+1); rw [hW,hM]; exact hP)
    · have hb := (hcompat t ht (endpoint_in_support hz')).mpr hZ
      have hEq := (hBad t ht hb).1
      have ⟨h₁,h₂⟩ : t.first=z ∧ t.last=z := by
        rcases hz' with h|h
        · exact ⟨h.symm,hEq.symm.trans h.symm⟩
        · exact ⟨hEq.trans h.symm,h.symm⟩
      have hL : E.length=2 := by
        simpa only [E,List.length_map,hEndE] using closing_count h₁ h₂
      have hS : E.sum=wrapSum t f := by simpa only [E,hEndE] using closing_sum h₁ h₂ f
      have hT := (hgood t ht).2 hb
      rw [hC] at hT
      have hM : k=P.length+1 := by omega
      refine .congested hZ ?_
      change w≤k*(pairBudget B b+1)
      rw [hM,Nat.add_mul,one_mul,hW,hS]
      omega
  · rcases ends_description z Q hN hEnd with he|⟨t,ht,hz',hEndE⟩
    · exact hOrdinary hZ (by simp [E,he])
    · by_cases hclose : t.first=t.last
      · have hb := (hcompat t ht (endpoint_in_support hz')).not.mpr hZ
        have ⟨h₁,h₂⟩ : t.first=z ∧ t.last=z := by
          rcases hz' with h|h
          · exact ⟨h.symm,hclose.symm.trans h.symm⟩
          · exact ⟨hclose.trans h.symm,h.symm⟩
        have hL : E.length=2 := by
          simpa only [E,List.length_map,hEndE] using closing_count h₁ h₂
        have hP : P.sum≤P.length*pairBudget B b := by
          have h := (pairs_in_window (slack:=0) U z Q f Bad (fun t ht => (hgood t ht).1)
            (fun _ t ht hv => by simp [(hcompat t ht hv).not.mpr hZ])).1 hz
          simpa only [hC,Nat.add_zero] using h
        have hT := pair_weight_le E (B+b) (fun x hx => (hE x hx).2)
        rw [hL] at hT
        exact .exceptional P.length P.sum E.sum (by omega) hW hP hT (hstart t ht h₁ h₂ hb)
      · exact hOrdinary hZ (by simpa only [E,List.length_map,hEndE,endEdges] using (
          open_endAt_short z t.p hclose))

theorem near_trail_account (U : Set V) (z : V) (hz : z∉U)
    (Q : List (Trail H)) (Bad : Trail H → Prop) [DecidablePred Bad]
    (B b k : ℕ) (f : Sym2 V→ℕ)
    (hN : Q.Nodup) (hND : (bag H Q).Nodup)
    (hEnd : ∀ t∈Q, ∀u∈Q, t.End H z → u.End H z → t=u)
    (hf : Set.MapsTo f (trailSet Q) (Icc (B+1) (B+b)))
    (hgood : ∀t∈Q, EvenWalkGood U t.p f ((B+1)+(B+b)) (if Bad t then 1 else 0))
    (hBad : ∀t∈Q,Bad t → t.first=t.last ∧ t.first∈U)
    (hstart : ∀t∈Q,t.first=z → t.last=z → ¬Bad t →
      (vertexTrailEdges z Q).toFinset.card<2*k) :
    NearAccount B b k (vertexTrailEdges z Q).toFinset.card
      (∑ e∈(vertexTrailEdges z Q).toFinset,f e) := by
  classical
  let P := (ps z Q).map (fun p => f p.1+f p.2)
  let E := (es z Q).map f
  let d := (vertexTrailEdges z Q).toFinset.card
  let w := ∑ e∈(vertexTrailEdges z Q).toFinset,f e
  have hC : (B+1)+(B+b)=pairBudget B b := by unfold pairBudget; omega
  obtain ⟨hD,hW⟩ : d=2*P.length+E.length ∧ w=P.sum+E.sum := even_grouped_sums z Q f hND
  have hE : ∀ x∈E, B+1≤x ∧ x≤B+b := ends_in_window z Q f hf
  have hP : P.length*pairBudget B b≤P.sum := by
    have h := (pairs_in_window (slack:=1) U z Q f Bad hgood
      (fun hu _ _ _ => (hz hu).elim)).2 hz
    simpa only [hC] using h
  have hOrdinary (hL : E.length≤1) : NearAccount B b k d w := by
    obtain ⟨e,he,hv⟩ := option_of_small E hL
    exact .ordinary P.length P.sum e (by rw [slots,he]; exact hD.symm)
      (by rw [hv]; exact hW) hP (by intro x hx; exact (hE x (he ▸ Option.mem_toList.mpr hx)).1)
  rcases ends_description z Q hN hEnd with he|⟨t,ht,hz',hEndE⟩
  · exact hOrdinary (by simp [E,he])
  · by_cases hclose : t.first=t.last
    · have ⟨h₁,h₂⟩ : t.first=z ∧ t.last=z := by
        rcases hz' with h|h
        · exact ⟨h.symm,hclose.symm.trans h.symm⟩
        · exact ⟨hclose.trans h.symm,h.symm⟩
      have hb : ¬Bad t := fun h => hz (h₁ ▸ (hBad t ht h).2)
      have hL : E.length=2 := by
        simpa only [E,List.length_map,hEndE] using closing_count h₁ h₂
      have hT := pair_weight_ge E (B+1) (fun x hx => (hE x hx).1)
      rw [hL] at hT
      exact .exceptional P.length P.sum E.sum (by omega) hW hP (by omega)
        (hstart t ht h₁ h₂ hb)
    · exact hOrdinary (by simpa only [E,List.length_map,hEndE,endEdges] using (
        open_endAt_short z t.p hclose))

end AntimagicResearch.RegularEven
