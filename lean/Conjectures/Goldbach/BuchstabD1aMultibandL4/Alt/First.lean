import Conjectures.Goldbach.BuchstabD1aMultibandL4.Alt.Fit

/- In the lower Rosser expansion, the second unmarked exponent has
   a cubic constraint. All later exponents are small by monotonicity.
   The first exponent is therefore the only one needing a separate placement. -/
noncomputable section
namespace L4Alt
open WangS1.Split ChenMass.Pack.Hybrid L2cAlt
variable {α : Type} {v : α → ℝ} {ms xs : List α} {x : α}
  {ν H : ℝ} {up : Bool}

theorem after_first (p : Profile false v xs (H - mass v ms))
    (hb : 25*H ≤ 13.987616 + mass v ms)
    (h₀ : Good v ms 0 H ν)
    (h₁ : ∀ b : α, v b ≤ 0.07001 → mass v ms + 2*v b ≤ H →
      Good v (ms ++ [b]) 0 H ν) :
    Good v (ms ++ xs) 0 H ν := by
  have hall (i : ℕ) (hi : i ≤ xs.length) :
      Good v (ms ++ xs.take i) 0 H ν := by
    induction i with
    | zero => simpa using h₀
    | succ i ih =>
      have hi' : i < xs.length := hi
      rw [List.take_succ_eq_append_getElem hi',← List.append_assoc]
      have hs := p.square i
      by_cases h : i = 0
      · subst i
        rw [List.take_zero,List.append_nil]
        apply h₁
        · rw [← term_eq (v:=v) hi']; exact p.cap 0
        rw [acc_zero,term_eq hi'] at hs; linarith
      have hcu := p.cube rfl (by omega)
      rw [acc_succ,acc_zero] at hcu
      have hc : 4 * term v xs i ≤ H - mass v ms := by
        linarith only [hcu,p.mono (show 0 ≤ i by omega),p.mono (show 1 ≤ i by omega)]
      apply (ih hi'.le).step
      · rw [mass_append,← term_eq (v:=v) hi']
        unfold acc at hs
        linarith
      rw [mass_append,← term_eq (v:=v) hi']
      unfold acc at hs
      linarith only [hs,hc,hb]
  simpa only [List.take_length] using hall xs.length le_rfl

theorem left_first (hν' : ν ≤ 1/2) (hl : 0.57 ≤ H) (hu : H ≤ 0.578)
    (hp : mass v ms ≤ ν - 0.000135)
    (p : Profile false v xs (H - mass v ms))
    (hb : 25*H ≤ 13.987616 + mass v ms) : Good v (ms ++ xs) 0 H ν := by
  apply after_first p hb
  · refine ⟨ms,[],[],[],by simp,?_,?_,?_,?_⟩ <;>
      (try simp only [mass_nil]) <;> linarith [le_max_left 0 (0.49997-ν)]
  intro b hc _
  refine ⟨ms,[],[],[b],by simp,?_,?_,?_,?_⟩ <;>
    (try simp only [mass_nil,mass_cons]) <;> linarith [le_max_left 0 (0.49997-ν)]

theorem first_small (hν : 0.333 ≤ ν)
    (hl : 0.57 ≤ H) (hu : H ≤ 0.578)
    (ha : v x ≤ 0.10802)
    (hp : mass v ms ≤ 0.33285)
    (hh : ν - 0.000135 < mass v (x::ms))
    (p : Profile false v xs (H - mass v (x::ms)))
    (hb : 25*H ≤ 13.987616 + mass v (x::ms)) :
    Good v ((x::ms) ++ xs) 0 H ν := by
  rw [mass_cons] at hh
  apply after_first p hb
  · refine ⟨ms,[],[x],[],?_,?_,?_,?_,?_⟩
    · simpa only [List.nil_append,List.append_nil,List.cons_append] using
        (List.perm_append_comm (l₁:=[x]) (l₂:=ms))
    all_goals (try simp only [mass_cons,mass_nil]);linarith [le_max_right 0 (0.49997-ν)]
  intro b hc hs
  rw [mass_cons] at hs
  by_cases h : mass v ms + v b ≤ ν - 0.000135
  · refine ⟨ms ++ [b],[],[x],[],?_,?_,?_,?_,?_⟩
    · simpa only [List.nil_append,List.append_nil,List.cons_append] using
        (List.perm_append_comm (l₁:=[x]) (l₂:=ms ++ [b]))
    all_goals (simp only [mass_append,mass_cons,mass_nil]);linarith [le_max_right 0 (0.49997-ν)]
  refine ⟨ms,[],[x,b],[],?_,?_,?_,?_,?_⟩
  · simpa only [List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using
      ((List.perm_append_comm (l₁:=[x]) (l₂:=ms)).append_right [b])
  all_goals (try simp only [mass_cons,mass_nil]);linarith [le_max_right 0 (0.49997-ν)]

theorem first_half (hν : 0.333 ≤ ν)
    (ha : H - 0.499835 ≤ v x/2) (hu : v x/2 ≤ 1.248617 - 2*H)
    (hp : mass v ms ≤ 0.33285) (hb : 2*v x + mass v ms ≤ H)
    (hh : ν - 0.000135 < mass v (x::ms))
    (p : Profile false v xs (H - mass v (x::ms))) :
    Good v ((x::ms) ++ xs) 0 H ν := by
  have hr := room_of_prefix p.square
  rw [mass_cons] at hr hh
  obtain ⟨q,w,hw,hq,hc⟩ := Room.pack (A:=ν - 0.000135 - mass v ms)
    (B:=H + 0.000135 - ν - v x) (hr.mono (by linarith)) (by linarith) (by linarith)
  refine ⟨ms ++ q,w,[x],[],?_,?_,?_,?_,?_⟩
  · apply (List.perm_append_comm (l₁:=[x]) (l₂:=ms ++ xs)).trans
    simpa only [List.append_assoc,List.append_nil] using (hw.append_left ms).append_right [x]
  · rw [mass_append];linarith
  · rw [mass_cons,mass_nil];linarith [le_max_right 0 (0.49997-ν)]
  · rw [mass_cons,mass_nil];linarith
  · rw [mass_cons,mass_nil];linarith

theorem first_rule {w : Window} {q : Box} (hl : 0.57 ≤ H) (hu : H ≤ 0.578)
    (hp : ceilSum q ≤ 0.33285)
    (hb : 25 * H ≤ 13.987616 + low w + floorSum q)
    (ha : high w ≤ 0.10802 ∨
      (H - 0.499835 ≤ low w/2 ∧ high w/2 ≤ 1.248617 - 2*H ∧
        2*high w + ceilSum q ≤ H)) :
    Fit (w::q) H false := by
  intro α v marks hn ν hν hν' xs hr
  cases hn with
  | @cons x _ ms _ hx hm =>
    have h₁ : low w ≤ v x := hx.1
    have h₂ : v x ≤ high w := hx.2
    have hs : 25*H ≤ 13.987616 + mass v (x::ms) := by
      rw [mass_cons]
      linarith only [hb,h₁,(Near.bounds hm).1]
    have hc := (Near.bounds hm).2.trans hp
    rcases le_or_gt (mass v (x::ms)) (ν - 0.000135) with h|h
    · exact left_first hν' hl hu h hr hs
    rcases ha with ha|⟨ha,hb,hd⟩
    · exact first_small hν hl hu (h₂.trans ha) hc h hr hs
    exact first_half hν (by linarith only [ha,h₁]) (by linarith only [hb,h₂]) hc
      (by linarith only [hd,h₂,(Near.bounds hm).2]) h hr

end L4Alt
end
