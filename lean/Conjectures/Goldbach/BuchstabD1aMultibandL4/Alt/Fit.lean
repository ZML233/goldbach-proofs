import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Geometry

/- The fixed third group can supply the entire excess over the two
   ordinary capacities. If its mass exceeds the available right capacity,
   move every mark to the first group and use the third group for the tail. -/
noncomputable section
namespace L4Alt
open WangS1.Split ChenMass.Pack.Hybrid L2cAlt
variable {α : Type} {v : α → ℝ} {ms xs : List α} {l j : Box}
  {ν H : ℝ} {up : Bool}

structure Profile (up : Bool) (v : α → ℝ) (xs : List α) (g : ℝ) : Prop where
  cap : ∀ i, term v xs i ≤ 0.07001
  square : ∀ i, acc v xs i + 2 * term v xs i ≤ g
  mono : Antitone (term v xs)
  cube : up = false → 1 < xs.length → acc v xs 1 + 3 * term v xs 1 ≤ g

def Fit (l : Box) (H : ℝ) (up : Bool) : Prop :=
  ∀ {α : Type} (v : α → ℝ) (marks : List α), Near v marks l →
    ∀ ν : ℝ, 0.333 ≤ ν → ν ≤ 1/2 → ∀ xs : List α,
      Profile up v xs (H - mass v marks) → Good v (marks ++ xs) 0 H ν

theorem Fit.inner (h : Fit j H up) (hi : Inside l j) : Fit l H up :=
  fun v ms hn => h v ms (hn.outer hi)

structure Permit (l : Box) (θ : ℝ) (up mix : Bool) : Prop where
  pure : mix = false
  base : 0.57 ≤ θ + 0.00007
  top : θ + 0.00007 ≤ 0.58249
  fit : Fit l (θ + 0.00007) up

theorem Permit.inner {θ : ℝ} {mix : Bool} (h : Permit j θ up mix) (hi : Inside l j) :
    Permit l θ up mix := ⟨h.pure,h.base,h.top,Fit.inner h.fit hi⟩

structure Slice (l : Box) (g : ℝ) (up mix : Bool) : Prop where
  adm : Admissible l
  fine : Fine l
  pos : 0 < g
  cap : g ≤ 0.56
  lower : up = false → 0.14 ≤ g
  lowPos : 0 < 0.49478 - center l
  single : l.length = 1 → up = true
  mode : Permit l (g + center l) up mix

theorem Fit.perm (h : Fit j H up) (hp : l.Perm j) : Fit l H up := by
  intro α v marks hn ν hν hν' xs hr
  obtain ⟨ys,hy,h'⟩ := hn.permute hp
  have he : mass v marks = mass v ys := (hy.map v).sum_eq
  rw [he] at hr
  obtain ⟨a,b,c,d,he',hh⟩ := h v ys h' ν hν hν' xs hr
  exact ⟨a,b,c,d,(hy.append_right _).trans he',hh⟩

theorem finish (h : Good v xs 0 H ν) (hl : 0.57 ≤ H) (hu : H ≤ 0.58249)
    (hm : mass v xs ≤ H) : WangS3.Geometry.Flexible v xs 0 ν := by
  obtain ⟨q,w,t,u,hp,hq,hc,hg,hr⟩ := h
  have he : mass v xs = mass v (q ++ (w ++ (t ++ u))) := (hp.map v).sum_eq
  simp only [mass_append] at he
  refine ⟨q,w,t,u,hp,by linarith only [hq],?_,Or.inr ⟨?_,?_,?_⟩⟩
  · convert hc using 3; norm_num
  · linarith
  · linarith
  · linarith

theorem locked (hν : 0.333 ≤ ν) (hν' : ν ≤ 1/2)
    (hl : 0.57 ≤ H) (hx : H - 0.499835 ≤ mass v ms)
    (hu : mass v ms ≤ 1.248617 - 2*H) {ys : List α}
    (hp : mass v ys ≤ 0.33285) (_hb : 2*mass v ms + mass v ys ≤ H)
    (hr : Room v (H - mass v (ms ++ ys)) xs) :
    Good v (ms ++ ys ++ xs) 0 H ν := by
  rw [mass_append] at hr
  by_cases h : ν + mass v ms ≤ H + 0.000135
  · obtain ⟨q,w,hw,hq,hc⟩ := Room.pack (A:=ν - 0.000135 - mass v ys)
      (B:=H + 0.000135 - ν - mass v ms) (hr.mono (by linarith)) (by linarith) (by linarith)
    refine ⟨ys ++ q,w,[],ms,?_,?_,?_,?_,?_⟩
    · rw [List.append_assoc ms ys xs]
      apply (List.perm_append_comm (l₁:=ms) (l₂:=ys ++ xs)).trans
      simpa only [List.append_assoc,List.nil_append] using ((hw.append_left ys).append_right ms)
    · rw [mass_append];linarith
    · rw [mass_nil];linarith [le_max_right 0 (0.49997-ν)]
    · rw [mass_nil];linarith
    · rw [mass_nil];linarith
  obtain ⟨q,w,hw,hq,hc⟩ := Room.pack (A:=ν - 0.000135 - (mass v ms + mass v ys))
    (B:=H + 0.000135 - ν) (hr.mono (by linarith)) (by linarith) (by linarith)
  refine ⟨ms ++ ys ++ q,[],[],w,?_,?_,?_,?_,?_⟩
  · simpa only [List.append_assoc,List.nil_append] using hw.append_left (ms ++ ys)
  · rw [mass_append,mass_append];linarith
  · rw [mass_nil];linarith [le_max_left 0 (0.49997-ν)]
  · rw [mass_nil];linarith
  · rw [mass_nil];linarith

theorem lock_rule {p q : Box} (hl : 0.57 ≤ H)
    (hx : H - 0.499835 ≤ floorSum p)
    (hu : ceilSum p ≤ 1.248617 - 2*H)
    (hp : ceilSum q ≤ 0.33285) (hb : 2 * ceilSum p + ceilSum q ≤ H) :
    Fit (p ++ q) H up := by
  intro α v marks hn ν hν hν' xs hr
  obtain ⟨ms,ys,rfl,h₁,h₂⟩ := hn.split
  exact locked hν hν' hl (hx.trans h₁.bounds.1) (h₁.bounds.2.trans hu)
    (h₂.bounds.2.trans hp) (by linarith only [hb,h₁.bounds.2,h₂.bounds.2])
    (room_of_prefix hr.square)

end L4Alt
end
