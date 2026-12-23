import Conjectures.TwinPrimes.OddtwinDoubleCuspCell.PortalFreeze

/- Finite subdivision is chosen separately for every characteristic. -/
open scoped Classical Polynomial
noncomputable section
namespace FruitG1.Cartier
variable {F : Type} [Field F] [Fintype F]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 7000 in
def Far (F : Type) [Field F] [Fintype F] : Prop :=
  ∀ {a b l e c d : ℝ}, 1/3 ≤ l → l < e → 2*e < l+a → a < b → b ≤ 19/40 →
    3 < 5*a+2*l → c ∈ Set.Icc (0:ℝ) 1 → d ∈ Set.Icc (0:ℝ) 1 → form F a b l e c d

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 7000 in
def Close (F : Type) [Field F] [Fintype F] (p : ℝ) : Prop :=
  ∀ {a b l e c d : ℝ}, 1/3 ≤ l → l ≤ a → l < e → a < b → b ≤ 19/40 → e ≤ 19/40 →
    p * max b e < 1+(p-2)*l → c ∈ Set.Icc (0:ℝ) 1 → d ∈ Set.Icc (0:ℝ) 1 → form F a b l e c d

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 7000 in
def margin (a l : ℝ) : Prop := 3 < 5*a+2*l ∨ 3 < 5*l+2*a

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 7000 in
theorem margin.mono {a l a' l' : ℝ} (h : margin a l) (ha : a ≤ a') (hl : l ≤ l') :
    margin a' l' := by
  rcases h with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 7000 in
theorem ordered {p : ℝ} (hp : 0 < p) (hf : Far F) (hw : Close F p)
    {a b l e c d : ℝ} (hl : 1/3 ≤ l) (hla : l ≤ a) (hab : a < b) (hle : l < e)
    (hb : b ≤ 19/40) (he : e ≤ 19/40) (hm : margin a l)
    (hva : 60*p*(b-a) < 1) (hue : 60*p*(e-l) < 1)
    (hc : c ∈ Set.Icc (0:ℝ) 1) (hd : d ∈ Set.Icc (0:ℝ) 1) : form F a b l e c d := by
  by_cases hgap : 2*e < l+a
  · exact hf hl hle hgap hab hb (by rcases hm with h|h <;> linarith) hc hd
  have hspan : max b e - l ≤ (b-a)+2*(e-l) := by
    rw [sub_le_iff_le_add, max_le_iff]
    constructor <;> linarith
  apply hw hl hla hle hab hb he _ hc hd
  linarith only [mul_le_mul_of_nonneg_left hspan hp.le,hva,hue,hle,he]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 7000 in
theorem refine_rect {p : ℝ} (hp : 0 < p) (hf : Far F) (hw : Close F p)
    (N : ℕ) {a b l e c d : ℝ} (ha : 1/3 ≤ a) (hl : 1/3 ≤ l) (hab : a < b) (hle : l < e)
    (hb : b ≤ 19/40) (he : e ≤ 19/40) (hm : margin a l)
    (hva : 60*p*(b-a) < 2^N) (hue : 60*p*(e-l) < 2^N)
    (hc : c ∈ Set.Icc (0:ℝ) 1) (hd : d ∈ Set.Icc (0:ℝ) 1) : form F a b l e c d := by
  induction N generalizing a b l e with
  | zero =>
    rw [pow_zero] at hva hue
    rcases le_total l a with h | h
    · exact ordered hp hf hw hl h hab hle hb he hm hva hue hc hd
    · exact flip (ordered hp hf hw ha h hle hab he hb (Or.symm hm) hue hva hd hc)
  | succ N ih =>
    rw [pow_succ] at hva hue
    let x := (a+b)/2
    let y := (l+e)/2
    have hax : a < x := by dsimp only [x]; linarith
    have hxb : x < b := by dsimp only [x]; linarith
    have hly : l < y := by dsimp only [y]; linarith
    have hye : y < e := by dsimp only [y]; linarith
    have vx : 60*p*(x-a) < 2^N := by dsimp only [x]; linarith only [hva]
    have vy : 60*p*(b-x) < 2^N := by dsimp only [x]; linarith only [hva]
    have ux : 60*p*(y-l) < 2^N := by dsimp only [y]; linarith only [hue]
    have uy : 60*p*(e-y) < 2^N := by dsimp only [y]; linarith only [hue]
    have h₁ := ha.trans hax.le
    have h₂ := hl.trans hly.le
    have h₃ := hxb.le.trans hb
    have h₄ := hye.le.trans he
    exact append_left hax.le hxb.le
      (append_right hly.le hye.le
        (ih ha hl hax hly h₃ h₄ hm vx ux)
        (ih ha h₂ hax hye h₃ he (hm.mono le_rfl hly.le) vx uy))
      (append_right hly.le hye.le
        (ih h₁ hl hxb hly hb h₄ (hm.mono hax.le le_rfl) vy ux)
        (ih h₁ h₂ hxb hye hb he (hm.mono hax.le hly.le) vy uy))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 7000 in
theorem cover {p : ℝ} (hp : 0 < p) (hf : Far F) (hw : Close F p)
    {a b l e c d : ℝ} (ha : 1/3 ≤ a) (hl : 1/3 ≤ l) (hab : a < b) (hle : l < e)
    (hb : b ≤ 19/40) (he : e ≤ 19/40) (hm : 3 < 5*a+2*l)
    (hc : c ∈ Set.Icc (0:ℝ) 1) (hd : d ∈ Set.Icc (0:ℝ) 1) : form F a b l e c d := by
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (60*p) (show (1:ℝ) < 2 by norm_num)
  exact refine_rect hp hf hw N ha hl hab hle hb he (Or.inl hm)
    ((mul_le_of_le_one_right (by positivity) (by linarith)).trans_lt hN)
    ((mul_le_of_le_one_right (by positivity) (by linarith)).trans_lt hN) hc hd


end FruitG1.Cartier
end
