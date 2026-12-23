import Mathlib

theorem Conjectures.Bsd.ClosureRadcomGridLimitChain : (by
  classical
  exact
    (∀ {Face El Ob Arr : Type} [DecidableEq Face]
        (full : Ob → Set El) (app : Arr → El → El) (comp : Arr → Arr → Arr)
        (app_comp : ∀ (a b : Arr) (x : El), app (comp a b) x = app a (app b x))
        (rk : Ob → ℝ) (len : Set El → ℝ)
        (sub : Ob → Set El → Ob)
        (Compat : (Face → Prop) → (Face → El) → Prop)
        (compat_restrict : ∀ {dd ee : Face → Prop}, (∀ F, dd F → ee F) → ∀ x : Face → El, Compat ee x → Compat dd x)
        (sub_full : ∀ (Z : Ob) (U : Set El), U ⊆ full Z → full (sub Z U) = U)
        (sub_rk : ∀ (Z : Ob) (U : Set El), U ⊆ full Z → rk (sub Z U) = len U)
        (incl : Ob → Set El → Arr)
        (incl_mem : ∀ (Z : Ob) (U : Set El) (y : El), y ∈ U → app (incl Z U) y ∈ full Z)
        (incl_inj : ∀ (Z : Ob) (U : Set El) (x y : El), x ∈ U → y ∈ U → app (incl Z U) x = app (incl Z U) y → x = y)
        (incl_range : ∀ (Z : Ob) (U : Set El) (y : El), y ∈ U → ∃ x ∈ U, app (incl Z U) x = y)
        (into : Arr → Arr → Arr)
        (into_app : ∀ (a b : Arr) (x : El), app b (app (into a b) x) = app a x)
        (IsLim : (Face → Prop) → Ob → (Face → Arr) → Prop)
        (isLim_intro : ∀ {dd : Face → Prop} {Z : Ob} {qq : Face → Arr},
          (∀ x y : El, x ∈ full Z → y ∈ full Z → (∀ F, dd F → app (qq F) x = app (qq F) y) → x = y) →
          (∀ x : Face → El, Compat dd x → ∃ y ∈ full Z, ∀ F, dd F → app (qq F) y = x F) →
          IsLim dd Z qq)
        (isLim_ext : ∀ {dd : Face → Prop} {Z : Ob} {qq : Face → Arr}, IsLim dd Z qq →
          ∀ x y : El, x ∈ full Z → y ∈ full Z → (∀ F, dd F → app (qq F) x = app (qq F) y) → x = y)
        (isLim_lift : ∀ {dd : Face → Prop} {Z : Ob} {qq : Face → Arr}, IsLim dd Z qq →
          ∀ x : Face → El, Compat dd x → ∃ y ∈ full Z, ∀ F, dd F → app (qq F) y = x F)
        (isLim_compat : ∀ {dd : Face → Prop} {Z : Ob} {qq : Face → Arr}, IsLim dd Z qq →
          ∀ y : El, Compat dd (fun F => app (qq F) y))
        (d : Face → Prop) (b : ℕ → Finset Face) (X : ℕ → Ob) (p : ℕ → Face → Arr)
        (mem : ∀ F, d F ↔ ∃ n, F ∈ b n)
        (inc : ∀ n m, n ≤ m → ∀ F, F ∈ b n → F ∈ b m)
        (det : ∀ n, ∀ x y : Face → El, Compat (fun F => F ∈ b n) x → Compat (fun F => F ∈ b n) y →
          (∀ F, F ∈ b 0 → x F = y F) → ∀ F, F ∈ b n → x F = y F)
        (lim : ∀ n, IsLim (fun F => F ∈ b n) (X n) (p n))
        (embed : ∀ n, ∃ (i : Arr) (im : Set El),
          (∀ F, F ∈ b 0 → ∀ y : El, app (p 0 F) (app i y) = app (p n F) y) ∧
          (∀ x : El, x ∈ full (X n) → app i x ∈ im) ∧
          (∀ y : El, y ∈ im → ∃ x ∈ full (X n), app i x = y) ∧
          im ⊆ full (X 0) ∧ rk (X n) = len im)
        (len_cont : ∀ (u : ℕ → Set El) (U : Set El), Antitone u → (∀ z : El, z ∈ U ↔ ∀ n, z ∈ u n) →
          Filter.Tendsto (fun n => len (u n)) Filter.atTop (nhds (len U))),
        ∃ Y : Ob, ∃ q : Face → Arr, IsLim d Y q ∧ Filter.Tendsto (fun n => rk (X n)) Filter.atTop (nhds (rk Y))) ∧
    (∀ {Face El : Type} [DecidableEq Face] (Compat : (Face → Prop) → (Face → El) → Prop)
        (compat_restrict : ∀ {dd ee : Face → Prop}, (∀ F, dd F → ee F) → ∀ x : Face → El, Compat ee x → Compat dd x)
        {d e f : Face → Prop}
        (h : ∀ x y : Face → El, Compat e x → Compat e y → (∀ F, d F → x F = y F) → ∀ F, e F → x F = y F)
        (k : ∀ x y : Face → El, Compat f x → Compat f y → (∀ F, e F → x F = y F) → ∀ F, f F → x F = y F)
        (s : ∀ F, e F → f F)
        (x y : Face → El) (hx : Compat f x) (hy : Compat f y) (hd : ∀ F, d F → x F = y F),
        ∀ F, f F → x F = y F) ∧
    (∀ {Face El Ob Arr : Type} [DecidableEq Face]
        (full : Ob → Set El) (app : Arr → El → El)
        (Compat : (Face → Prop) → (Face → El) → Prop)
        (IsLim : (Face → Prop) → Ob → (Face → Arr) → Prop)
        (isLim_ext : ∀ {dd : Face → Prop} {Z : Ob} {qq : Face → Arr}, IsLim dd Z qq →
          ∀ x y : El, x ∈ full Z → y ∈ full Z → (∀ F, dd F → app (qq F) x = app (qq F) y) → x = y)
        (isLim_compat : ∀ {dd : Face → Prop} {Z : Ob} {qq : Face → Arr}, IsLim dd Z qq →
          ∀ y : El, Compat dd (fun F => app (qq F) y))
        {d e : Face → Prop}
        (h : ∀ x y : Face → El, Compat e x → Compat e y → (∀ F, d F → x F = y F) → ∀ F, e F → x F = y F)
        {X : Ob} {p : Face → Arr} (l : IsLim e X p) {x y : El} (hx : x ∈ full X) (hy : y ∈ full X)
        (he : ∀ F, d F → app (p F) x = app (p F) y), x = y)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro Face El Ob Arr _ full app comp hcomp rk len sub Compat restr fullSub rkSub incl
      imem iinj irange into hinto Lim mk ext lift compat d b X p mem inc det lim embed cont
    choose i U hi using embed
    have small (n : ℕ) : U n ⊆ full (X 0) := (hi n).2.2.2.1
    have res (n : ℕ) : ∀ F, F ∈ b n → d F := fun F h => (mem F).mpr ⟨n,h⟩
    have inside (n : ℕ) (z : El) (hz : z ∈ full (X 0)) (x : Face → El)
        (hx : Compat (fun F => F ∈ b n) x)
        (he : ∀ F, F ∈ b 0 → app (p 0 F) z = x F) : z ∈ U n := by
      obtain ⟨y,hy,hyx⟩ := lift (lim n) x hx
      have hm := (hi n).2.1 y hy
      have eq : z = app (i n) y := by
        apply ext (lim 0) z _ hz (small n hm)
        intro F hF
        have h0 : F ∈ b n := by
          exact inc 0 n (Nat.zero_le n) F hF
        rw [(hi n).1 F hF,hyx F h0,he F hF]
      exact eq.symm ▸ hm
    have anti : Antitone U := by
      intro n m hnm z hz
      obtain ⟨y,_,rfl⟩ := (hi m).2.2.1 z hz
      exact inside n _ (small m hz) _ (restr
        (inc n m hnm) _ (compat (lim m) y))
        (fun F hF => (hi m).1 F hF y)
    let V := {z : El | ∀ n, z ∈ U n}
    have hs : V ⊆ full (X 0) := fun _ hz => small 0 (hz 0)
    let j := incl (X 0) V
    let N : Face → ℕ := fun F => if h : d F then Nat.find ((mem F).mp h) else 0
    have hN (F : Face) (hF : d F) : F ∈ b (N F) := by
      simp only [N,dif_pos hF]
      exact Nat.find_spec ((mem F).mp hF)
    let q := fun F => comp (p (N F) F) (into j (i (N F)))
    have base (n : ℕ) (z : El) (F : Face) (hF : F ∈ b 0) :
        app (p n F) (app (into j (i n)) z) = app (p 0 F) (app j z) := by
      rw [← (hi n).1 F hF,hinto]
    refine ⟨sub (X 0) V,q,mk ?_ ?_,?_⟩
    · intro x y hx hy he
      rw [fullSub _ _ hs] at hx hy
      apply iinj (X 0) V x y hx hy
      apply ext (lim 0) _ _ (imem _ _ _ hx) (imem _ _ _ hy)
      intro F hF
      have e := he F (res 0 F hF)
      simpa only [q,hcomp,base _ _ F hF] using e
    · intro x hx
      obtain ⟨z,hz,ez⟩ := lift (lim 0) x (restr (res 0) x hx)
      have hzV : z ∈ V := fun n => inside n z hz x (restr (res n) x hx) ez
      obtain ⟨y,hy,ey⟩ := irange (X 0) V z hzV
      refine ⟨y, by rw [fullSub _ _ hs]; exact hy, fun F hF => ?_⟩
      unfold q
      rw [hcomp]
      apply det (N F) _ _ (compat (lim _) _) (restr (res _) x hx) _ F (hN F hF)
      intro G hG
      rw [base _ _ G hG, show app j y = z from ey, ez G hG]
    · rw [rkSub _ _ hs]
      have eq : (fun n => rk (X n)) = (fun n => len (U n)) :=
        funext fun n => (hi n).2.2.2.2
      rw [eq]
      exact cont U V anti (fun _ => Iff.rfl)
  · intro Face El _ C res d e f h k s x y hx hy hd
    exact k x y hx hy (h x y (res s _ hx) (res s _ hy) hd)
  · intro Face El Ob Arr _ full app C Lim ext compat d e h X p l x y hx hy he
    exact ext l x y hx hy (h _ _ (compat l x) (compat l y) he)
