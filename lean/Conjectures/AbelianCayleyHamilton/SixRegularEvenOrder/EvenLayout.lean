import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.Chord

namespace SixBridge.Layers
open Equiv HamOdd HamOdd.Thin
variable {X : Type} [Fintype X] {p q T : Perm X} {a b c d : X} {m : ℕ}

lemma Ordered4.join (ht : T.IsCycleOn Set.univ) (o : Ordered4 T a b c d)
    (lo hi : X → ℤ) (wrap : ∀ x, hi x = lo (T x))
    (outside : ∀ x, x ≠ a → x ≠ b → x ≠ c → x ≠ d → lo x = hi x)
    (r : lo a = lo b) (r' : hi a = hi b) (s : lo c = lo d) :
    ∀ x y, lo x = lo y := by
  classical
  let U : Finset X := {a,b,c,d}
  have plain (x) (h : x ∉ U) : lo x = hi x := by
    simp [U] at h
    exact outside x h.1 h.2.1 h.2.2.1 h.2.2.2
  have ord : [a,b,c,d].Pairwise (fun x y => place T a x < place T a y) := by
    have := o.ab
    have := o.bc
    have := o.cd
    simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false]
    grind
  have mem (x) : x ∈ [a,b,c,d] ↔ x ∈ U := by simp [U]
  have ab : hi a = lo b := through wrap plain (next_gap ht ord mem (i:=0) (by simp))
  have bc : hi b = lo c := through wrap plain (next_gap ht ord mem (i:=1) (by simp))
  apply spread ht wrap plain (z:=a) (by simp [U])
  intro x hx
  simp only [U,Finset.mem_insert,Finset.mem_singleton] at hx
  grind

omit [Fintype X] in
lemma Ends.swap_eq {R : Rail X} (h : Ends R a b) (f : X → ℤ) (e : f R.x = f R.u) :
    f a = f b := by unfold Ends at h; grind

omit [Fintype X] in
lemma Ends.adj {R : Rail X} (h : Ends R a b) (e : Adj p a b) : Adj p R.x R.u := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact e
  · exact e.symm

omit [Fintype X] in
lemma even_plain {R : Rail X} (h : Ends R a b) (lo hi : X → ℤ)
    (tip : hi R.v = lo R.v) (x : X) (xa : x ≠ a) (xb : x ≠ b)
    (off : ¬ R.hit x → lo x = hi x) : lo x = hi x := by
  by_cases hv : x = R.v
  · rw [hv]; exact tip.symm
  apply off
  unfold Rail.hit
  unfold Ends at h
  grind

omit [Fintype X] in
lemma even_tips (R : Rail X) (odd : ¬ Even m) :
    R.tip (m-1) = R.u ∧ R.tip m = R.v := by
  have ev : Even (m-1) := by rw [Nat.even_iff] at odd ⊢; omega
  simp [Rail.tip,ev,odd]

lemma even_boundary {R S : Rail X} (ht : T.IsCycleOn Set.univ) (o : Ordered4 T a b c d)
    (hr : Ends R a b) (hs : Ends S c d) (odd : ¬ Even m) :
    Boundary T R S m := by
  intro lo hi wrap plain ra rb rc sa sb sc
  rw [(even_tips _ odd).1] at rb
  rw [(even_tips _ odd).2] at rc sc
  apply o.join ht lo hi wrap _ (hr.swap_eq lo ra) (hr.swap_eq hi rb) (hs.swap_eq lo sa)
  intro x xa xb xc xd
  exact even_plain hr lo hi rc _ xa xb (fun rr => even_plain hs lo hi sc _ xc xd (plain _ rr))

omit [Fintype X] in
lemma boundary_symm {R S : Rail X} (h : Boundary T R S m) : Boundary T S R m := by
  intro lo hi wrap plain ra rb rc sa sb sc
  exact h lo hi wrap (fun x u v => plain x v u) sa sb sc ra rb rc

omit [Fintype X] in
lemma alternate {R S : Rail X} (d : R.far S)
    (r : Adj p R.x R.u) (s : Adj q S.x S.u) (r' : Adj q R.x R.v) (s' : Adj p S.x S.v)
    (h : Boundary T R S m) : Nonempty (Layout p q T m) := by
  refine ⟨⟨R,S,d,true,?_,?_,h⟩⟩
  · intro i
    by_cases e : Even i
    · simpa [select,Rail.bar,Rail.tip,e,Tie.fits,Adj] using r
    · simpa [select,Rail.bar,Rail.tip,e,Tie.fits,Adj] using s'
  · intro i
    by_cases e : Even i
    · simpa [select,Rail.bar,Rail.tip,e,Tie.fits,Adj] using s
    · simpa [select,Rail.bar,Rail.tip,e,Tie.fits,Adj] using r'

theorem layout (hp : p.IsCycleOn Set.univ) (hq : q.IsCycleOn Set.univ)
    (ht : T.IsCycleOn Set.univ) (sep : Apart p q) (h : 10 ≤ Fintype.card X)
    (hm : 0 < m) : Nonempty (Layout p q T m) := by
  by_cases ev : Even m
  · exact odd_layout hp hq ht h hm ev
  obtain ⟨a,b,ab,small,e|e⟩ := short hp hq ht (by omega) sep
  · obtain ⟨c,d,f,ord⟩ := long_arc hq ht (by omega) ab small
    obtain ⟨R,S,hr,hs,qr,ps,far⟩ := extend hp hq (by omega) sep ord.disj e f
    exact alternate far (hr.adj e) (hs.adj f) qr ps (even_boundary ht ord hr hs ev)
  · obtain ⟨c,d,f,ord⟩ := long_arc hp ht (by omega) ab small
    obtain ⟨R,S,hr,hs,pr,qs,far⟩ := extend hq hp (by omega) sep.symm ord.disj e f
    exact alternate far.symm (hs.adj f) (hr.adj e) qs pr
      (boundary_symm (even_boundary ht ord hr hs ev))

end SixBridge.Layers
