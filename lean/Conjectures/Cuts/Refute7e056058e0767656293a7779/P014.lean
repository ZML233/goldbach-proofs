import Conjectures.Cuts.Refute7e056058e0767656293a7779.P013

/-! Priors in a temporary block. Only the incoming coordinate carries
the extra displacement caused by insertion. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Site
open Params Transfer

variable {V : Type} [Fintype V] {p k q : ℕ} {G : Input V p k q}
  {x : Choice G} {w : Team x}

def charge (p : ℕ) (s t : ℝ) := 2*fee p s + 2*fee p t

lemma charge_le {r s t b : ℝ} (hr : 0 < r) (hs : r ≤ s) (ht : r ≤ t)
    (hb : 10 * fee p r ≤ b) : charge p s t + fee p s ≤ b := by
  unfold charge
  linarith only [fee_nn p hr,fee_anti p hr hs,fee_anti p hr ht,hb]

lemma pre_pos (g : CarryScale p k) : 0 < alphaPre p :=
  ((g.alpha_ok.1.trans_le g.alpha_ok.2.1).trans_le g.alpha_ok.2.2.1).trans_le
    g.alpha_ok.2.2.2.1

lemma mid_pos (g : CarryScale p k) : 0 < alphaMid p :=
  (g.alpha_ok.1.trans_le g.alpha_ok.2.1).trans_le g.alpha_ok.2.2.1

lemma one_pos (g : CarryScale p k) : 0 < alphaOne p k :=
  g.alpha_ok.1.trans_le g.alpha_ok.2.1

namespace Visit
variable (v : Visit w)

theorem future_coeff (i : Idx p k q) (hi : i ∈ (v.A none).future) :
    (v.A none).α i = alphaOne p k := by
  change v.M.coeff none i = _
  change i ∈ (v.M.A none).future at hi
  rw [Meeting.coeff,ite_eq_left hi]

theorem shared_coeff (j : x.J) :
    (v.A (some j)).α (w.X j) = alphaOne p k := by
  change v.M.coeff (some j) (w.X j) = _
  rw [Meeting.coeff,ite_eq_left (show w.X j = v.M.X j from rfl)]

theorem recv_coeff (j : x.J) (i : Idx p k q) (hi : i ∈ (v.A (some j)).future) :
    (v.A (some j)).α i = alphaZero p := by
  have hn : i ≠ v.M.X j :=
    fun he => not_old_of_future (A:=v.M.A (some j)) hi (he.symm ▸ v.M.Xold j)
  change v.M.coeff (some j) i = _
  rw [Meeting.coeff,ite_eq_right hn]

lemma shift_old (j : Option x.J) (i : Slot p k q) (hi : i.1 ∈ (w.frame j).A)
    (ne : w.origin j ≠ some i) :
    (w.frame j).port i = (w.anchor j).f.port i ∧
    (v.A j).α (Sum.inl i) = alphaZero p ∧
    v.M.baseline j (Sum.inl i) = (w.anchor j).z.ν (Sum.inl i) := by
  have hn := (w.anchor j).old_not i (w.eligible j hi)
  cases j with
  | none =>
    change Sum.inl i ∉ (v.M.A none).future at hn
    refine ⟨rfl,?_,?_⟩
    · change v.M.coeff none (Sum.inl i) = _
      rw [Meeting.coeff,ite_eq_right hn]
    · rw [Meeting.baseline,source,ite_eq_right hn]
      rfl
  | some j =>
    change Sum.inl i ∉ (v.M.A (some j)).future at hn
    have hi' : i ≠ (w.recv j).i := fun e => ne (congrArg some e.symm)
    have hix : (Sum.inl i : Idx p k q) ≠ v.M.X j := fun e => hi' (Sum.inl.inj e)
    refine ⟨Frame.port_modify_of_ne _ _ _ hi',?_,?_⟩
    · change v.M.coeff (some j) (Sum.inl i) = _
      rw [Meeting.coeff,ite_eq_right hix]
    · rw [Meeting.baseline,ite_eq_right hn,ite_eq_right hix]
      rfl

theorem old_preserved (j : Option x.J) (i : Slot p k q) (hi : i.1 ∈ (w.frame j).A)
    {μ : Prob V} {b : ℝ} (hb : b = 0 ∨ w.origin j = some i ∧ b ≤ rCost p k + 2)
    (hd : μ.dom (charge p ((v.A j).α (Sum.inl i)) (alphaPre p) + b)
      ((v.A j).π (Sum.inl i))) :
    oldOK k ((w.anchor j).age+1) ((w.frame j).port i) μ := by
  have hbase := (v.comp.1 j).shift (Sum.inl i)
  change ((v.A j).π (Sum.inl i)).dom (fee p ((v.A j).α (Sum.inl i)))
    (v.M.baseline j (Sum.inl i)) at hbase
  by_cases ne : w.origin j ≠ some i
  · obtain ⟨he,hc,hr⟩ := v.shift_old j i hi ne
    have hb₀ := hb.resolve_right (fun h => ne h.1)
    rw [hc,hr] at hbase
    rw [hc,hb₀,add_zero] at hd
    rw [he]
    exact oldOK_shift (dom_via hd hbase (charge_le (pre_pos G.scale)
      (rate_caps G).2.1 le_rfl G.scale.charges.1)) ((w.anchor j).old_ok (w.eligible j hi))
  · replace ne := not_not.mp ne
    cases j with
    | none => cases ne
    | some j =>
      have hi' : (w.recv j).i = i := Option.some.inj ne
      subst i
      have hr : v.M.baseline (some j) (w.X j) = (x.send j).face.base := by
        have hn : w.X j ∉ (v.M.A (some j)).future :=
          (mem_sdiff.mp (v.M.Xold j)).2
        rw [Meeting.baseline,ite_eq_right hn,ite_eq_left (show w.X j = v.M.X j from rfl)]
        rfl
      have hkind : (x.send j).face.kind = .joint := by
        change (if x.x.f.hot then Kind.first else Kind.joint) = _
        rw [ite_eq_right w.cold]
      change oldOK _ _ ((w.recv j).x.f.modify (w.recv j).i (x.send j).face |>.port (w.recv j).i) _
      rw [Frame.port_modify,oldOK,hkind]
      refine ⟨old_joint_bound _ ?_,by simp⟩
      have he := v.shared_coeff j
      unfold Team.X at he hr
      rw [hr,he] at hbase
      rw [he] at hd
      have h₁ : b ≤ rCost p k + 2 := hb.elim
        (fun h => by rw [h]; linarith [r_pos p k]) And.right
      apply dom_via hd hbase
      have h₂ := charge_le (one_pos G.scale) le_rfl (rate_caps G).2.2.2
        G.scale.charges.2.2.1
      linarith only [h₁,h₂]


theorem carry_future (j : Option x.J) (u : Idx p k q) (hu : u ∈ (v.A j).future)
    {μ : Prob V}
    (hd : μ.dom (charge p ((v.A j).α u) (alphaTwo p k)) ((v.A j).π u)) :
    μ.dom (allShift p k ((w.anchor j).age+1)) G.π := by
  have hbase := (v.comp.1 j).shift u
  have h₀ := dom_via hd hbase (charge_le G.scale.alpha_ok.1
    (G.scale.alpha_ok.2.1.trans (v.rates j u).1) le_rfl G.scale.charges.2.2.2)
  cases j with
  | none =>
    change u ∈ (v.M.A none).future at hu
    rw [Meeting.baseline,source,ite_eq_left hu] at h₀
    exact global_copy h₀ (x.x.all_ok x.S.sel_mem)
  | some j =>
    change u ∈ (v.M.A (some j)).future at hu
    rw [Meeting.baseline,ite_eq_left hu] at h₀
    have hi := x.x.old_ok (x.send j).active
    change oldOK k x.x.age (x.x.f.port (x.tag j)) (x.x.z.ν (Team.Y x j)) at hi
    rw [← w.link j] at hi
    exact G.scale.joint_future x.x.age_le h₀ hi.1
      ((w.recv j).x.all_ok (w.recv j).S.sel_mem)

theorem carry_hot (j : Option x.J) (u : Idx p k q) (hu : u ∈ (v.A j).future)
    {h : Summary V p q} (hm : h ∈ (w.frame j).need) (hkind : h.kind = .fresh)
    {μ : Prob V}
    (hd : μ.dom (charge p ((v.A j).α u) (alphaMid p)) ((v.A j).π u)) :
    warmOK k ((w.anchor j).age+1) h μ := by
  have hh := w.fresh_inherited j hm hkind
  have hot : (w.anchor j).f.hot := by
    obtain ⟨t,ht,rfl⟩ := hh
    exact ⟨t,ht,hkind⟩
  cases j with
  | none => exact (w.cold hot).elim
  | some j =>
    have hbase := (v.comp.1 (some j)).shift u
    have hr : alphaMid p ≤ (v.A (some j)).α u := by
      rw [v.recv_coeff j u hu]
      exact G.scale.alpha_ok.2.2.2.1.trans (rate_caps G).2.1
    have h₀ := dom_via hd hbase (charge_le (mid_pos G.scale) hr le_rfl G.scale.charges.2.1)
    change u ∈ (v.M.A (some j)).future at hu
    rw [Meeting.baseline,ite_eq_left hu] at h₀
    have hi := x.x.old_ok (x.send j).active
    change oldOK k x.x.age (x.x.f.port (x.tag j)) (x.x.z.ν (Team.Y x j)) at hi
    rw [← w.link j] at hi
    have hf : (w.recv j).face.kind = .first := by
      change (if (w.recv j).x.f.hot then Kind.first else Kind.joint) = _
      change (w.recv j).x.f.hot at hot
      rw [ite_eq_left hot]
    have hs := hi.1
    rw [hf] at hs
    have hw := (w.recv j).x.warm_ok (w.recv j).S.sel_mem hh hkind
    exact ⟨G.scale.first_hot x.x.age_le h₀ hs hw.1, preserve (dom_chain h₀ hs) hw.2⟩

end Visit
end R3.Site

end

/-!
Testing the post optimizers. The screen for a failed role and the
promotion screen are chosen before any new leaf law is specified.
See Sections 11 and 12 of Hexagon 2612.02598v2.
-/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3
open Params Site Promotion

def CertifiedAt (p : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (k q : ℕ) (G : Input V p k q)
    (A : OptProblem (Idx p k q) V) (Z : OptResult A)
    (L C : Finset (Label p q)) (gate : Gate q (2^p) (2^k) V),
    Pressure.Post p k Z → OptEstimates p k Z → C ⊆ L →
    A.future = future (2^k) L → A.hard = hard G.c G.E L C gate →
    (∀ i ∈ A.future, A.α i = alphaOne p k) →
    (Z.ν (fstY q (2^p) (2^k))).dom (lawCost p k-1) G.π →
    (∀ i : Slot p k q, i.1 ∈ L → (Z.ν (Sum.inl i)).dom (lawCost p k) G.π) →
    ∀ r ∈ C, ∃ S : V → Prop,
      (Z.ν (fstY q (2^p) (2^k))).mass (fun x => ¬ S x) ≤ 3*testLoss p ∧
      ChildTest G False C 0 (roleSignal Z.ν Z.K G.c)
        (Z.ν (fstY q (2^p) (2^k))) (pzero p) r S

namespace Site.Visit

variable {V : Type} [Fintype V] [Nonempty V] {p k q : ℕ}
  {G : Input V p k q} {x : Choice G} {w : Team x} (v : Visit w)

omit [Nonempty V] in
private theorem old_new_edge {I : Type} [Fintype I] [DecidableEq I]
    {P : OptProblem I V} {i j : I} (ho : i ∈ P.old) (hn : j ∈ P.future) :
    i ≠ j ∧ ({i,j} : Finset I) ∈ P.edges := by
  have hi := (mem_sdiff.mp ho).2
  have hne : i ≠ j := fun e => hi (e.symm ▸ hn)
  refine ⟨hne,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by simp [hne]⟩,?_⟩⟩
  apply card_le_one.mpr
  intro a ha b hb
  have h (u) (hu : u ∈ ({i,j} : Finset I) ∩ P.future) : u = j := by
    simp only [mem_inter,mem_insert,mem_singleton] at hu
    exact hu.1.resolve_left (fun he => hi (he ▸ hu.2))
  exact (h _ ha).trans (h _ hb).symm

omit [Nonempty V] in
private theorem size_two (G : Input V p k q) : 2 ≤ 2^k := by
  simpa only [pow_one] using Nat.pow_le_pow_right (n:=2) (by decide) G.hk

omit [Nonempty V] in
private theorem ccoeff (i : Idx p k q) (hi : i ∈ (v.A none).future) :
    (v.A none).α i = alphaOne p k := by
  change (if i ∈ (v.M.A none).future then alphaOne p k else alphaZero p) = _
  exact ite_eq_left hi

omit [Nonempty V] in
private theorem wcoeff (j : x.J) : (v.A (some j)).α (w.X j) = alphaOne p k := by
  change (if w.X j = v.M.X j then alphaOne p k else alphaZero p) = _
  exact ite_eq_left rfl

private theorem receiver (j : x.J) (hn : ¬ w.outcome)
    (he : Pressure.Post p k (v.Z (some j))) (hc : v.CheapCall) (hi : v.InsertCall)
    (hins : Pressure.InsertionAt p) :
    ∃ S : V → Prop, ((v.Z (some j)).ν (w.X j)).mass (fun x => ¬ S x) ≤ testLoss p ∧
      InsertRequest G w.outcome (w.recv j).i.1
        ((v.Z (some j)).ν (w.X j)) ((v.Z (some j)).ν v.M.first) S
        (pairAt (v.Z (some j)).K (w.X j) v.M.first) (pzero p) := by
  have h := hins V q (2^p) (2^k) k G.hk G.small.le (size_two G)
    (v.A (some j)) (v.Z (some j)) he G.c G.E
    (w.frame (some j)).A (w.frame (some j)).C (w.frame (some j)).gate
    (w.recv j).i.1 (w.recv j).i.2 (w.recv j).x.cert (w.recv j).active (w.recv j).free
    (v.future_eq _) (v.hard _) (v.wcoeff j)
  rcases h with cheap | good
  · exact (hn (hc (some j) cheap)).elim
  obtain ⟨S,hs,fit⟩ := good
  refine ⟨S,hs.trans_eq (Marker.tol_eq p),?_⟩
  intro ξ hξ F hF W hW hmass hpair
  rw [← Marker.cost_eq] at hpair
  obtain ⟨T,hT⟩ := fit ξ (fun l => (hξ l).1) (fun l => (hξ l).2) F W
    ⟨hF,hW,hmass,hpair⟩
  exact hi j ξ (fun l => (hξ l).1) T hT

private theorem inactive (j : x.J) (hp : 10000 ≤ p) (hn : ¬ w.outcome)
    (hg : v.Good) (he : ∀ i, Pressure.Post p k (v.Z i) ∧ OptEstimates p k (v.Z i))
    (hc : v.CheapCall) (hi : v.InsertCall) (hins : Pressure.InsertionAt p) :
    ∃ S : V → Prop, ((v.Z none).ν v.M.first).mass (fun x => ¬ S x) ≤ 3*testLoss p ∧
      ChildTest G w.outcome x.x.f.C 0 (roleSignal (v.Z none).ν (v.Z none).K G.c)
        ((v.Z none).ν v.M.first) (pzero p) j.val S := by
  have h₁ := (he none).1
  have h₂ := (he (some j)).1
  have htest := (he (some j)).2
  have hY : v.M.Y j ∈ (v.A none).old := v.M.Yold j
  have hX : v.M.X j ∈ (v.A (some j)).old := v.M.Xold j
  obtain ⟨hy,ey⟩ := old_new_edge hY (v.first none)
  obtain ⟨hx,ex⟩ := old_new_edge hX (v.first (some j))
  rw [pair_comm] at ey
  have hgap := (v.Z none).row_gap (v.Z (some j)) hy.symm hx ey ex
  rw [h₁.ref,h₂.ref] at hgap
  have hc' := hg.2 j
  have hq := hgap.trans ((add_le_add (add_le_add le_rfl hc') le_rfl).trans
    (Marker.total_margin hp))
  have hnz := pzero_pos p
  rw [← w.same_role j]
  refine marker_pass G w.outcome x.x.f.C (w.recv j).i.1 0 _ _
    ((v.Z none).ν (v.M.Y j)) ((v.Z (some j)).ν (w.X j)) ((v.Z (some j)).ν v.M.first)
    _ _ ((v.Z none).paired_row hy.symm ey) ((v.Z (some j)).paired_row hx ex) ?_
    (testLoss p) (pzero p/6) (Real.exp (-sharp p)) _ (Marker.loss_pos _)
    (by positivity) (by linarith only [pzero_le (by omega : 1000 ≤ p)])
    (by linarith) (Marker.cap_margin hp G.small.le) ?_ hq ?_
    (v.receiver j hn h₂ hc hi hins)
  · intro a b
    rw [w.same_role j]
    rfl
  · exact fun a b => ((htest.bounded _ ex).2 _).2
  exact fun ξ hξ => (v.Z (some j)).shifted_row htest (by omega) hx ex (v.wcoeff j) ξ hξ


omit [Nonempty V] in
private theorem fresh_at (x : Choice G) (j : Fin q) : ∃ s, (j,s) ∉ x.x.f.A := by
  have hpos : 0 < x.x.z.Q.mass (fun _ => True) := by
    simp [Prob.mass,Prob.avg_one]
  obtain ⟨z, hz, _⟩ := pos_point _ _ hpos
  exact hard_fresh G.blue G.valid (x.x.supports z hz) 0 j

theorem check (hp : 10000 ≤ p) (hg : v.Good)
    (he : ∀ j, Pressure.Post p k (v.Z j) ∧ OptEstimates p k (v.Z j))
    (hd : v.Delivery) (hc : v.CheapCall) (hi : v.InsertCall) (hu : v.PromoteCall)
    (hcmp : Pressure.ComparisonAt p) (hins : Pressure.InsertionAt p)
    (hprom : Promotion.PromotionAt p) (hcert : CertifiedAt p) : w.outcome := by
  by_contra hn
  have hpost := (he none).1
  have hest := (he none).2
  have h₀ : 1 ≤ clearCost p k := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (sc_one p 4)) (d_one p k)
  have hcomp := hcmp V q (2^p) (2^k) k G.hk G.small.le (size_two G)
    (v.A none) (v.Z none) hpost G.c G.E x.x.f.A x.x.f.C x.x.f.A x.x.f.gate
    x.x.cert (Subset.refl _) (v.future_eq none) (v.hard none) (clearCost p k) h₀
  rcases hcomp with cheap | hmass
  · exact hn (hc none cheap)
  obtain ⟨T₀,hloss,hsw⟩ := switch_of_estimates hest (v.ccoeff _ (v.first none))
    (by omega) G.small.le
  obtain ⟨T,_,ht,hpromo⟩ := hprom V k q G (v.A none) (v.Z none) x.x.f.A x.x.f.C
    x.x.f.gate hpost x.x.cert (v.future_eq none) (v.hard none) v.ccoeff hmass T₀ hloss hsw
  have hbudget : (x.x.f.A.card+1:ℝ)*(3*testLoss p) ≤ 1/2 := by
    have hcnt : (x.x.f.A.card:ℝ) ≤ t p := Nat.cast_le.mpr x.x.count
    apply le_trans _ (Marker.screen_bound p)
    exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by norm_num) (Marker.loss_pos _).le)
  have split : Goal G ∨ w.outcome := by
    refine split_or_move G w.outcome x.x.f.A x.x.f.C 0
      (roleSignal (v.Z none).ν (v.Z none).K G.c) _ (pzero p) _
      (roleSignal_symm _ _ _) hd.1 hbudget ?_ ?_
    · refine ⟨T, ht.trans (by linarith only [Marker.loss_pos p]), ?_⟩
      intro ξ hξ j hbad
      obtain ⟨s,hfree⟩ := fresh_at x j
      obtain ⟨record⟩ := hpromo ξ hξ (j,s) hfree hbad
      exact hu (j,s) hfree T ξ hξ record
    intro r hr
    by_cases hcertified : r ∈ x.x.f.C
    · obtain ⟨S,hs,block⟩ := hcert V k q G (v.A none) (v.Z none) x.x.f.A x.x.f.C
        x.x.f.gate hpost hest x.x.cert (v.future_eq none) (v.hard none) v.ccoeff
        hd.1 hd.2 r hcertified
      refine ⟨S,hs,?_⟩
      intro B hb hsub ξ hξ W hW hhi
      exact (block B hb hsub ξ hξ W hW hhi).elim
    exact v.inactive ⟨r,mem_sdiff.mpr ⟨hr,hcertified⟩⟩ hp hn hg he hc hi hins
  exact split.elim (fun h => hn (Or.inl h)) hn

end Site.Visit
end R3

end

/-! Installing a trial that preserves the number of roles. The witness
of origin is chosen separately for each tag, so arbitrary duplication or
deletion of the other branch data is harmless. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Site
open Params Transfer
variable {V : Type} [Fintype V] {p k q : ℕ} {G : Input V p k q}
  {x : Choice G} {w : Team x}

theorem Live.cap_nonneg (l : Live G) {i : Idx p k q} (hi : i ∈ l.A.old)
    {u : Idx p k q} (hu : u ∈ l.A.future) : 0 ≤ l.A.L {i,u} :=
  l.z.good.caps _ (mixed_mem hi hu)

lemma mem_old_label {I : Finset (Label p q)} {i : Idx p k q}
    (h : i ∈ old (2^k) I) : ∃ s : Slot p k q, s.1 ∈ I ∧ i = Sum.inl s := by
  obtain ⟨s,hs,rfl⟩ := mem_image.mp h
  exact ⟨s,(mem_product.mp hs).1,rfl⟩

lemma slot_absent {f : Frame V p k q} {s : Slot p k q} (h : s.1 ∈ f.A) :
    Sum.inl s ∉ future (2^k) f.A := fun hu => (mem_future_inl _ _).mp hu h

namespace Visit
variable (v : Visit w)

lemma is_old (j : Option x.J) (s : Slot p k q) (h : s.1 ∈ (w.frame j).A) :
    Sum.inl s ∈ (v.A j).old :=
  (w.anchor j).old_inl s (w.eligible j h)

def Rate (j : Option x.J) (i : Idx p k q) := fee p ((v.A j).α i)

lemma rate_nn (j : Option x.J) (i : Idx p k q) : 0 ≤ v.Rate j i :=
  fee_nn p (((v.Z j).good.small i).1)

/-- A small local change not moving an arm between different roles. -/
structure Replay (j : Option x.J) (f : Frame V p k q) (B : OptProblem (Idx p k q) V) : Prop where
  future_eq : B.future = future (2^k) f.A
  hard : B.hard = f.localHard G
  sz : B.t = t p
  be : B.β = beta p
  gap : B.g = Params.gap p
  eta : B.η = Params.eta p
  ref : B.γ = Params.refresh p
  ord : B.ω = 0
  targets : B.targets = ∅
  rates : Rates p k B.future B.α
  old : ∀ e ∈ pairs B.old, B.L e = oldCap p
  cert : f.C ⊆ f.A
  arm : ∀ i : Slot p k q, i.1 ∈ f.A →
    ∃ s : Slot p k q, s.1 ∈ (w.frame j).A ∧ f.port i = (w.frame j).port s ∧
      s.1 = i.1 ∧ ((f.port i).kind = .fresh → i.1 ∉ f.C) ∧
      (∀ u ∈ B.future, B.L {Sum.inl i,u} =
        (v.A j).L {Sum.inl s,fstY q (2^p) (2^k)}) ∧
      (v.A j).α (Sum.inl s) ≤ B.α (Sum.inl i) ∧
      ∃ b : ℝ, (b = 0 ∨ w.origin j = some s ∧ b ≤ rCost p k + 2) ∧
        (B.π (Sum.inl i)).dom (v.Rate j (Sum.inl s)+b) ((v.A j).π (Sum.inl s))
  free : ∀ u ∈ B.future, ∃ y ∈ (v.A j).future, (v.A j).α y ≤ B.α u ∧
    (B.π u).dom (v.Rate j y) ((v.A j).π y)

namespace Replay
variable {v : Visit w} {j : Option x.J} {f : Frame V p k q}
  {B : OptProblem (Idx p k q) V} (h : v.Replay j f B)
include h

lemma need : f.need ⊆ (w.frame j).need := by
  rintro _ ⟨t,ht,rfl⟩
  obtain ⟨s,hs,he,_⟩ := h.arm t ht
  exact ⟨s,hs,he.symm⟩

lemma label {i : Idx p k q} (hi : i ∈ B.old) :
    ∃ s : Slot p k q, s.1 ∈ f.A ∧ i = Sum.inl s := by
  rw [OptProblem.old,h.future_eq,future, Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] at hi
  exact mem_old_label hi

lemma nonneg (i : Idx p k q) (hi : i ∈ B.old) (u : Idx p k q) (hu : u ∈ B.future) :
    0 ≤ B.L {i,u} := by
  obtain ⟨i,hi',rfl⟩ := h.label hi
  obtain ⟨s,hs,_,_,_,he,_⟩ := h.arm i hi'
  rw [he u hu]
  exact (v.Z j).good.caps _ (mixed_mem (v.is_old j s hs) (v.first j))

lemma same (i : Idx p k q) (hi : i ∈ B.old) (u : Idx p k q) (hu : u ∈ B.future)
    (y : Idx p k q) (hy : y ∈ B.future) : B.L {i,u} = B.L {i,y} := by
  obtain ⟨i,hi',rfl⟩ := h.label hi
  obtain ⟨_,_,_,_,_,he,_⟩ := h.arm i hi'
  exact (he u hu).trans (he y hy).symm

lemma ports (i : Slot p k q) (hi : i.1 ∈ f.A) :
    (f.port i).role = i.1 ∧ (f.port i).Good p k G.π ∧
      ((f.port i).kind = .fresh → i.1 ∉ f.C) := by
  obtain ⟨s,hs,he,hr,hh,_⟩ := h.arm i hi
  have hh' := w.frame_port j hs
  exact ⟨(congrArg Port.role he).trans (hh'.1.trans hr),he.symm ▸ hh'.2.1,hh⟩

lemma costs (hc : 10 * sc p 220 ≤ stepCost p) (i : Slot p k q) (hi : i.1 ∈ f.A) :
    (f.port i).allowance ≤ priceBound p ((w.anchor j).age+1) (f.port i).age ∧
    ∀ y ∈ B.future, B.L {Sum.inl i,y} + sc p 220 ≤
      priceBound p ((w.anchor j).age+1) (f.port i).age := by
  obtain ⟨s,hs,he,_,_,hl,_⟩ := h.arm i hi
  rw [he]
  refine ⟨((w.frame_port j hs).2.2.2).trans (price_mono p (Nat.le_succ _) le_rfl),?_⟩
  intro y hy
  rw [hl y hy,price_next]
  linarith only [v.arm_budget j s hs _ (v.first j),hc,sc_pos p 220]

lemma density (i u : Idx p k q) (μ : Prob V)
    (hchoice : if i ∈ B.future then u ∈ B.future else u = i)
    (hd : μ.dom (sc p 700 / B.α u + 2*(sc p 700 / f.rate i)) (B.π u)) :
    f.InRange G ((w.anchor j).age + 1) i μ := by
  constructor
  · intro t hti ht
    subst i
    have ht' := slot_absent (f := f) ht
    rw [h.future_eq,ite_eq_right ht'] at hchoice
    subst u
    rw [Frame.rate,ite_eq_right ht'] at hd
    obtain ⟨s,hs,he,_,_,_,ha,b,hb,hπ⟩ := h.arm t ht
    rw [he]
    apply v.old_preserved j s hs hb
    apply dom_via hd hπ
    have hh := fee_anti p ((v.Z j).good.small _).1 ha
    unfold charge Visit.Rate fee
    unfold fee at hh
    linarith only [hh]
  · intro hi
    have hu : u ∈ B.future := by
      have hi' : i ∈ B.future := h.future_eq.symm ▸ hi
      rwa [ite_eq_left hi'] at hchoice
    obtain ⟨y,hy,ha,hπ⟩ := h.free u hu
    have hh := fee_anti p ((v.Z j).good.small _).1 ha
    rw [Frame.rate,ite_eq_left hi] at hd
    constructor
    · apply v.carry_future j y hy
      apply dom_via hd hπ
      have hm : fee p (if f.hot then alphaMid p else alphaTwo p k) ≤
          fee p (alphaTwo p k) := by
        apply fee_anti p G.scale.alpha_ok.1
        split
        · exact (rate_caps G).2.2.1
        · exact le_rfl
      unfold charge Visit.Rate fee
      unfold fee at hh hm
      linarith only [hh,hm]
    · intro g hg hf
      have hhot : f.hot := by
        obtain ⟨t,ht,rfl⟩ := hg
        exact ⟨t,ht,hf⟩
      rw [ite_eq_left hhot] at hd
      apply v.carry_hot j y hy (h.need hg) hf
      apply dom_via hd hπ
      unfold charge Visit.Rate fee
      unfold fee at hh
      linarith only [hh]

theorem complete [Nonempty V] (run : Run G) (Q : OptTrial B)
    (hp : G.scale.clock.Paid ((w.anchor j).age+1) f.A.card f.C.card
      (B.energy Q.Q Q.M + epsOne p)) : w.outcome := by
  have hready : Ready G f ((w.anchor j).age+1) Q :=
    ⟨h.future_eq,h.hard,h.sz,h.be,h.gap,h.eta,h.ref,h.ord,h.targets,h.rates,h.old,h.nonneg,
      h.same,h.cert,Nat.succ_le_succ (w.anchor j).age_le,hp,h.ports,h.costs run.small.bump,
      h.density⟩
  obtain ⟨y,ha,hf⟩ := run.finish hready
  apply w.installs j y ha
  rw [hf]
  exact h.need

end Replay
end Visit
end R3.Site

end

/-! A direct improvement commits a single member of the temporary family.
A change of representatives follows the old labels before changing priors. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Site
open Params Transfer
variable {V : Type} [Fintype V] {p k q : ℕ} {G : Input V p k q}
  {x : Choice G} {w : Team x}

namespace Frame
def recopy (f : Frame V p k q) (C S : Finset (Label p q))
    (rep : Label p q → Fin (2^k)) : Frame V p k q :=
  ⟨f.A,C,f.port ∘ copy S rep⟩
end Frame

namespace Visit
variable (v : Visit w)
def reset (j : Option x.J) : OptProblem (Idx p k q) V :=
  { v.A j with ω := 0, targets := ∅ }

def resetTrial (j : Option x.J) : OptTrial (v.reset j) :=
  ⟨(v.Z j).Q,(v.Z j).M,(v.Z j).ac,(v.Z j).hard,(v.Z j).price,(v.Z j).pos⟩

theorem all_rates (j : Option x.J) : Rates p k (v.A j).future (v.A j).α :=
  ⟨fun i => G.scale.alpha_ok.2.1.trans (v.rates j i).1,
    fun i => (v.rates j i).2.trans G.scale.alpha_ok.2.2.2.2.2.1,v.equal j⟩

theorem reset_ok (j : Option x.J) : v.Replay j (w.frame j) (v.reset j) := by
  have hp := (w.anchor j).pre
  refine ⟨v.future_eq j,v.hard j,hp.sz,hp.be,hp.gap,hp.eta,hp.ref,rfl,rfl,
    v.all_rates j,v.old_cap j,w.cert j,?_,?_⟩
  · intro i hi
    refine ⟨i,hi,rfl,rfl,(w.frame_port j hi).2.2.1,?_,le_rfl,0,Or.inl rfl,?_⟩
    · exact fun u hu => v.same j _ (v.is_old j _ hi) u hu _ (v.first j)
    exact dom_self _ (add_nonneg (v.rate_nn _ _) le_rfl)
  · exact fun u hu => ⟨u,hu,le_rfl,dom_self _ (v.rate_nn _ _)⟩

theorem lower [Nonempty V] (run : Run G) (j : Option x.J) (hd : v.Low j) : w.outcome := by
  apply (v.reset_ok j).complete run (v.resetTrial j)
  rw [w.frame_A,w.frame_C]
  exact (w.anchor j).paid.drop (run.small.drop hd)

section Relabel
variable (j : Option x.J) (S : Finset (Label p q))
  (rep : Label p q → Fin (2^k)) (sel : Option (Idx p k q))

lemma copied_slot (i : Slot p k q) (hi : i.1 ∈ (w.frame j).A) :
    relabel (w.frame j).A S rep sel (Sum.inl i) = Sum.inl (copy S rep i) := by
  rw [relabel,ite_eq_right (slot_absent (f:=w.frame j) hi)]
  rfl

lemma copied_future (hs : ∀ y ∈ sel, y ∈ (v.A j).future)
    (u : Idx p k q) (hu : u ∈ (v.A j).future) :
    relabel (w.frame j).A S rep sel u ∈ (v.A j).future := by
  have h : u ∈ future (2^k) (w.frame j).A := (v.future_eq j) ▸ hu
  rw [relabel,ite_eq_left h]
  cases sel with
  | none => exact hu
  | some y => exact hs y (by simp)

lemma copied_role (i : Slot p k q) : (copy S rep i).1 = i.1 := by
  unfold copy
  split <;> rfl

lemma copied_arm (hs : ∀ y ∈ sel, y ∈ (v.A j).future)
    (i : Slot p k q) (hi : i.1 ∈ (w.frame j).A)
    (u : Idx p k q) (hu : u ∈ (v.A j).future) :
    Pressure.copyCap p (v.A j) (relabel (w.frame j).A S rep sel) {Sum.inl i,u} =
      (v.A j).L {Sum.inl (copy S rep i),fstY q (2^p) (2^k)} := by
  have hn : ¬({Sum.inl i,u} : Finset (Idx p k q)) ⊆ (v.A j).old :=
    fun h => not_old_of_future hu (h (by simp))
  have hh : (copy S rep i).1 ∈ (w.frame j).A := by rw [copied_role]; exact hi
  rw [Pressure.copyCap,ite_eq_right hn,image_insert,image_singleton,
    copied_slot j S rep sel i hi]
  exact v.same j _ (v.is_old j _ hh) _ (v.copied_future j S rep sel hs _ hu) _ (v.first j)

end Relabel

theorem recopy_ok (j : Option x.J) (est : OptEstimates p k (v.Z j)) (S : Finset (Label p q))
    (rep : Label p q → Fin (2^k)) (sel : Option (Idx p k q))
    (hs : ∀ y ∈ sel, y ∈ (v.A j).future) :
    let f := w.frame j
    v.Replay j (f.recopy (f.C \ S) S rep)
      (Pressure.adjust p (v.Z j) G.c G.E f.A f.C S f.gate rep sel) := by
  intro f
  let m := relabel (w.frame j).A S rep sel
  have hp := (w.anchor j).pre
  have hrate : Rates p k (v.A j).future ((v.A j).α ∘ m) :=
    ⟨fun i => (v.all_rates j).lo _,fun i => (v.all_rates j).hi _,
      fun i hi u hu => v.equal j _ (v.copied_future j S rep sel hs _ hi)
        _ (v.copied_future j S rep sel hs _ hu)⟩
  refine ⟨v.future_eq j,rfl,hp.sz,hp.be,hp.gap,hp.eta,hp.ref,rfl,rfl,hrate,?_,
    (sdiff_subset).trans (w.cert j),?_,?_⟩
  · intro e he
    exact ite_eq_left (Finset.mem_powersetCard.mp he).1
  · intro i hi
    have hh : (copy S rep i).1 ∈ (w.frame j).A := by rw [copied_role]; exact hi
    have hk : m (Sum.inl i) = Sum.inl (copy S rep i) := copied_slot j S rep sel i hi
    refine ⟨copy S rep i,hh,rfl,copied_role S rep i,?_,
      v.copied_arm j S rep sel hs i hi,?_,0,Or.inl rfl,?_⟩
    · intro hf hi'
      have hmem := (mem_sdiff.mp hi').1
      apply (w.frame_port j hh).2.2.1 hf
      rwa [copied_role]
    · exact (congrArg (v.A j).α hk).symm.le
    · change ((v.Z j).ν (m (Sum.inl i))).dom _ _
      rw [hk,add_zero]
      exact est.nu_dom _
  · intro u hu
    exact ⟨m u,v.copied_future j S rep sel hs u hu,le_rfl,
      est.nu_dom _⟩

end Visit
end R3.Site

end

/-! At a receiver the selected role has no certificate. At the centre
a nonempty copying move pays for the loss of at most three certificates. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Site
open Params Transfer

variable {V : Type} [Fintype V] {p k q : ℕ} {G : Input V p k q}
  {x : Choice G} {w : Team x}

namespace Visit
variable (v : Visit w)

theorem cheap_call [Nonempty V] (run : Run G) (hg : v.Good)
    (he : ∀ j, OptEstimates p k (v.Z j)) : v.CheapCall := by
  intro j h
  obtain ⟨S,rep,sel,hS,hn,hsel,Q,hQ⟩ := h
  have hz := hg.1 j
  unfold Small at hz
  apply (v.recopy_ok j (he j) S rep sel hsel).complete run Q
  change G.scale.clock.Paid ((w.block j).x.age+1) (w.frame j).A.card
    ((w.frame j).C \ S).card (_ + epsOne p)
  generalize (Pressure.adjust p (v.Z j) G.c G.E (w.frame j).A (w.frame j).C
    S (w.frame j).gate rep sel).energy Q.Q Q.M = cost at hQ ⊢
  rw [w.frame_A,w.frame_C]
  cases j with
  | none =>
    have hcost : 1 ≤ clearCost p k :=
      (by linarith only [G.scale.clear,ins_pos p k])
    by_cases h0 : S = ∅
    · rw [h0,sdiff_empty]
      apply x.x.paid.drop
      apply run.small.discount
      have h1 : 1 ≤ (if S = ∅ ∧ sel = none then (1:ℝ) else clearCost p k) := by
        split <;> first | exact le_rfl | exact hcost
      change _ < _ - (if S = ∅ ∧ sel = none then (1:ℝ) else clearCost p k) at hQ
      change (v.Z none).E ≤ x.x.z.E + _ at hz
      linarith only [hQ,h1,hz]
    · apply x.x.paid.clear_set S hn
      apply run.small.clear
      rw [ite_eq_right (fun hh => h0 hh.1)] at hQ
      change _ < _ - clearCost p k at hQ
      change (v.Z none).E ≤ x.x.z.E + _ at hz
      linarith only [hQ,hz]
  | some j =>
    have hd : (w.recv j).x.f.C \ S = (w.recv j).x.f.C := by
      refine Finset.Subset.antisymm Finset.sdiff_subset ?_
      intro r hr
      refine Finset.mem_sdiff.mpr ⟨hr,?_⟩
      intro hrs
      have hr' : r = (w.recv j).i.1 := mem_singleton.mp (hS hrs)
      exact (w.recv j).free (hr' ▸ hr)
    change G.scale.clock.Paid ((w.recv j).x.age+1) (w.recv j).x.f.A.card
      ((w.recv j).x.f.C \ S).card (_ + epsOne p)
    rw [hd]
    apply (w.recv j).x.paid.drop
    apply run.small.discount
    change _ < _ - (if S = ∅ ∧ sel = none then (1:ℝ) else 1) at hQ
    rw [ite_self] at hQ
    change (v.Z (some j)).E ≤ (w.recv j).x.z.E + _ at hz
    linarith only [hQ,hz]

end Visit
end R3.Site

end

/-! Installing a certificate on a receiver. Every copy of the incoming
label uses the same remote port but retains its own choice of prior. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Site

open Params Transfer
variable {V : Type} [Fintype V] {p k q : ℕ} {G : Input V p k q}
  {x : Choice G} {w : Team x}

namespace Visit
variable (v : Visit w)

lemma insert_future {A : OptProblem (Idx p k q) V}
    (Z : OptResult A) {L : Finset (Label p q)} (r : Label p q) (hr : r ∈ L)
    (i₀ : Fin (2^k)) (ξ : Fin (2^k) → Prob V) (u : Idx p k q)
    (hu : u ∈ future (2^k) L) :
    Pressure.insertRate p A r u = A.α u ∧
    Pressure.insertPrior Z L r i₀ ξ u = Z.ν (fstY q (2^p) (2^k)) := by
  have hmap : Pressure.insertMap L r i₀ u = fstY q (2^p) (2^k) := by
    rw [Pressure.insertMap,relabel,ite_eq_left hu]
    rfl
  cases u with
  | inr a => exact ⟨rfl,congrArg Z.ν hmap⟩
  | inl u =>
    obtain ⟨s,i⟩ := u
    have hn : s ≠ r := by
      intro h
      subst s
      exact (mem_future_inl _ _).mp hu hr
    simp only [Pressure.insertRate,Pressure.insertPrior,ite_eq_right hn,hmap,and_self]

lemma insert_rates (j : x.J) :
    Rates p k (v.A (some j)).future
      (Pressure.insertRate p (v.A (some j)) (w.recv j).i.1) := by
  let r := (w.recv j).i.1
  have hr : r ∈ (w.frame (some j)).A := (w.recv j).active
  have hh := v.all_rates (some j)
  have h₁ := G.scale.alpha_ok
  have hpacket : alphaTwo p k ≤ alphaPacket p :=
    h₁.2.1.trans (h₁.2.2.1.trans (h₁.2.2.2.1.trans (h₁.2.2.2.2.1.trans h₁.2.2.2.2.2.1)))
  have hf (u : Idx p k q) (hu : u ∈ (v.A (some j)).future) :
      Pressure.insertRate p (v.A (some j)) r u = (v.A (some j)).α u :=
    (insert_future (v.Z (some j)) r hr (w.recv j).i.2
      (fun _ => G.π) u (by rwa [← v.future_eq (some j)])).1
  constructor
  · rintro (⟨s,i⟩|i)
    · rw [Pressure.insertRate]
      split
      · exact hpacket
      · exact hh.lo _
    · exact hh.lo _
  · rintro (⟨s,i⟩|i)
    · rw [Pressure.insertRate]
      split
      · exact le_rfl
      · exact hh.hi _
    · exact hh.hi _
  · intro i hi u hu
    exact (hf i hi).trans ((hh.same i hi u hu).trans (hf u hu).symm)

lemma insert_ready (j : x.J) (est : OptEstimates p k (v.Z (some j)))
    (ξ : Fin (2^k) → Prob V)
    (hξ : ∀ i, (ξ i).dom (rCost p k + 2) ((v.Z (some j)).ν (w.X j))) :
    let f := w.frame (some j)
    let t := (w.recv j).i
    v.Replay (some j) (f.recopy (insert t.1 f.C) {t.1} (fun _ => t.2))
      (Pressure.install p (v.Z (some j)) G.c G.E f.A f.C f.gate t.1 t.2 ξ) := by
  intro f t
  have hp := (w.anchor (some j)).pre
  have ht : t.1 ∈ f.A := (w.recv j).active
  let S : Finset (Label p q) := {t.1}
  let rep : Label p q → Fin (2^k) := fun _ => t.2
  let sel := some (fstY q (2^p) (2^k))
  have hsel : ∀ u ∈ sel, u ∈ (v.A (some j)).future := by
    intro u hu
    have he : u = fstY q (2^p) (2^k) := by symm; simpa [sel] using hu
    exact he.symm ▸ v.first _
  refine ⟨v.future_eq (some j),rfl,hp.sz,hp.be,hp.gap,hp.eta,hp.ref,rfl,rfl,
    v.insert_rates j,?_,insert_subset ht (w.cert _),?_,?_⟩
  · intro e he
    exact ite_eq_left (mem_powersetCard.mp he).1
  · intro i hi
    change i.1 ∈ f.A at hi
    have hh : (copy S rep i).1 ∈ f.A := by rw [copied_role]; exact hi
    refine ⟨copy S rep i,hh,rfl,copied_role S rep i,?_,
      v.copied_arm (some j) S rep sel hsel i hi,?_,?_⟩
    · intro hf hmem
      change (f.port (copy S rep i)).kind = .fresh at hf
      rcases mem_insert.mp hmem with heq|hC
      · have hslot : copy S rep i = t := by simp [copy,S,heq,rep]
        rw [hslot] at hf
        change (((w.recv j).x.f.modify (w.recv j).i (x.send j).face).port (w.recv j).i).kind =
          .fresh at hf
        rw [Frame.port_modify] at hf
        exact (x.send j).not_fresh hf
      · apply (w.frame_port (some j) hh).2.2.1 hf
        rw [copied_role]
        exact hC
    · obtain ⟨r,i⟩ := i
      change _ ≤ Pressure.insertRate p (v.A (some j)) t.1 (Sum.inl (r,i))
      by_cases h : r = t.1
      · rw [Pressure.insertRate,ite_eq_left h]
        exact (v.all_rates (some j)).hi _
      · simp [copy, S, h, Pressure.insertRate]
    · obtain ⟨r,i⟩ := i
      by_cases h : r = t.1
      · have hslot : copy S rep (r,i) = t := by simp [copy,S,h,rep]
        rw [hslot]
        refine ⟨rCost p k+2,Or.inr ⟨rfl,le_rfl⟩,?_⟩
        change (Pressure.insertPrior (v.Z (some j)) f.A t.1 t.2 ξ (Sum.inl (r,i))).dom _ _
        rw [Pressure.insertPrior,ite_eq_left h]
        exact dom_via (hξ i) (est.nu_dom (w.X j)) (add_comm _ _).le
      · refine ⟨0,Or.inl rfl,?_⟩
        change (Pressure.insertPrior (v.Z (some j)) f.A t.1 t.2 ξ (Sum.inl (r,i))).dom _ _
        have hmap : Pressure.insertMap f.A t.1 t.2 (Sum.inl (r,i)) =
            Sum.inl (copy S rep (r,i)) := copied_slot (some j) S rep sel _ hi
        rw [Pressure.insertPrior,ite_eq_right h,hmap,add_zero]
        exact est.nu_dom _
  · intro u hu
    change u ∈ (v.A (some j)).future at hu
    obtain ⟨hr,hπ⟩ := insert_future (v.Z (some j)) t.1 ht t.2 ξ u
      (by rwa [← v.future_eq (some j)])
    refine ⟨_,v.first (some j),?_,?_⟩
    · exact ((v.equal (some j) _ (v.first _) _ hu).trans hr.symm).le
    · change (Pressure.insertPrior (v.Z (some j)) f.A t.1 t.2 ξ u).dom _ _
      rw [hπ]
      exact est.nu_dom _

theorem insert_call [Nonempty V] (run : Run G) (hg : v.Good)
    (he : ∀ j, OptEstimates p k (v.Z j)) : v.InsertCall := by
  intro j ξ hξ f B Q hQ
  apply (v.insert_ready j (he (some j)) ξ hξ).complete run Q
  apply (w.recv j).x.paid.cert_set (w.recv j).free
  exact run.small.favor (hQ.trans (add_le_add_left (hg.1 (some j)) _))

end Visit
end R3.Site

end

/-! A promotion keeps the unoccupied slots as futures except for the
new role. The continuing block and each first arrival use the same
old representatives. Their new labels use different priors. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Site
open Params Transfer

variable {V : Type} [Fintype V] {p k q : ℕ} {G : Input V p k q}
  {x : Choice G} {w : Team x} {v : Visit w}

structure Seed (v : Visit w) where
  r : Label p q
  new : r ∉ x.x.f.A
  screen : V → Prop
  ξ : Prob V
  good : OnScreen ((v.Z none).ν (fstY q (2^p) (2^k))) screen (rCost p k + 1) ξ
  record : Promotion.Record G (v.Z none) x.x.f.A x.x.f.gate r screen ξ
  est : OptEstimates p k (v.Z none)
  small : v.Small none

namespace Seed
variable (z : Seed v)

def tag (i : Slot p k q) : Slot p k q := copy x.x.f.A z.record.rep i

def frame (s : Summary V p q) : Frame V p k q :=
  ⟨insert z.r x.x.f.A,∅,fun i => if i.1 = z.r then s else x.x.f.port (z.tag i)⟩

def preserved : Set (Summary V p q) :=
  {h | ∃ i : Slot p k q, i.1 ∈ x.x.f.A ∧ x.x.f.port (z.tag i) = h}

abbrev remaining := future (2^k) (insert z.r x.x.f.A)
abbrev block (s : Summary V p q) (ν σ : Prob V) (L : ℝ) :=
  Promotion.nextBlock G (v.Z none) x.x.f.A x.x.f.gate z.r z.record.rep ν σ s.screen L

lemma tag_role (i : Slot p k q) : (z.tag i).1 = i.1 :=
  Visit.copied_role _ _ i

lemma tag_mem {i : Slot p k q} (hi : i.1 ∈ x.x.f.A) : (z.tag i).1 ∈ x.x.f.A := by
  rwa [z.tag_role]

lemma preserved_sub : z.preserved ⊆ x.x.f.need := by
  rintro _ ⟨i,hi,rfl⟩
  exact ⟨_,z.tag_mem hi,rfl⟩

lemma port_new (s : Summary V p q) {i : Slot p k q} (hi : i.1 = z.r) :
    (z.frame s).port i = s := by simp [frame,hi]

lemma port_old (s : Summary V p q) {i : Slot p k q} (hi : i.1 ∈ x.x.f.A) :
    (z.frame s).port i = x.x.f.port (z.tag i) := by
  have hn : i.1 ≠ z.r := fun h => z.new (h ▸ hi)
  simp [frame,hn]

lemma frame_need (s : Summary V p q) : (z.frame s).need ⊆ insert s z.preserved := by
  rintro _ ⟨i,hi,rfl⟩
  rcases mem_insert.mp hi with h | h
  · rw [z.port_new s h]
    exact Set.mem_insert _ _
  rw [z.port_old s h]
  exact Set.mem_insert_of_mem _ ⟨i,h,rfl⟩

lemma only_hot {s u : Summary V p q} (hu : u ∈ (z.frame s).need) (hf : u.kind = .fresh) :
    u = s := by
  rcases Set.mem_insert_iff.mp (z.frame_need s hu) with hh | hh
  · exact hh
  obtain ⟨i,hi,rfl⟩ := z.preserved_sub hh
  exact (w.cold ⟨i,hi,hf⟩).elim

lemma remaining_mem {u : Idx p k q} (hu : u ∈ z.remaining) :
    u ∈ future (2^k) x.x.f.A := by
  rcases u with u | u
  · exact (mem_future_inl _ _).mpr (fun hi =>
      (mem_future_inl _ _).mp hu (mem_insert_of_mem hi))
  exact mem_future_inr _ _ _

lemma rem_not_old {u : Idx p k q} (hu : u ∈ z.remaining) :
    u ∉ old (2^k) x.x.f.A :=
  (mem_sdiff.mp (z.remaining_mem hu)).2

lemma use_old (i : Slot p k q) (hi : i.1 ∈ x.x.f.A) :
    Promotion.useRep x.x.f.A z.record.rep (Sum.inl i) = Sum.inl (z.tag i) := by
  rw [Promotion.useRep,relabel,ite_eq_right (slot_absent (f := x.x.f) hi)]
  rfl

lemma use_future {u : Idx p k q} (hu : u ∈ z.remaining) :
    Promotion.useRep x.x.f.A z.record.rep u = fstY q (2^p) (2^k) := by
  rw [Promotion.useRep,relabel,ite_eq_left (z.remaining_mem hu)]
  rfl

lemma old_rate (i : Slot p k q) (hi : i.1 ∈ x.x.f.A) :
    (v.A none).α (Sum.inl i) = alphaZero p := by
  change v.M.coeff none _ = _
  have hn : Sum.inl i ∉ (v.M.A none).future := x.x.old_not _ hi
  rw [Meeting.coeff,ite_eq_right hn]

variable (s : Summary V p q) (ν σ : Prob V) (L : ℝ)

lemma prior_old (i : Slot p k q) (hi : i.1 ∈ x.x.f.A) :
    (z.block s ν σ L).π (Sum.inl i) = (v.Z none).ν (Sum.inl (z.tag i)) := by
  change Promotion.nextPrior _ _ _ _ _ _ _ = _
  rw [Promotion.nextPrior,ite_eq_left ((mem_old_inl _ _).mpr hi),z.use_old i hi]

lemma prior_new (i : Slot p k q) (hi : i.1 = z.r) :
    (z.block s ν σ L).π (Sum.inl i) = ν := by
  change Promotion.nextPrior _ _ _ _ _ _ _ = _
  simp [Promotion.nextPrior,hi,z.new]

lemma prior_future {u : Idx p k q} (hu : u ∈ z.remaining) :
    (z.block s ν σ L).π u = σ := by
  change Promotion.nextPrior _ _ _ _ _ _ _ = _
  rw [Promotion.nextPrior,ite_eq_right (z.rem_not_old hu),ite_eq_left hu]

lemma limit (i : Slot p k q) {u : Idx p k q} (hu : u ∈ z.remaining) :
    (z.block s ν σ L).L {Sum.inl i,u} =
      if i.1 ∈ x.x.f.A then (v.A none).L {Sum.inl (z.tag i),fstY q (2^p) (2^k)}
      else L := by
  have hn : ¬ ({Sum.inl i,u} : Finset (Idx p k q)) ⊆ old (2^k) (insert z.r x.x.f.A) :=
    fun h => (mem_sdiff.mp hu).2 (h (by simp))
  change Promotion.nextCap _ _ _ _ _ _ = _
  rw [Promotion.nextCap,ite_eq_right hn]
  by_cases hi : i.1 ∈ x.x.f.A
  · have h : ¬ ({Sum.inl i,u} : Finset (Idx p k q)) ⊆ future (2^k) x.x.f.A :=
      fun he => slot_absent (f := x.x.f) hi (he (by simp))
    rw [ite_eq_right h,ite_eq_left hi,image_insert,image_singleton,z.use_old i hi,z.use_future hu]
  · have h : ({Sum.inl i,u} : Finset (Idx p k q)) ⊆ future (2^k) x.x.f.A := by
      intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact (mem_future_inl _ _).mpr hi
      rw [mem_singleton.mp hy]
      exact z.remaining_mem hu
    rw [ite_eq_left h,ite_eq_right hi]

lemma block_hard : (z.block s ν σ L).hard = (z.frame s).localHard G := by
  have h : putGate (x.x.f.gate ∘ copy x.x.f.A z.record.rep) z.r s.screen =
      (z.frame s).gate := by
    funext u
    simp only [putGate,Frame.gate,frame,Function.comp_apply,tag]
    split <;> rfl
  change R3.hard _ _ _ _ _ = _
  rw [h]
  rfl

end Seed
end R3.Site

end

/-! Common admission test for promotion and for the first reversal of
a new edge. The two operations have the same old coordinates. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Site
open Params Transfer

variable {V : Type} [Fintype V] {p k q : ℕ} {G : Input V p k q}
  {x : Choice G} {w : Team x} {v : Visit w}

namespace Seed
variable (z : Seed v)

structure Route (s : Summary V p q) (ν σ : Prob V) (L : ℝ) (j : ℕ) : Prop where
  lower : x.x.age+1 ≤ j
  upper : j ≤ nloc p+1
  role : s.role = z.r
  good : s.Good p k G.π
  price : s.allowance ≤ priceBound p j s.age
  nn : 0 ≤ L
  limit : L + sc p 220 ≤ priceBound p j s.age
  paid : ∀ e : ℝ, e ≤ (v.Z none).E + prom p k/2 →
    G.scale.clock.Paid j (insert z.r x.x.f.A).card 0 (e + epsOne p)
  labels : ∀ μ : Prob V, μ.dom (carryPre p) ν → oldOK k j s μ
  global : ∀ μ : Prob V, μ.dom (carryTwo p k) σ → μ.dom (allShift p k j) G.π
  warm : ∀ μ : Prob V, μ.dom (carryMid p) σ → s.kind = .fresh → warmOK k j s μ

lemma old_bound (i : Slot p k q) (hi : i.1 ∈ x.x.f.A) (μ : Prob V)
    (hd : μ.dom (fee p (alphaZero p) + 2 * fee p (alphaPre p))
      ((v.Z none).ν (Sum.inl (z.tag i)))) :
    oldOK k (x.x.age+1) (x.x.f.port (z.tag i)) μ := by
  apply v.old_preserved none (z.tag i) (z.tag_mem hi) (b:=0) (Or.inl rfl)
  apply dom_via hd (z.est.nu_dom _)
  rw [old_rate (v := v) _ (z.tag_mem hi)]
  unfold charge fee
  linarith

lemma new_bound (_G : Input V p k q) {r u : ℝ} (hr : 0 < r)
    (h : r ≤ alphaZero p) (hu : 10 * fee p r ≤ u) :
    fee p (alphaZero p) + 2 * fee p r ≤ u := by
  linarith only [fee_anti p hr h,fee_nn p hr,hu]

namespace Route
variable {z : Seed v} {s : Summary V p q} {ν σ : Prob V} {L : ℝ} {j : ℕ}
  (h : z.Route s ν σ L j)
include h

lemma ports (i : Slot p k q) (hi : i.1 ∈ (z.frame s).A) :
    ((z.frame s).port i).role = i.1 ∧ ((z.frame s).port i).Good p k G.π ∧
      (((z.frame s).port i).kind = .fresh → i.1 ∉ (z.frame s).C) := by
  refine ⟨?_,?_,fun _ => Finset.notMem_empty _⟩
  · rcases mem_insert.mp hi with he | he
    · rw [z.port_new s he,h.role,he]
    rw [z.port_old s he]
    exact (x.x.ports _ (z.tag_mem he)).1.trans (z.tag_role _)
  · rcases mem_insert.mp hi with he | he
    · rw [z.port_new s he]
      exact h.good
    rw [z.port_old s he]
    exact (x.x.ports _ (z.tag_mem he)).2.1

lemma costs (hc : 10 * sc p 220 ≤ stepCost p) (i : Slot p k q)
    (hi : i.1 ∈ (z.frame s).A) :
    ((z.frame s).port i).allowance ≤ priceBound p j ((z.frame s).port i).age ∧
    ∀ y ∈ (z.block s ν σ L).future, (z.block s ν σ L).L {Sum.inl i,y} + sc p 220 ≤
      priceBound p j ((z.frame s).port i).age := by
  rcases mem_insert.mp hi with he | he
  · rw [z.port_new s he]
    refine ⟨h.price,?_⟩
    intro y hy
    have hn : i.1 ∉ x.x.f.A := fun h' => z.new (he ▸ h')
    rw [z.limit _ _ _ _ i hy,ite_eq_right hn]
    exact h.limit
  rw [z.port_old s he]
  have h₀ := x.x.costs (z.tag i) (z.tag_mem he)
  refine ⟨h₀.1.trans (price_mono p ((Nat.le_succ _).trans h.lower) le_rfl),?_⟩
  intro y hy
  rw [z.limit _ _ _ _ i hy,ite_eq_left he]
  apply le_trans _ (price_mono p h.lower le_rfl)
  have hm : (v.A none).L {Sum.inl (z.tag i),fstY q (2^p) (2^k)} ≤
      priceBound p x.x.age (x.x.f.port (z.tag i)).age + sc p 220 :=
    v.arm_budget none _ (z.tag_mem he) _ (v.first none)
  rw [price_next]
  linarith only [hm,hc,sc_pos p 220]

lemma density (i u : Idx p k q) (μ : Prob V)
    (hchoice : if i ∈ (z.block s ν σ L).future then u ∈ (z.block s ν σ L).future else u = i)
    (hd : μ.dom (sc p 700 / (z.block s ν σ L).α u + 2*(sc p 700 / (z.frame s).rate i))
      ((z.block s ν σ L).π u)) :
    (z.frame s).InRange G j i μ := by
  change (if i ∈ z.remaining then u ∈ z.remaining else u = i) at hchoice
  change μ.dom (fee p (alphaZero p) + 2 * fee p ((z.frame s).rate i)) _ at hd
  constructor
  · intro t hi ht
    subst i
    have hnf : Sum.inl t ∉ z.remaining := slot_absent (f := z.frame s) ht
    rw [ite_eq_right hnf] at hchoice
    subst u
    have hr : (z.frame s).rate (Sum.inl t) = alphaPre p := by
      rw [Frame.rate,ite_eq_right (slot_absent (f := z.frame s) ht)]
    rw [hr] at hd
    rcases mem_insert.mp ht with he | he
    · rw [z.prior_new _ _ _ _ t he] at hd
      rw [z.port_new s he]
      exact h.labels μ (dom_raise hd (new_bound G (pre_pos G.scale) (rate_caps G).2.1
        G.scale.charges.1))
    rw [z.prior_old _ _ _ _ t he] at hd
    rw [z.port_old s he]
    exact oldOK_mono h.lower (z.old_bound t he μ hd)
  · intro hi
    change i ∈ z.remaining at hi
    rw [ite_eq_left hi] at hchoice
    rw [z.prior_future _ _ _ _ hchoice,Frame.rate] at hd
    have hym : i ∈ future (2^k) (z.frame s).A := hi
    rw [ite_eq_left hym] at hd
    have htwo : alphaTwo p k ≤ alphaZero p := (G.scale.alpha_ok.2.1.trans (rate_caps G).1)
    have hmid : alphaMid p ≤ alphaZero p :=
      G.scale.alpha_ok.2.2.2.1.trans (rate_caps G).2.1
    constructor
    · apply h.global
      apply dom_raise hd
      have hh : alphaTwo p k ≤ (if (z.frame s).hot then alphaMid p else alphaTwo p k) := by
        split
        · exact (rate_caps G).2.2.1
        · exact le_rfl
      linarith only [new_bound G G.scale.alpha_ok.1 htwo G.scale.charges.2.2.2,
        fee_anti p G.scale.alpha_ok.1 hh]
    · intro a ha hf
      have hot : (z.frame s).hot := by
        obtain ⟨i,hh,rfl⟩ := ha
        exact ⟨i,hh,hf⟩
      rw [ite_eq_left hot] at hd
      obtain rfl := z.only_hot ha hf
      exact h.warm μ (dom_raise hd (new_bound G (mid_pos G.scale) hmid
        G.scale.charges.2.1)) hf


lemma nonneg (i : Idx p k q) (hi : i ∈ (z.block s ν σ L).old)
    (u : Idx p k q) (hu : u ∈ z.remaining) :
    0 ≤ (z.block s ν σ L).L {i,u} := by
  change i ∈ univ \ (future (2^k) (insert z.r x.x.f.A)) at hi
  rw [future,Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] at hi
  obtain ⟨r,_,rfl⟩ := mem_old_label hi
  rw [z.limit _ _ _ _ r hu]
  split
  · rename_i hr
    exact (v.Z none).good.caps _ (mixed_mem
      (v.is_old none (z.tag r) (z.tag_mem hr)) (v.first none))
  exact h.nn

theorem installRoute [Nonempty V] (run : Run G)
    (hf : Promotion.Feasible G (v.Z none) x.x.f.A x.x.f.gate z.r z.record.rep ν σ s.screen L) :
    ∃ y : Live G, y.age = j ∧ y.f = z.frame s := by
  obtain ⟨Q,hQ⟩ := hf
  have ht := x.x.pre
  have hr : Rates p k z.remaining (fun _ => alphaZero p) :=
    ⟨fun _ => G.scale.alpha_ok.2.1.trans (rate_caps G).1,
      fun _ => G.scale.alpha_ok.2.2.2.2.2.1,fun _ _ _ _ => rfl⟩
  have ho : (z.block s ν σ L).old = old (2^k) (insert z.r x.x.f.A) :=
    Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)
  apply run.finish (T := Q)
  refine ⟨rfl,z.block_hard s ν σ L,ht.sz,ht.be,ht.gap,ht.eta,ht.ref,rfl,rfl,hr,?_,
    h.nonneg,?_,empty_subset _,h.upper,h.paid _ hQ,h.ports,h.costs run.small.bump,h.density⟩
  · intro e he
    have he' : e ⊆ (z.block s ν σ L).old := (mem_powersetCard.mp he).1
    rw [ho] at he'
    change Promotion.nextCap _ _ _ _ _ _ = _
    rw [Promotion.nextCap,ite_eq_left he']
  · intro i hi u hu b hb
    have hi' : i ∈ (z.block s ν σ L).old := hi
    rw [ho] at hi'
    obtain ⟨r,_,rfl⟩ := mem_old_label hi'
    exact (z.limit s ν σ L r hu).trans (z.limit s ν σ L r hb).symm

end Route
end Seed
end R3.Site

end

/-! The virtual state created by a promotion is charged at birth,
before choosing the sender that will provide its first arrival. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Site
open Params Transfer
variable {V : Type} [Fintype V] {p k q : ℕ} {G : Input V p k q}
  {x : Choice G} {w : Team x} {v : Visit w}

namespace Seed
variable (z : Seed v)

def fresh : Summary V p q :=
  ⟨z.r,.fresh,x.x.age+1,(v.Z none).ν (fstY q (2^p) (2^k)),z.record.D,z.screen,0⟩

lemma birth_paid :
    G.scale.clock.Paid (x.x.age+1) (insert z.r x.x.f.A).card 0
      (x.x.z.E + G.scale.clock.cp + G.scale.clock.σ) :=
  x.x.paid.birth_set z.new ((card_le_card x.x.cert).trans x.x.count)

include z in
lemma birth_age (hs : SizeScale p k q) : x.x.age+1 ≤ nloc p := by
  have hc : (insert z.r x.x.f.A).card ≤ t p := by
    apply (card_le_univ _).trans
    simpa only [Label,Role,Fintype.card_prod,Fintype.card_fin] using hs.roles
  have he : -1 ≤ x.x.z.E + G.scale.clock.cp + G.scale.clock.σ :=
    le_trans x.x.lower (le_trans (le_add_of_nonneg_right G.scale.clock.cp_nn)
      (le_add_of_nonneg_right G.scale.clock.pos.le))
  exact z.birth_paid.age hc (Nat.zero_le _) he

include z in
lemma new_energy (h : Limits p) {e : ℝ} (he : e ≤ (v.Z none).E + prom p k/2) :
    e + epsOne p ≤ x.x.z.E + prom p k := by
  have hs : (v.Z none).E ≤ x.x.z.E + Meeting.loss p := z.small
  exact h.grow (he.trans (add_le_add_left hs _))

lemma source_dom [Nonempty V] :
    z.fresh.base.dom (carryTwo p k) (x.x.z.ν x.S.sel) := by
  have h := v.centre_dom z.est (fstY q (2^p) (2^k))
  rw [source,ite_eq_left x.x.first] at h
  exact h

lemma fresh_global [Nonempty V] :
    z.fresh.base.dom (allShift p k (x.x.age+1)) G.π :=
  global_copy z.source_dom (x.x.all_ok x.S.sel_mem)

lemma earlier_keep (μ : Prob V) {r : ℝ} (h : μ.dom r z.ξ) :
    ∀ a, 0 < μ.w a → z.fresh.keep a :=
  preserve h z.good.2

lemma continuing [Nonempty V] (run : Run G) :
    z.Route z.fresh z.ξ z.ξ 0 (x.x.age+1) := by
  have ha := z.birth_age run.sz
  have hprice : sc p 220 ≤ stepCost p := by
    linarith only [run.small.bump,sc_pos p 220]
  refine ⟨le_rfl,Nat.le_succ_of_le ha,rfl,?_,price_nonneg _ _ _,le_rfl,?_,?_,?_,?_,?_⟩
  · exact Port.good_of_price ha z.fresh_global le_rfl (Nat.zero_le _)
      (price_nonneg p 0 (x.x.age+1))
  · rw [price_next]
    linarith only [hprice,price_nonneg p x.x.age z.fresh.age]
  · intro e he
    exact x.x.paid.promote_set z.new ((card_le_card x.x.cert).trans x.x.count)
      (z.new_energy run.small he)
  · intro μ hd
    exact ⟨old_fresh _ hd z.good.1, fun _ => z.earlier_keep μ hd⟩
  · intro μ hd
    have hstep := dom_via (dom_chain hd z.good.1) z.source_dom
      (show carryTwo p k + (rCost p k + 1) + carryTwo p k ≤ unitShift p k by
        unfold unitShift
        linarith only [r_le_shift p k,carryTwo_one p k,shiftPre_one p k])
    exact global_move hstep (x.x.all_ok x.S.sel_mem)
  · intro μ hd _
    exact ⟨hot_birth _ hd z.good.1,z.earlier_keep μ hd⟩

lemma approach (y : Park G) (h : y.x.f.port y.i = z.fresh) :
    y.x.f.hot ∧
    OnScreen z.fresh.base z.screen (shiftPost p k) y.left ∧
    OnScreen z.fresh.base z.screen (shiftPost p k) y.right := by
  have ht : (y.x.f.port y.i).kind = .fresh := (congrArg Port.kind h).trans rfl
  have hh : z.fresh ∈ y.x.f.need := ⟨y.i,y.active,h⟩
  have hy := (congrArg (fun s => y.S.sel ∈ s) y.x.future_eq).mp y.S.sel_mem
  have hl := ((y.x.density _).2.2 hy).2 z.fresh hh rfl
  have hr := (y.x.density _).2.1 _ rfl y.active
  rw [h] at hr
  refine ⟨⟨y.i,y.active,ht⟩,⟨dom_raise hl.1 ?_,hl.2⟩,⟨dom_raise hr.1 ?_,hr.2 rfl⟩⟩
  · linarith only [G.scale.hot y.x.age_le]
  · exact le_trans (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 10)) (G.scale.fresh y.x.age_le)


lemma reversed [Nonempty V] (run : Run G) (y : Park G) (h : y.x.f.port y.i = z.fresh) :
    z.Route y.face y.left y.right (y.face.allowance + sc p 220) (x.x.age+1+1) := by
  have ha := z.birth_age run.sz
  have hy := y.x.ports y.i y.active
  have hrole : y.face.role = z.r := hy.1.symm.trans (congrArg Port.role h)
  have hfirst : y.face.kind = .first := by
    change (if y.x.f.hot then Kind.first else Kind.joint) = _
    rw [ite_eq_left (z.approach y h).1]
  have hc := (y.x.costs _ y.active).2 y.S.sel y.S.sel_mem
  rw [h] at hc
  have hl : y.face.allowance ≤ priceBound p (x.x.age+1) y.face.age :=
    hc.trans_eq (price_comm _ _ _)
  have hn : 0 ≤ y.face.allowance :=
    y.x.cap_nonneg (y.x.old_inl _ y.active) y.S.sel_mem
  refine ⟨Nat.le_succ _,Nat.succ_le_succ ha,hrole,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact Port.good_of_price y.x.age_le (y.x.all_ok y.S.sel_mem) hn ha hl
  · exact hl.trans (price_mono p (Nat.le_succ _) le_rfl)
  · exact add_nonneg hn (sc_pos _ _).le
  · rw [price_next]
    linarith only [hl,run.small.bump,sc_pos p 220]
  · intro e he
    exact z.birth_paid.arrive (z.new_energy run.small he)
  · intro μ hm
    have hdom : y.left.dom 1 y.face.base := by
      apply dom_double
      intro a
      change (y.x.z.Q.marg _).w a ≤ 2 * (y.x.z.ν y.S.sel).w a
      have hx := (y.x.z.Q.marg y.S.sel).nn a
      have hr := y.x.z.good.refresh_rate
      change _ ≤ 2 * ((1-y.x.A.γ) * (y.x.z.Q.marg y.S.sel).w a +
        y.x.A.γ * (y.x.A.π y.S.sel).w a)
      nlinarith only [hx,hr.2,mul_nonneg hr.1.le ((y.x.A.π y.S.sel).nn a)]
    rw [oldOK,hfirst]
    exact ⟨old_first _ _ hm hdom, fun ef => by cases ef⟩
  · intro μ hm
    have hf := (y.x.density _).2.1 _ rfl y.active
    rw [h] at hf
    exact G.scale.first_future y.x.age_le hm hf.1 z.fresh_global
  · intro μ hm hf
    exact (y.not_fresh hf).elim

end Seed
end R3.Site

end

/-! A new side supplies a first-arrival trial for every compatible
sender. It is consequently safe to duplicate the outward summaries at
the time of promotion, without anticipating which copy will be used. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Site
open Params Transfer
variable {V : Type} [Fintype V] [Nonempty V] {p k q : ℕ} {G : Input V p k q}
  {x : Choice G} {w : Team x} {v : Visit w}

namespace Seed
variable (z : Seed v)

def message (run : Run G) : Birth G where
  face := z.fresh
  fresh := rfl
  ports := z.preserved
  reply := by
    intro y he
    obtain ⟨_,hν,hσ⟩ := z.approach y he
    have hd : y.x.f.gate y.i = z.record.D := by
      rw [Frame.gate, he]
      rfl
    have hp : 100 ≤ p := le_trans (by decide : 100 ≤ 1000) run.small.big
    have hs := y.sender_of_pre hp run.opt hd z.record.symm
    have hf := z.record.reverse y.left y.right y.face.screen y.face.allowance y.raw hν hσ hs
    obtain ⟨t,ht,hf'⟩ := (z.reversed run y he).installRoute run hf
    refine ⟨t,ht,?_⟩
    rw [hf']
    exact z.frame_need _

include z in
theorem use_message (run : Run G) : w.outcome := by
  obtain ⟨y,hy,hf⟩ := (z.continuing run).installRoute run z.record.forward
  refine Or.inr (Or.inr (Or.inl ⟨z.message run,rfl,z.preserved_sub,y,hy,?_⟩))
  rw [hf]
  exact (z.frame_need _).trans (Set.insert_subset_insert z.preserved_sub)

end Seed

theorem Visit.promote_call (v : Visit w) (run : Run G) (hg : v.Good)
    (he : OptEstimates p k (v.Z none)) : v.PromoteCall := by
  intro r hr screen ξ hs hd
  let z : Seed v := ⟨r,hr,screen,ξ,hs,hd,he,hg.1 none⟩
  exact z.use_message run

end R3.Site

end

/-!
The split for one level follows from the local tests and the transfer
inequalities. No copy of a role is charged to the global duration.
The conclusions are stated here with all outstanding inputs explicit.
-/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Site
open Params Transfer

variable {V : Type} [Fintype V] [Nonempty V] {p k q : ℕ} {G : Input V p k q}

structure TestsAt (p : ℕ) : Prop where
  opt : OptAt p
  compare : Pressure.ComparisonAt p
  insert : Pressure.InsertionAt p
  promote : Promotion.PromotionAt p
  cert : CertifiedAt p

structure TransfersAt (p : ℕ) : Prop where
  one : ∀ k : ℕ, 1 ≤ k → k < p →
    ∀ (I V : Type) [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]
      (A : OptProblem I V) (Z : OptResult A), Pre p k Z →
    ∀ α : I → ℝ, Rates p k A.future α →
      ∃ y ∈ A.future, Changed p Z y α (Z.E + Params.epsOne p)
  choose : ∀ k : ℕ, 1 ≤ k → k < p →
    ∀ (I V : Type) [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]
      (A : OptProblem I V) (Z : OptResult A), Pre p k Z →
    ∃ S : Sender Z.Q A.future, Valid p Z S ∧
      (Changed p Z S.sel A.α (Z.E - Params.epsDrop p) ∨
        S.acceptable A.old (centreLoss p))
  meet : ∀ k : ℕ, 1 ≤ k → k < p →
    ∀ (I V J : Type) [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V] [Fintype J]
      (M : Meeting p k I V J), M.success

theorem evaluate (hp : 10000 ≤ p) (run : Run G) (h : TestsAt p)
    (ht : TransfersAt p) : Evaluate G := by
  intro x w
  have hm := ht.meet k G.hk G.small _ _ _ (w.meeting run.sz)
  obtain ⟨v,hv⟩ := visit_of_success w run.sz hm
  rcases hv with ⟨j,hj⟩ | hg
  · exact v.lower run j hj
  have he (j : Option x.J) :=
    v.post j (hg.1 j) run.small.big h.opt run.small.bump
  exact v.check hp hg he (v.delivery (he none).2)
    (v.cheap_call run hg (fun j => (he j).2))
    (v.insert_call run hg (fun j => (he j).2))
    (v.promote_call run hg (he none).2)
    h.compare h.insert h.promote h.cert

theorem conditional_splitting (ht : ∀ᶠ p : ℕ in atTop, TransfersAt p)
    (h : ∀ᶠ p : ℕ in atTop, TestsAt p) : Splitting := by
  apply assemble
  filter_upwards [ht,h,start,limits,size_scale,commit_scale,eventually_ge_atTop 10000]
    with p tr tw hinit hl hs hc hp V _ _ k q g
  have run : Run g :=
    ⟨hl,hs k g.small.le q g.bound,hc,tw.opt,tr.one k g.hk g.small _ _⟩
  exact ⟨hinit V k q g,decide_of_sender (pre_bound g tw.opt) hl.bump
    (tr.choose k g.hk g.small _ _), evaluate hp run tw tr⟩

end R3.Site

end
