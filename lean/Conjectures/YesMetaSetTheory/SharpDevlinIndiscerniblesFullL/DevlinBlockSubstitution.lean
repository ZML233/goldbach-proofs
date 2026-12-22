import Conjectures.YesMetaSetTheory.SharpDevlinIndiscernibleCollapseCofinality.DevlinIndiscernibleTruth
import Conjectures.YesMetaSetTheory.SharpMeasuredRealNotConstructible.EMLimitSupport

/-! # 原不可分辨元上的有限项代入 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M N : Structure.{u}} {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M}
variable {ω T : M.Domain}

/-- On two original tuples, the same finite substitutions by standard terms
    preserve arbitrary closed truth about the outputs. The common default is
    bound by the empty-set formula in the original language. -/
theoremₛ sharp_devlin_compare_outputs_l (ext : Extensional N) {H : N.Domain → Prop}
    (ind : SharpTupleIndiscernible_d H) (b : N.Domain) (empty : ∀ x, ¬ N.mem x b)
    {d k m : Nat} (a a' : Fin d → N.Domain)
    (ha : ∀ i, H (a i)) (ha' : ∀ i, H (a' i))
    (ia : ∀ i j, i < j → N.mem (a i) (a j)) (ia' : ∀ i j, i < j → N.mem (a' i) (a' j))
    (args : Fin m → Fin k → Fin d) (terms : Fin m → Wt_term_m (Fin k) (St_label_m I ω T))
    (y y' : Fin m → N.Domain)
    (value : ∀ i, St_term_native_d I (a ∘ args i) b (terms i) (y i))
    (value' : ∀ i, St_term_native_d I (a' ∘ args i) b (terms i) (y' i))
    (φ : Formula 1 m) (closed : φ.FreeClosed) (z : N.Domain) :
    Formula.satisfies (⟨y, fun _ => z⟩ : Env N m) φ ↔
      Formula.satisfies (⟨y', fun _ => z⟩ : Env N m) φ := by
  let body (q : Nat) (p : Fin d → Term q) (w : Fin (m + 1) → Term q) : Formula 1 q :=
    .conj (Formula.isEmpty (w 0))
      (.conj (st_conj_m fun i => pure_raise_m
        (st_term_m I (terms i) (p ∘ args i) (w 0) (w i.succ)))
        (φ.bind (fun i => w i.succ)))
  let ψ : Formula 1 d := st_bind_m (m + 1) body
  have ψc : ψ.FreeClosed := st_bind_closed_l body (fun q p w hp hw =>
    ⟨Formula.isEmpty_freeClosed _ (hw 0),
      st_conj_closed_l _ (fun i => pure_raise_closed_l _
        (st_term_closed_l I (terms i) _ _ _ (fun j => hp (args i j)) (hw 0) (hw i.succ))),
      (Definitional.Formula.freeClosed_bind_iff_of_closed _ (fun i => hw i.succ) φ).mpr closed⟩)
  have read (c : Fin d → N.Domain) (v : Fin m → N.Domain)
      (values : ∀ i, St_term_native_d I (c ∘ args i) b (terms i) (v i)) :
      Formula.satisfies (⟨c, fun _ => b⟩ : Env N d) ψ ↔
        Formula.satisfies (⟨v, fun _ => z⟩ : Env N m) φ := by
    let ρ : Env N d := ⟨c, fun _ => b⟩
    let P (w : Fin (m + 1) → N.Domain) : Prop :=
      (∀ x, ¬ N.mem x (w 0)) ∧
      (∀ i, St_term_native_d I (c ∘ args i) (w 0) (terms i) (w i.succ)) ∧
      Formula.satisfies (⟨fun i => w i.succ, fun _ => z⟩ : Env N m) φ
    have bound : Formula.satisfies ρ ψ ↔ ∃ w, P w := by
      apply st_bind_sat_l ρ body P
      intro q η p w hp _
      change Formula.satisfies η (.conj _ _) ↔ _
      rw [Formula.satisfies_conj_iff, Formula.satisfies_conj_iff]
      refine and_congr (Formula.satisfies_isEmpty_iff η _) (and_congr ?_ ?_)
      · refine (st_conj_sat_l η _).trans (forall_congr' fun i =>
          (pure_raise_sat_l _ η).trans ((st_term_native_sat_l I ext (terms i) η _ _ _).trans ?_))
        have same : (fun j => ((p ∘ args i) j).eval η) = c ∘ args i :=
          funext fun j => hp (args i j)
        exact same ▸ Iff.rfl
      · exact (Formula.satisfies_bind η _ φ).trans (Formula.closed_env_l φ closed rfl)
    refine bound.trans ⟨?_, ?_⟩
    · rintro ⟨w, he, hv, truth⟩
      have e : w 0 = b := ext.eq_of_same_members _ _ (fun x => iff_of_false (he x) (empty x))
      have same : (fun i : Fin m => w i.succ) = v := by
        funext i
        exact sharp_term_unique_l _ b (terms i) (e ▸ hv i) (values i)
      exact (Formula.closed_env_l φ closed same).mp truth
    · intro truth
      let w : Fin (m + 1) → N.Domain := Fin.cases (motive := fun _ => N.Domain) b v
      refine ⟨w, ?_⟩
      simpa only [P, w, Fin.cases_zero, Fin.cases_succ] using And.intro empty (And.intro values truth)
  exact (read a y value).symm.trans
    ((ind a a' ha ha' ia ia' ψ ψc b).trans (read a' y' value'))

private abbrev sharp_devlin_slot_m {m n : Nat} (i : Fin m) (j : Fin (n + 1)) :
    Fin ((n + 1) * m) :=
  ⟨(n + 1) * i.val + j.val,
    Nat.lt_of_lt_of_le
      (by
        rw [Nat.mul_succ]
        exact Nat.add_lt_add_left j.isLt _)
      (Nat.mul_le_mul_left _ (Nat.succ_le_of_lt i.isLt))⟩

private abbrev sharp_devlin_row_m {m n : Nat} (i : Fin ((n + 1) * m)) : Fin m :=
  ⟨i.val / (n + 1), Nat.div_lt_of_lt_mul i.isLt⟩

private abbrev sharp_devlin_col_m {m n : Nat} (i : Fin ((n + 1) * m)) : Fin (n + 1) :=
  ⟨i.val % (n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩

private theoremₛ sharp_devlin_slot_row_l {m n : Nat} (i : Fin m) (j : Fin (n + 1)) :
    sharp_devlin_row_m (sharp_devlin_slot_m i j) = i := by
  apply Fin.ext
  change ((n + 1) * i.val + j.val) / (n + 1) = i.val
  rw [Nat.add_comm, Nat.add_mul_div_left _ _ (Nat.succ_pos _), Nat.div_eq_of_lt j.isLt, Nat.zero_add]

private theoremₛ sharp_devlin_slot_col_l {m n : Nat} (i : Fin m) (j : Fin (n + 1)) :
    sharp_devlin_col_m (sharp_devlin_slot_m i j) = j := by
  apply Fin.ext
  change ((n + 1) * i.val + j.val) % (n + 1) = j.val
  rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt j.isLt]

private theoremₛ sharp_devlin_flat_order_l {m n : Nat} {a : Fin m → Fin (n + 1) → N.Domain}
    (within : ∀ i j k, j < k → N.mem (a i j) (a i k))
    (between : ∀ i j, i < j → ∀ k l, N.mem (a i k) (a j l)) :
    ∀ p q : Fin ((n + 1) * m), p < q →
      N.mem (a (sharp_devlin_row_m p) (sharp_devlin_col_m p))
        (a (sharp_devlin_row_m q) (sharp_devlin_col_m q)) := by
  intro p q pq
  have rows : (sharp_devlin_row_m p).val ≤ (sharp_devlin_row_m q).val :=
    Nat.div_le_div_right (Nat.le_of_lt pq)
  rcases Nat.eq_or_lt_of_le rows with same | lt
  · have eq : sharp_devlin_row_m p = sharp_devlin_row_m q := Fin.ext same
    have cols : sharp_devlin_col_m p < sharp_devlin_col_m q := by
      change p.val % (n + 1) < q.val % (n + 1)
      have left := Nat.div_add_mod p.val (n + 1)
      have right := Nat.div_add_mod q.val (n + 1)
      change p.val / (n + 1) = q.val / (n + 1) at same
      rw [same] at left
      change p.val < q.val at pq
      omega
    rw [← eq]
    exact within _ _ _ cols
  · exact between _ _ lt _ _

/-- On any two tuples of separated input blocks, the corresponding values of
    one fixed term with corresponding prefixes have the same finite type. -/
theoremₛ sharp_devlin_compare_blocks_l {C : M.Domain} {hn : Nonempty {x // M.mem x C}}
    (ext : Extensional (rt_model_l C hn)) {H : (rt_model_l C hn).Domain → Prop}
    (ind : SharpTupleIndiscernible_d H) (b : (rt_model_l C hn).Domain)
    (empty : ∀ x, ¬ (rt_model_l C hn).mem x b)
    {r n m : Nat} (head head' : Fin r → (rt_model_l C hn).Domain)
    (a a' : Fin m → Fin (n + 1) → (rt_model_l C hn).Domain)
    (hh : ∀ i, H (head i)) (hh' : ∀ i, H (head' i)) (ha : ∀ i j, H (a i j)) (ha' : ∀ i j, H (a' i j))
    (ih : ∀ i j, i < j → M.mem (head i).val (head j).val)
    (ih' : ∀ i j, i < j → M.mem (head' i).val (head' j).val)
    (ia : ∀ i j k, j < k → M.mem (a i j).val (a i k).val)
    (ia' : ∀ i j k, j < k → M.mem (a' i j).val (a' i k).val)
    (before : ∀ i j k, M.mem (head i).val (a j k).val)
    (before' : ∀ i j k, M.mem (head' i).val (a' j k).val)
    (sep : ∀ i j, i < j → ∀ k l, M.mem (a i k).val (a j l).val)
    (sep' : ∀ i j, i < j → ∀ k l, M.mem (a' i k).val (a' j l).val)
    (t : Wt_term_m (Fin (r + (n + 1))) (St_label_m I ω T))
    (y y' : Fin m → (rt_model_l C hn).Domain)
    (vy : ∀ i, St_term_native_d I (Fin.addCases head (a i)) b t (y i))
    (vy' : ∀ i, St_term_native_d I (Fin.addCases head' (a' i)) b t (y' i))
    (φ : Formula 1 m) (closed : φ.FreeClosed) (z : (rt_model_l C hn).Domain) :
    Formula.satisfies (⟨y, fun _ => z⟩ : Env (rt_model_l C hn) m) φ ↔
      Formula.satisfies (⟨y', fun _ => z⟩ : Env (rt_model_l C hn) m) φ := by
  let L := rt_model_l C hn
  let d := (n + 1) * m
  let flat (s : Fin m → Fin (n + 1) → L.Domain) (i : Fin d) :=
    s (sharp_devlin_row_m i) (sharp_devlin_col_m i)
  let join (p : Fin r → L.Domain) (s : Fin m → Fin (n + 1) → L.Domain) : Fin (r + d) → L.Domain :=
    Fin.addCases p (flat s)
  let args (i : Fin m) : Fin (r + (n + 1)) → Fin (r + d) :=
    Fin.addCases (fun j => j.castAdd d) (fun j => (sharp_devlin_slot_m i j).natAdd r)
  have read (p : Fin r → L.Domain) (s : Fin m → Fin (n + 1) → L.Domain) (i : Fin m) :
      join p s ∘ args i = Fin.addCases p (s i) := by
    funext j
    refine Fin.addCases (motive := fun q => (join p s ∘ args i) q = Fin.addCases p (s i) q) ?_ ?_ j
    · intro k
      simp only [join, args, Function.comp_apply, Fin.addCases_left]
    · intro k
      simp only [join, args, flat, Function.comp_apply, Fin.addCases_right,
        sharp_devlin_slot_row_l, sharp_devlin_slot_col_l]
  have inH (p : Fin r → L.Domain) (hp : ∀ i, H (p i)) (s : Fin m → Fin (n + 1) → L.Domain)
      (hs : ∀ i j, H (s i j)) (i : Fin (r + d)) : H (join p s i) := by
    refine Fin.addCases (motive := fun q => H (join p s q)) ?_ ?_ i
    · intro j
      simpa only [join, Fin.addCases_left] using hp j
    · intro j
      simpa only [join, Fin.addCases_right, flat] using hs (sharp_devlin_row_m j) (sharp_devlin_col_m j)
  exact sharp_devlin_compare_outputs_l ext ind b empty (join head a) (join head' a')
    (inH head hh a ha) (inH head' hh' a' ha')
    (sharp_em_join_order_l ih (sharp_devlin_flat_order_l (N := L) ia sep)
      (fun i j => before i (sharp_devlin_row_m j) (sharp_devlin_col_m j)))
    (sharp_em_join_order_l ih' (sharp_devlin_flat_order_l (N := L) ia' sep')
      (fun i j => before' i (sharp_devlin_row_m j) (sharp_devlin_col_m j)))
    args (fun _ => t) y y' (fun i => (read head a i).symm ▸ vy i) (fun i => (read head' a' i).symm ▸ vy' i)
    φ closed z

end YesMetaZFC.SetTheory.InnerModel
