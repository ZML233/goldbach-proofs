import YesMetaZFC.Model.SetTheory.EM.BlueprintLongStandard
import YesMetaZFC.Model.SetTheory.EM.ReverseRealization

/-! # 实际带标记项行的反向读取 -/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {ω B α T : M.Domain}

/-- 固定一个嵌套项读取原项行在每个覆盖赋值下的值。 -/
structure Bl_row_read_d (ω c X B α T K H o p l w : M.Domain)
    (s : Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T) : Prop where
  covers : ∀ {f}, Bl_covers_d p w f → ∀ a, a ∈ s.ord_support →
    ∃ y, Rd_entry_d a.val y f
  value : ∀ {f Q}, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f Q H → Bl_covers_d p w f →
    ∀ e : ({a // M.mem a B} ⊕ {a // M.mem a α}) → M.Domain,
      (∀ b, e (.inl b) = b.val) →
      (∀ a y, Rd_entry_d a.val y f → e (.inr a) = y) →
      ∀ {x}, Ep_eval_d (kp_pair_l (ZF.modelsKP Z)) ω c X B o p l w f x →
        Wt_eval_d (kp_pair_l (ZF.modelsKP Z)) K e (St_realize_m (kp_pair_l (ZF.modelsKP Z)) s) x

theoremₛ Bl_code_d.row_read_l {ω c X R B α T K H o p l w C S D : M.Domain}
    (hw : M.IsOmega ω) (ne : o ≠ p) (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (tr : M.TransitiveSet X) (weak : Wsk_d (kp_pair_l (ZF.modelsKP Z)) ω c X B C S T D K)
    (BX : M.MemberSubset B X) (HX : M.MemberSubset H X)
    {s : Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T} (code : Bl_code_d Z o p l w s) :
    Bl_row_read_d Z ω c X B α T K H o p l w s := by
  refine ⟨fun h => (code.covers_l Z ne).mp h, ?_⟩
  intro f Q ff cover e bc oc x ev
  apply code.value_l Z hw ne src tr weak BX HX ff e bc _ ev
  intro a ha
  obtain_dep ⟨y, hy⟩ := (code.covers_l Z ne).mp cover a ha
  exact (oc a y hy).symm ▸ hy

private theoremₛ bl_default_term_l {c X R C S D K : M.Domain}
    (hw : M.IsOmega ω) (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (weak : Wsk_d (kp_pair_l (ZF.modelsKP Z)) ω c X B C S T D K) :
    ∃ s : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T), s.ord_support = [] ∧ ∀ e : ((({a : M.Domain // M.mem a B})) ⊕ (({a : M.Domain // M.mem a α}))) → M.Domain,
      Wt_eval_d (kp_pair_l (ZF.modelsKP Z)) K e (St_realize_m (kp_pair_l (ZF.modelsKP Z)) s) B := by
  obtain_dep ⟨⟨n, φ, fc, l, hc⟩, arity, same⟩ :=
    st_label_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw weak (.falsum : Formula 0 1) True.intro
  change n = 0 at arity
  subst n
  change HEq φ (.falsum : Formula 0 1) at same
  cases same
  obtain_dep ⟨a, i, li, cd⟩ := hc
  let L : St_label_m (kp_pair_l (ZF.modelsKP Z)) ω T := ⟨0, .falsum, fc, l, a, i, li, cd⟩
  let N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1
  let v : Fin 0 → N.Domain := Fin.elim0
  let b : N.Domain := ⟨B, weak.point⟩
  obtain_dep ⟨s, seq⟩ := wt_seq_exists_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) (fun j => (v j).val)
  obtain_dep ⟨zero, hz⟩ := num_exists_l (ZF.modelsKP Z) 0
  obtain_dep ⟨q, lq⟩ := (kp_pair_l (ZF.modelsKP Z)).total l.val s
  have hs := (weak.params s).mpr ⟨zero, num_mem_l Z.1 hw hz,
    seq.function_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) hz (fun j => (v j).property)⟩
  have hq := (weak.domain q).mpr ⟨l.val, l.property, s, hs, lq⟩
  have value := (cd.value_l (kp_pair_l (ZF.modelsKP Z)) Z hw src.1 b b v (fun _ => b) seq).mpr
    (Or.inr ⟨fun ⟨_, h⟩ => h.1, rfl⟩)
  have qb := (weak.value_l (kp_pair_l (ZF.modelsKP Z)) li lq).mpr ⟨hq, value⟩
  exact ⟨.app L 0 Fin.elim0, by simp [Wt_term_m.ord_support],
    fun _ => ⟨fun j => (v j).val, s, q, fun j => Fin.elim0 j, seq, lq, qb⟩⟩

private theoremₛ bl_instantiated_word_l {n : Nat} {a v : Fin n → M.Domain}
    {o p w f s : M.Domain} (word : Wt_seq_d (kp_pair_l (ZF.modelsKP Z)) a w) (rel : M.IsSetRelation (kp_pair_l (ZF.modelsKP Z)) s)
    (inst : Ep_inst_d o p w f s)
    (slots : ∀ i y, Ep_read_d o p f (a i) y ↔ v i = y) :
    Wt_seq_d (kp_pair_l (ZF.modelsKP Z)) v s := by
  refine ⟨rel, fun i y => (inst i y).trans ⟨?_, ?_⟩⟩
  · rintro ⟨b, ib, by₀⟩
    obtain ⟨j, nj, rfl⟩ := (word.entries i b).mp ib
    exact ⟨j, nj, (slots j y).mp by₀⟩
  · rintro ⟨j, nj, jy⟩
    exact ⟨a j, (word.entries i _).mpr ⟨j, nj, rfl⟩, (slots j y).mpr jy⟩

variable {c X R C S D K H o p B₀ A W l w : M.Domain}
  (hw : M.IsOmega ω) (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tr : M.TransitiveSet X)
  (weak : Wsk_d (kp_pair_l (ZF.modelsKP Z)) ω c X B C S T D K)
  (BX : M.MemberSubset B X) (HX : M.MemberSubset H X)
  (abc : Ep_alphabet_d α B₀ A o p)
  (base : ∀ b, M.mem b B₀ → M.mem b B ∨ b = B)

include hw src tr weak BX HX abc base in
/-- 标准自然数给出有限参数词和公式根行。默认点 B 由零元项给出。 -/
theoremₛ bl_row_decode_l (standard : Omega_std_d ω)
    (words : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω A W) (lT : M.mem l T) (wW : M.mem w W) :
    ∃ s : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T), Bl_row_read_d Z ω c X B α T K H o p l w s := by
  obtain_dep ⟨n, hn, fn⟩ := (words w).mp wW
  obtain_dep ⟨m, nm⟩ := standard n hn
  obtain_dep ⟨a, ha, i, hi, li⟩ := (weak.labels l).mp lT
  obtain_dep ⟨len, P, r, form⟩ := (weak.codes a).mp ha
  have rω := hw.transitive (ZF.modelsKP Z) len form.2.1.1 r form.2.2
  obtain_dep ⟨k, kr⟩ := standard r rω
  obtain_dep ⟨letters, word, inside⟩ := wt_seq_decode_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) nm fn
  obtain_dep ⟨b0, empty, default⟩ := bl_default_term_l Z (α := α) hw src weak
  obtain_dep ⟨d, t, decode⟩ := st_wsk_term_l Z (G := Fin m) hw src tr weak form hi nm kr
  let tag (a : M.Domain) : (((({a : M.Domain // M.mem a B})) ⊕ (({a : M.Domain // M.mem a α}))) ⊕ Unit) → Prop
    | .inl (.inl b) => KPair_d M a o b.val
    | .inl (.inr j) => KPair_d M a p j.val
    | .inr _ => KPair_d M a o B
  obtain_dep ⟨b, tb⟩ := wt_collect_l (fun j : Fin m => show ∃ g, tag (letters j) g from by
    rcases (abc.read _).mp (inside j) with ⟨x, hx, code⟩ | ⟨a, ha, code⟩
    · rcases base x hx with hx | rfl
      · exact ⟨.inl (.inl ⟨x, hx⟩), code⟩
      · exact ⟨.inr (), code⟩
    · exact ⟨.inl (.inr ⟨a, ha⟩), code⟩)
  let arg : ((({a : M.Domain // M.mem a B})) ⊕ (({a : M.Domain // M.mem a α}))) ⊕ Unit → (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T) := Sum.elim Wt_term_m.gen (fun _ => b0)
  let args : Fin m → (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T) := arg ∘ b
  let s : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T) := .app t (m+1) (Fin.lastCases (.app d 0 Fin.elim0) args)
  have uses (j : Fin m) {a : ({a : M.Domain // M.mem a α})} (hj : b j = .inl (.inr a)) : Bl_uses_d p w a.val := by
    obtain_dep ⟨v, nv⟩ := num_exists_l (ZF.modelsKP Z) j.val
    have h : tag (letters j) (.inl (.inr a)) := hj ▸ tb j
    exact ⟨v, letters j, (word.entries v _).mpr ⟨j, nv, rfl⟩, h⟩
  have supported {a : ({a : M.Domain // M.mem a α})} (ha : a ∈ s.ord_support) : Bl_uses_d p w a.val := by
    let ts : Fin (m+1) → (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T) := Fin.lastCases (.app d 0 Fin.elim0) args
    change a ∈ (List.ofFn fun i => (ts i).ord_support).flatten at ha
    obtain ⟨L, hL, ha⟩ := List.mem_flatten.mp ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hL
    revert ha
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [ts, Wt_term_m.ord_support]
    · simp only [ts, Fin.lastCases_castSucc]
      cases hj : b j with
      | inl g =>
        cases g with
        | inl x => simp [args, arg, hj, Wt_term_m.ord_support]
        | inr δ =>
          intro ha
          have e : a = δ := by simpa [args, arg, hj, Wt_term_m.ord_support] using ha
          exact uses j (e.symm ▸ hj)
      | inr z => simp [args, arg, hj, empty]
  refine ⟨s, fun hf a ha => hf a.val (supported ha), ?_⟩
  intro f Q ff hf e bc oc x ev
  obtain_dep ⟨v, q, rel, inst, qv, choice⟩ := ev
  have value := (wsk_choice_decode_l (kp_pair_l (ZF.modelsKP Z)) li qv).mp choice
  have hx : M.mem x X := value.elim And.left (fun h => h.2 ▸ weak.point)
  let read : ((({a : M.Domain // M.mem a B})) ⊕ (({a : M.Domain // M.mem a α}))) ⊕ Unit → M.Domain := Sum.elim e (fun _ => B)
  let vals : Fin m → M.Domain := read ∘ b
  have slot (j : Fin m) (y : M.Domain) : Ep_read_d o p f (letters j) y ↔ vals j = y := by
    have fixed (z : M.Domain) (h₀ : KPair_d M (letters j) o z) :
        Ep_read_d o p f (letters j) y ↔ z = y :=
      ⟨fun h => h.elim (fun hy => (kpair_injective_l M h₀ hy).2)
        (fun ⟨_, h', _⟩ => (abc.distinct (kpair_injective_l M h₀ h').1).elim),
        fun h => Or.inl (h ▸ h₀)⟩
    cases hj : b j with
    | inl g =>
      cases g with
      | inl b₁ =>
        have h₀ : tag (letters j) (.inl (.inl b₁)) := hj ▸ tb j
        simpa [vals, read, hj, bc] using fixed b₁.val h₀
      | inr δ =>
        have h₀ : tag (letters j) (.inl (.inr δ)) := hj ▸ tb j
        have eq : vals j = e (.inr δ) := by simp [vals, read, hj]
        rw [eq]
        constructor
        · rintro (h' | ⟨a, h', ay⟩)
          · exact (abc.distinct (kpair_injective_l M h' h₀).1).elim
          · exact oc δ y ((kpair_injective_l M h' h₀).2 ▸ ay)
        · intro ey
          obtain_dep ⟨z, dz⟩ := hf _ (uses j hj)
          exact Or.inr ⟨δ.val, h₀, ((oc δ z dz).symm.trans ey) ▸ dz⟩
    | inr z =>
      have h₀ : tag (letters j) (.inr z) := hj ▸ tb j
      simpa [vals, read, hj] using fixed B h₀
  have vX (j : Fin m) : M.mem (vals j) X := by
    cases hj : b j with
    | inl g =>
      cases g with
      | inl b₁ => simpa [vals, read, hj, bc] using BX _ b₁.property
      | inr δ =>
        obtain_dep ⟨y, hy⟩ := hf _ (uses j hj)
        have eq : vals j = y := by simpa [vals, read, hj] using oc δ y hy
        exact eq.symm ▸ HX y (ff.output_mem_of_pairMember hy)
    | inr z => simpa [vals, read, hj] using weak.point
  have seq := bl_instantiated_word_l Z word rel inst slot
  obtain_dep ⟨xs, vs, pr, sub, hvs, hp, px⟩ := decode vals id vX hx seq value
  change Wt_eval_d (kp_pair_l (ZF.modelsKP Z)) K e (St_realize_m (kp_pair_l (ZF.modelsKP Z)) (.app t (m+1)
    (Fin.lastCases (.app d 0 Fin.elim0) args))) x
  refine ⟨xs, vs, pr, ?_, hvs, hp, px⟩
  intro j
  have valueAt := sub j
  revert valueAt
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [Fin.lastCases_last]
    intro h
    obtain_dep ⟨rs, rs₀, q₀, _, p₀, cq, vx⟩ := h
    exact ⟨rs, rs₀, q₀, fun j => Fin.elim0 j, p₀, cq, vx⟩
  · simp only [Fin.lastCases_castSucc, St_realize_m, Wt_eval_d]
    intro h
    change xs i.castSucc = vals i at h
    rw [h]
    cases hi : b i with
    | inl g => simp [args, arg, vals, read, hi, St_realize_m, Wt_eval_d]
    | inr z => simpa [args, arg, vals, read, hi] using default e

end YesMetaZFC.SetTheory.Internal
