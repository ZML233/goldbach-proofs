import Conjectures.YesMetaSetTheory.SharpNondomesticActiveMeasureRows.TopExtenderPredicate
import YesMetaZFC.SetTheory.LargeCardinal.Extender.LocalRead

/-! # 源内顶扩张子图的识别

若测度图属于载体，配对测试可在源内用这张图的单参数公式读取。
带顶谓词的旧箭头于是搬运刻画整张图的公式。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private noncomputable def nd_top_owned_atoms_m : Formula 1 5 :=
  .conj (kpair0_m (.bound 3) (.bound 2) (.bound 1))
    (.conj (rd_entry0_m (.bound 2) .newest (.bound 4)) (.mem (.bound 1) .newest))

private theorem nd_top_owned_atoms_delta_l : nd_top_owned_atoms_m.IsDelta0 :=
  .conj (kpair0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.mem ..))

private theorem nd_top_owned_atoms_closed_l : nd_top_owned_atoms_m.FreeClosed :=
  ⟨kpair0_m_freeClosed _ _ _ rfl rfl rfl, rd_entry0_m_freeClosed _ _ _ rfl rfl rfl, rfl, rfl⟩

private def nd_top_owned_hits_m (φ : Formula 1 5) : Formula 1 2 :=
  .existsE (.existsE (.existsE φ))

private noncomputable def nd_top_owned_trace_m : Formula 1 1 :=
  .forallE (.iff (.mem .newest .newest) (nd_top_owned_hits_m (pr_base_m nd_top_owned_atoms_m)))

private theorem nd_top_owned_trace_closed_l : nd_top_owned_trace_m.FreeClosed :=
  ⟨⟨rfl, rfl⟩, pr_base_closed_l _ nd_top_owned_atoms_closed_l⟩

include Z in
private theoremₛ nd_top_owned_atoms_sat_l (ρ : Env M 5) :
    Formula.satisfies ρ nd_top_owned_atoms_m ↔
      KPair_d M (ρ.bound 3) (ρ.bound 2) (ρ.bound 1) ∧
      Rd_entry_d (ρ.bound 2) (ρ.bound 0) (ρ.bound 4) ∧ M.mem (ρ.bound 1) (ρ.bound 0) := by
  simp only [nd_top_owned_atoms_m, Formula.satisfies_conj_iff, kpair0_sat_l Z.1,
    rd_entry0_sat_l Z.1, Formula.satisfies_mem_iff] <;> rfl

private theoremₛ nd_top_owned_witness_l {X F p : M.Domain}
    (tx : M.TransitiveSet X) (pX : M.mem p X) (fX : M.mem F X) :
    (∃ a B U : {x : M.Domain // M.mem x X},
      KPair_d M p a.val B.val ∧ Rd_entry_d a.val U.val F ∧ M.mem B.val U.val) ↔
    ∃ a B U, KPair_d M p a B ∧ Rd_entry_d a U F ∧ M.mem B U := by
  constructor
  · rintro ⟨a, B, U, tag, row, hit⟩
    exact ⟨a.val, B.val, U.val, tag, row, hit⟩
  · rintro ⟨a, B, U, tag, row, hit⟩
    have ab := tag.mem_l M tx pX
    exact ⟨⟨a, ab.1⟩, ⟨B, ab.2⟩, ⟨U, (rd_entry_transitive_l tx fX row).2⟩, tag, row, hit⟩

private def nd_top_owned_env {U : Structure.{u}} (p F : U.Domain) : Env U 2 :=
  ⟨Fin.cases p (fun _ => F), fun _ => p⟩

private theoremₛ nd_top_owned_hits_sat_l {c X R F p}
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tx : M.TransitiveSet X) (pX : M.mem p X) (fX : M.mem F X) :
    Formula.satisfies (nd_top_owned_env (U := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) mx.1.2.1) ⟨p, pX⟩ ⟨F, fX⟩)
      (nd_top_owned_hits_m nd_top_owned_atoms_m) ↔
    ∃ a B U, KPair_d M p a B ∧ Rd_entry_d a U F ∧ M.mem B U := by
  have atom (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) mx.1.2.1) 5) :
      Formula.satisfies ρ nd_top_owned_atoms_m ↔ KPair_d M (ρ.bound 3).val (ρ.bound 2).val (ρ.bound 1).val ∧
        Rd_entry_d (ρ.bound 2).val (ρ.bound 0).val (ρ.bound 4).val ∧ M.mem (ρ.bound 1).val (ρ.bound 0).val :=
    (smem_delta_image_l (kp_pair_l (ZF.modelsKP Z)) mx tx nd_top_owned_atoms_delta_l ρ).trans
      (nd_top_owned_atoms_sat_l Z (image_env_l Subtype.val ρ))
  simp only [nd_top_owned_hits_m, Formula.satisfies_exists_iff, atom]
  exact nd_top_owned_witness_l tx pX fX

private theoremₛ nd_top_owned_trace_sat_l {c X A R F}
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R) (tx : M.TransitiveSet X) (fX : M.mem F X) :
    Formula.satisfies (⟨fun _ => ⟨F, fX⟩, fun _ => ⟨F, fX⟩⟩ :
      Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) sx.1.2.1) 1) nd_top_owned_trace_m ↔ Nd_top_predicate_d X F A := by
  let U := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) sx.1.2.1
  have atom (ρ : Env U 5) :
      Formula.satisfies ρ (pr_base_m nd_top_owned_atoms_m) ↔
        KPair_d M (ρ.bound 3).val (ρ.bound 2).val (ρ.bound 1).val ∧
        Rd_entry_d (ρ.bound 2).val (ρ.bound 0).val (ρ.bound 4).val ∧ M.mem (ρ.bound 1).val (ρ.bound 0).val :=
    (pr_base_sat_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) sx tx ρ nd_top_owned_atoms_m nd_top_owned_atoms_delta_l).trans
      (nd_top_owned_atoms_sat_l Z (pr_env_l (kp_pair_l (ZF.modelsKP Z)) (hs := sx) ρ))
  have mark (ρ : Env U 2) : Formula.satisfies ρ (.mem .newest .newest) ↔ M.mem (ρ.bound 0).val A :=
    (Formula.satisfies_mem_iff ..).trans (spred_read_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) sx (ρ.bound 0).val (ρ.bound 0).val).1
  have read : Formula.satisfies (⟨fun _ => ⟨F, fX⟩, fun _ => ⟨F, fX⟩⟩ : Env U 1)
      nd_top_owned_trace_m ↔ ∀ p : U.Domain, M.mem p.val A ↔
        ∃ a B V : U.Domain, KPair_d M p.val a.val B.val ∧ Rd_entry_d a.val V.val F ∧ M.mem B.val V.val := by
    simp only [nd_top_owned_trace_m, nd_top_owned_hits_m, Formula.satisfies_forall_iff,
      Formula.satisfies_iff_iff, Formula.satisfies_exists_iff, mark, atom] <;> rfl
  refine read.trans ⟨?_, ?_⟩
  · intro h p
    refine ⟨fun hp => ⟨sx.2.1 p hp, (nd_top_owned_witness_l tx (sx.2.1 p hp) fX).mp
      ((h ⟨p, sx.2.1 p hp⟩).mp hp)⟩, ?_⟩
    rintro ⟨pX, test⟩
    exact (h ⟨p, pX⟩).mpr ((nd_top_owned_witness_l tx pX fX).mpr test)
  · intro h p
    exact (h p.val).trans ((and_iff_right p.property).trans (nd_top_owned_witness_l tx p.property fX).symm)

/-- 实际源内图的像在全部目标测试上定义目标的旧主动谓词。 -/
theoremₛ nd_top_owned_trace_image_l {ω X A Y B f F F'}
    (hw : M.IsOmega ω) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (active : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X A Y B f) (ff : Rd_entry_d F F' f)
    (trace : Nd_top_predicate_d X F A) : Nd_top_predicate_d Y F' B := by
  obtain_dep ⟨c, R, d, S, sx, sy, map⟩ := active
  have fX := map.1.1.input_mem_of_pairMember ff
  have fY := map.1.1.output_mem_of_pairMember ff
  have move := smap_source_l (kp_pair_l (ZF.modelsKP Z)) Z hw sx.1 sy.1 map nd_top_owned_trace_m nd_top_owned_trace_closed_l
    ⟨fun _ => ⟨F, fX⟩, fun _ => ⟨F, fX⟩⟩ ⟨fun _ => ⟨F', fY⟩, fun _ => ⟨F', fY⟩⟩ (fun _ => ff)
  exact (nd_top_owned_trace_sat_l Z sy ty fY).mp (move.mp ((nd_top_owned_trace_sat_l Z sx tx fX).mpr trace))

/-- 纯隶属入腿搬运源内测度图的有限支撑查询。 -/
theoremₛ Smap_d.top_owned_test_l {ω c X R d Y S f F F' p q}
    (hw : M.IsOmega ω) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y f) (ff : Rd_entry_d F F' f) (pq : Rd_entry_d p q f) :
    (∃ a B U, KPair_d M p a B ∧ Rd_entry_d a U F ∧ M.mem B U) ↔
    ∃ a B U, KPair_d M q a B ∧ Rd_entry_d a U F' ∧ M.mem B U := by
  have fX := map.1.1.input_mem_of_pairMember ff
  have fY := map.1.1.output_mem_of_pairMember ff
  have pX := map.1.1.input_mem_of_pairMember pq
  have qY := map.1.1.output_mem_of_pairMember pq
  have move := smap_source_l (kp_pair_l (ZF.modelsKP Z)) Z hw mx.1 my.1 map (nd_top_owned_hits_m nd_top_owned_atoms_m)
    nd_top_owned_atoms_closed_l (nd_top_owned_env ⟨p, pX⟩ ⟨F, fX⟩)
    (nd_top_owned_env ⟨q, qY⟩ ⟨F', fY⟩) (Fin.cases pq (fun _ => ff))
  exact (nd_top_owned_hits_sat_l Z mx tx pX fX).symm.trans
    (move.trans (nd_top_owned_hits_sat_l Z my ty qY fY))

private noncomputable def nd_top_nonempty_rows_m : Formula 1 1 :=
  .forallE (.forallE (.imp (rd_entry0_m (.bound 1) .newest (.bound 2))
    (.existsE (.mem .newest (.bound 1)))))

private theorem nd_top_nonempty_rows_closed_l : nd_top_nonempty_rows_m.FreeClosed :=
  ⟨rd_entry0_m_freeClosed _ _ _ rfl rfl rfl, rfl, rfl⟩

private theoremₛ nd_top_nonempty_rows_sat_l {c X R F}
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tx : M.TransitiveSet X) (fX : M.mem F X) :
    Formula.satisfies (⟨fun _ => ⟨F, fX⟩, fun _ => ⟨F, fX⟩⟩ :
      Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) mx.1.2.1) 1) nd_top_nonempty_rows_m ↔
      ∀ a U, Rd_entry_d a U F → ∃ B, M.mem B U := by
  let N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) mx.1.2.1
  have mem {n} (ρ : Env N n) (x y : Term n) :
      Formula.satisfies ρ (.mem x y) ↔ M.mem (x.eval ρ).val (y.eval ρ).val :=
    (Formula.satisfies_mem_iff ..).trans (smem_member_l (kp_pair_l (ZF.modelsKP Z)) mx.1 mx.2 _ _)
  have entry {n} (ρ : Env N n) (x y G : Term n) :
      Formula.satisfies ρ (rd_entry0_m x y G) ↔ Rd_entry_d (x.eval ρ).val (y.eval ρ).val (G.eval ρ).val := by
    have eval (t : Term n) : t.eval (image_env_l Subtype.val ρ) = (t.eval ρ).val := by cases t <;> rfl
    simpa only [eval] using
      (smem_delta_image_l (kp_pair_l (ZF.modelsKP Z)) mx tx (rd_entry0_delta_l ..) ρ).trans (rd_entry0_sat_l Z.1 ..)
  have read : Formula.satisfies (⟨fun _ => ⟨F, fX⟩, fun _ => ⟨F, fX⟩⟩ : Env N 1)
      nd_top_nonempty_rows_m ↔ ∀ a U : N.Domain, Rd_entry_d a.val U.val F → ∃ B : N.Domain, M.mem B.val U.val := by
    simp only [nd_top_nonempty_rows_m, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      Formula.satisfies_exists_iff, mem, entry, Definitional.Term.eval_newest] <;> rfl
  refine read.trans ⟨?_, ?_⟩
  · intro h a U row
    obtain ⟨ha, hu⟩ := rd_entry_transitive_l tx fX row
    obtain_dep ⟨B, yes⟩ := h ⟨a, ha⟩ ⟨U, hu⟩ row
    exact ⟨B.val, yes⟩
  · intro h a U row
    obtain_dep ⟨B, yes⟩ := h a.val U.val row
    exact ⟨⟨B, tx U.val U.property B yes⟩, yes⟩

/-- 纯隶属图搬运源内测度图每一行的非空性。 -/
theoremₛ Smap_d.top_owned_nonempty_rows_l {ω c X R d Y S f F F'}
    (hw : M.IsOmega ω) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y f) (ff : Rd_entry_d F F' f)
    (rows : ∀ a U, Rd_entry_d a U F → ∃ B, M.mem B U) :
    ∀ a U, Rd_entry_d a U F' → ∃ B, M.mem B U := by
  have fX := map.1.1.input_mem_of_pairMember ff
  have fY := map.1.1.output_mem_of_pairMember ff
  have move := smap_source_l (kp_pair_l (ZF.modelsKP Z)) Z hw mx.1 my.1 map nd_top_nonempty_rows_m nd_top_nonempty_rows_closed_l
    ⟨fun _ => ⟨F, fX⟩, fun _ => ⟨F, fX⟩⟩ ⟨fun _ => ⟨F', fY⟩, fun _ => ⟨F', fY⟩⟩ (fun _ => ff)
  exact (nd_top_nonempty_rows_sat_l Z my ty fY).mp
    (move.mp ((nd_top_nonempty_rows_sat_l Z mx tx fX).mpr rows))

/-- 源内测度图的函数性识别该支撑对应的实际判定。 -/
theoremₛ nd_top_owned_predicate_test_l {X A G U a p B : M.Domain}
    (graph : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) G) (trace : Nd_top_predicate_d X G A)
    (pair : KPair_d M p a B) (pX : M.mem p X)
    (row : Rd_entry_d a U G) : M.mem p A ↔ M.mem B U := by
  constructor
  · intro hit
    obtain_dep ⟨_, a', B', V, tag, rv, yes⟩ := (trace p).mp hit
    obtain ⟨ea, eb⟩ := kpair_injective_l M tag pair
    subst a' B'
    exact graph.2 a V U rv row ▸ yes
  · intro yes
    exact (trace p).mpr ⟨pX, a, B, U, pair, row, yes⟩

/-- 两张测度图的非空行读出相同谓词时，每一条实际边都相同。 -/
theoremₛ nd_top_rows_unique_l {ω κ J X R F F' A}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ J X R)
    (fgraph : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) F) (ggraph : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) F')
    (frows : ∀ a U, Rd_entry_d a U F → ∃ B, M.mem B U)
    (grows : ∀ a U, Rd_entry_d a U F' → ∃ B, M.mem B U)
    (ftrace : Nd_top_predicate_d X F A) (gtrace : Nd_top_predicate_d X F' A)
    (fsub : ∀ a U, Rd_entry_d a U F → M.mem a X ∧ M.MemberSubset U X)
    (gsub : ∀ a U, Rd_entry_d a U F' → M.mem a X ∧ M.MemberSubset U X) : F = F' := by
  have transfer {F G : M.Domain} (graph : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) F) (graph' : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) G)
      (rows : ∀ a U, Rd_entry_d a U F → ∃ B, M.mem B U)
      (trace : Nd_top_predicate_d X F A) (trace' : Nd_top_predicate_d X G A)
      (bounds : ∀ a U, Rd_entry_d a U F → M.mem a X ∧ M.MemberSubset U X)
      (bounds' : ∀ a U, Rd_entry_d a U G → M.mem a X ∧ M.MemberSubset U X)
      (r : M.Domain) (hr : M.mem r F) : M.mem r G := by
    obtain_dep ⟨a, U, tag⟩ := graph.1 r hr
    have row : Rd_entry_d a U F := ⟨r, tag, hr⟩
    obtain_dep ⟨D, top⟩ := rows a U row
    have aX := (bounds a U row).1
    obtain_dep ⟨p, pX, pair⟩ := source.kpair_l Z aX ((bounds a U row).2 D top)
    obtain_dep ⟨_, b, B, V, tag', rv, _⟩ := (trace' p).mp
      ((trace p).mpr ⟨pX, a, D, U, pair, row, top⟩)
    have bv := (kpair_injective_l M tag' pair).1
    have av : Rd_entry_d a V G := bv ▸ rv
    have eq : U = V := Z.1.eq_of_same_members U V (fun s => by
      have query (sX : M.mem s X) : M.mem s U ↔ M.mem s V := by
        obtain_dep ⟨q, qX, pq⟩ := source.kpair_l Z aX sX
        exact (nd_top_owned_predicate_test_l Z graph trace pq qX row).symm.trans
          (nd_top_owned_predicate_test_l Z graph' trace' pq qX av)
      exact ⟨fun yes => (query ((bounds a U row).2 s yes)).mp yes,
        fun yes => (query ((bounds' a V av).2 s yes)).mpr yes⟩)
    obtain_dep ⟨r', tag', hr'⟩ := av
    exact kpair_unique_l M Z.1 (eq.symm ▸ tag') tag ▸ hr'
  exact Z.1.eq_of_same_members F F' (fun r =>
    ⟨transfer fgraph ggraph frows ftrace gtrace fsub gsub r,
      transfer ggraph fgraph grows gtrace ftrace gsub fsub r⟩)

end YesMetaZFC.SetTheory.LargeCardinal
