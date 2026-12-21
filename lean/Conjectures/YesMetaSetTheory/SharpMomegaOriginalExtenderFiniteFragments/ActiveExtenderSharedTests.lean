import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateChoice
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrdinalCompression

/-! # 同层合并临界点长的有限测试列

从层内有限列的每张原函数图读取测试。用层内方块单射为原索引分配共同索引，
并在空槽使用指定测试。合并图及其确切值域都在同一层。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

variable (ext : Extensional M) in
private set_predicate Momega_shared_test_row_d / momega_shared_test_row_m
    (κ n Q J B H T t) in M using ext :=
  ⟪∃ p ∈ Q, ∃ i ∈ n, ∃ a ∈ κ, ∃ g ∈ B,
    kpair0_sat_l(p, i, a) ∧ rd_entry0_sat_l(p, t, J) ∧
    rd_entry0_sat_l(i, g, H) ∧ rd_entry0_sat_l(a, T, g)⟫

private theoremₛ momega_shared_test_row_delta_l {d} (κ n Q J B H T t : Term d) :
    (momega_shared_test_row_m κ n Q J B H T t).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
    (.conj (kpair0_delta_l ..) (.conj (rd_entry0_delta_l ..)
      (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))))

variable (ext : Extensional M) in
private set_predicate Momega_shared_test_value_d / momega_shared_test_value_m
    (κ n Q J B H C base T t) in M using ext :=
  ⟪Momega_shared_test_row_d(κ, n, Q, J, B, H, T, t) ∨
    (Formula.satisfies_extensionalEq_iff_eq(T, base) ∧
      ∀ S ∈ C, ¬ Momega_shared_test_row_d(κ, n, Q, J, B, H, S, t))⟫

/-- 同一个临界点长测试列覆盖原内部有限列的全部值域。空列仍有合法填充值。 -/
theoremₛ momega_shared_tests_l {ω E α X κ n H base : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (level : Ja_value_d E α X)
    (lim : M.IsLimitOrdinal κ) (κX : M.mem κ X) (small : M.MemberSubset ω κ)
    (hn : M.mem n ω) (baseX : M.mem base X) (fH : Fn0_d n X H)
    (rows : ∀ i g, Rd_entry_d i g H → M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) g ∧ M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) κ g) :
    ∃ g C, M.mem g X ∧ M.mem C X ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) g κ C ∧ M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) C g ∧
      ∀ i b a T, Rd_entry_d i b H → Rd_entry_d a T b → M.mem T C := by
  let K := ZF.models_kpi_l Z
  have tr := ja_value_trans_l K level
  have cl := (ja_value_closed_l K oa level).1
  have hfn := fn0_function_l (ZF.modelsKP Z) fH
  have hX := rd_finite_seq_mem_l Z hw cl baseX hn hfn
  have nκ := small n hn
  have nX := tr κ κX n nκ
  obtain_dep ⟨Q, J, qX, jX, square, inject⟩ := ja_square_into_l Z hw oa level lim κX
  obtain_dep ⟨B, bX, ranH⟩ := cl.exists_l (ZF.modelsKP Z) .range hX hX hX
  obtain_dep ⟨U, uX, union⟩ := cl.exists_l (ZF.modelsKP Z) .union bX bX bX
  obtain_dep ⟨V, vX, ranU⟩ := cl.exists_l (ZF.modelsKP Z) .range uX uX uX
  obtain_dep ⟨C, cX, insert⟩ := rd_insert_closed_l (ZF.modelsKP Z) cl vX baseX
  have into {i b a T : M.Domain} (ib : Rd_entry_d i b H) (at' : Rd_entry_d a T b) : M.mem T V := by
    obtain_dep ⟨p, pair, pb⟩ := at'
    exact (ranU T).mpr ⟨a, p, pair, (union p).mpr ⟨b, (ranH b).mpr ⟨i, ib⟩, pb⟩⟩
  have actual {T t : M.Domain} (h : Momega_shared_test_row_d κ n Q J B H T t) : M.mem T C := by
    obtain_dep ⟨p, pq, i, ni, a, aκ, b, bB, pair, pt, ib, at'⟩ := h
    exact (insert T).mpr (.inl (into ib at'))
  have unique {T S t : M.Domain} (h : Momega_shared_test_row_d κ n Q J B H T t)
      (h' : Momega_shared_test_row_d κ n Q J B H S t) : T = S := by
    obtain_dep ⟨p, _, i, _, a, _, b, _, pair, pt, ib, at'⟩ := h
    obtain_dep ⟨q, _, j, _, c, _, d, _, pair', qt, jd, cs⟩ := h'
    have eq := inject.2 p q t pt qt
    subst q
    obtain ⟨ij, ac⟩ := kpair_injective_l M pair pair'
    subst j c
    have eq := hfn.1.2 i b d ib jd
    subst d
    exact (rows i b ib).1.2 a T S at' cs
  let φ : Delta0BinarySchema 8 := {
    code := closedₛ momega_shared_test_value_m (.bound 2) (.bound 3) (.bound 4) (.bound 5)
      (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 1) .newest
    delta0 := deltaₛ .disj (momega_shared_test_row_delta_l ..)
      (.conj (.atom ..) (.forallMem _ (.neg (momega_shared_test_row_delta_l ..)))) }
  let ρ : Env M 8 :=
    ⟨Fin.cases κ (Fin.cases n (Fin.cases Q (Fin.cases J
      (Fin.cases B (Fin.cases H (Fin.cases C (fun _ => base))))))), fun _ => base⟩
  have sat T t : φ.toBinarySchema.denote ρ T t ↔ Momega_shared_test_value_d κ n Q J B H C base T t := by
    simp only [φ, schema_read, momega_shared_test_value_sat_l Z.1] <;> rfl
  have total t (_ : M.mem t κ) : ∃ T, M.mem T C ∧ φ.toBinarySchema.denote ρ T t := by
    rcases Classical.em (∃ T, M.mem T C ∧ Momega_shared_test_row_d κ n Q J B H T t) with h | miss
    · obtain ⟨T, tC, row⟩ := h
      exact ⟨T, tC, (sat T t).mpr (.inl row)⟩
    · exact ⟨base, (insert base).mpr (.inr rfl),
        (sat base t).mpr (.inr ⟨rfl, fun S sC row => miss ⟨S, sC, row⟩⟩)⟩
  have parameters : ∀ i, M.mem (ρ.bound i) X :=
    Fin.cases κX (Fin.cases nX (Fin.cases qX (Fin.cases jX
      (Fin.cases bX (Fin.cases hX (Fin.cases cX (fun _ => baseX)))))))
  obtain_dep ⟨g, gX, gfn, read⟩ := ja_uniform_l Z oa level κX cX φ ρ parameters total
  have gmap := fn0_function_l (ZF.modelsKP Z) gfn
  have cover {i b a T : M.Domain} (ib : Rd_entry_d i b H) (at' : Rd_entry_d a T b) :
      ∃ t, Rd_entry_d t T g := by
    have iκ := lim.1.transitive n nκ i (hfn.input_mem_of_pairMember ib)
    have aκ := ((rows i b ib).2 a).mpr ⟨T, at'⟩
    obtain_dep ⟨p, pair⟩ := (kp_pair_l (ZF.modelsKP Z)).total i a
    obtain_dep ⟨t, tκ, pt⟩ := inject.1.2.2 p ((square p).mpr ⟨i, iκ, a, aκ, pair⟩)
    have row : Momega_shared_test_row_d κ n Q J B H T t :=
      ⟨p, (square p).mpr ⟨i, iκ, a, aκ, pair⟩, i, hfn.input_mem_of_pairMember ib, a, aκ,
        b, (ranH b).mpr ⟨i, ib⟩, pair, pt, ib, at'⟩
    obtain_dep ⟨S, _, ts⟩ := gmap.2.2 t tκ
    rcases (sat S t).mp (read t S ts) with other | ⟨_, miss⟩
    · exact ⟨t, (unique other row) ▸ ts⟩
    · exact (miss T (actual row) row).elim
  have tests {T : M.Domain} (tV : M.mem T V) : ∃ t, Rd_entry_d t T g := by
    obtain_dep ⟨a, p, pair, pU⟩ := (ranU T).mp tV
    obtain_dep ⟨b, bB, pb⟩ := (union p).mp pU
    obtain_dep ⟨i, ib⟩ := (ranH b).mp bB
    exact cover ib ⟨p, pair, pb⟩
  have range : M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) C g := by
    intro T
    refine ⟨?_, fun ⟨t, edge⟩ => gmap.output_mem_of_pairMember edge⟩
    intro tC
    rcases (insert T).mp tC with tV | rfl
    · exact tests tV
    · obtain_dep ⟨p, pair⟩ := (kp_pair_l (ZF.modelsKP Z)).total n n
      have pq := (square p).mpr ⟨n, nκ, n, nκ, pair⟩
      obtain_dep ⟨t, tκ, pt⟩ := inject.1.2.2 p pq
      obtain_dep ⟨S, _, ts⟩ := gmap.2.2 t tκ
      rcases (sat S t).mp (read t S ts) with row | ⟨eq, _⟩
      · obtain_dep ⟨q, _, i, in', a, _, b, _, tag, qt, _, _⟩ := row
        have eq := inject.2 p q t pt qt
        subst q
        have ni := (kpair_injective_l M pair tag).1
        exact (KP.mem_irrefl_d (ZF.modelsKP Z) n (ni.symm ▸ in')).elim
      · exact ⟨t, eq ▸ ts⟩
  exact ⟨g, C, gX, cX, gmap, range, fun _ _ _ T ib at' => (insert T).mpr (.inl (into ib at'))⟩

end YesMetaZFC.SetTheory.InnerModel
