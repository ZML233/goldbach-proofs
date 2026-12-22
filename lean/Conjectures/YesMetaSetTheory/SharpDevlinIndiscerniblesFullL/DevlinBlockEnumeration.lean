import Conjectures.YesMetaSetTheory.SharpDevlinIndiscerniblesFullL.DevlinBlockIndices
import Conjectures.YesMetaSetTheory.SharpDevlinIndiscerniblesFullL.DevlinBlockSubstitution

/-! # 从原良序枚举读取实际前缀和有限块 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {C : M.Domain} {hn : Nonempty ((fun a : M.Domain => {x : M.Domain // M.mem x a}) C)}

/-- Finite blocks of the original enumeration, with their actual index rows.
    The initial tuple and blocks retain their values in the original transitive source. -/
structure Devlin_blocks_m (θ H E : M.Domain) (r n : Nat) where
  prefixLength : M.Domain
  blockLength : M.Domain
  prefixNum : Num_d r prefixLength
  blockNum : Num_d (n + 1) blockLength
  head : Fin r → ((rt_model_l C hn)).Domain
  tail : (fun a : M.Domain => {x : M.Domain // M.mem x a}) θ → Fin (n + 1) → ((rt_model_l C hn)).Domain
  head_mem : ∀ i, M.mem (head i).val H
  tail_mem : ∀ i j, M.mem (tail i j).val H
  head_order : ∀ i j, i < j → M.mem (head i).val (head j).val
  tail_order : ∀ i j l, j < l → M.mem (tail i j).val (tail i l).val
  before : ∀ i j l, M.mem (head i).val (tail j l).val
  separated : ∀ i j : (fun a : M.Domain => {x : M.Domain // M.mem x a}) θ, M.mem i.val j.val → ∀ s t, M.mem (tail i s).val (tail j t).val
  row : ∀ (i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) θ) (j : Fin (n + 1)) a, Num_d j.val a →
    ∃ q, Devlin_block_index_d (kp_pair_l (ZF.modelsKP Z)) prefixLength blockLength i.val a q ∧ Rd_entry_d q (tail i j).val E

/-- Totality of the original graph at the actual block coordinates gives all
    entries. No new choice of an ordinal set or of its enumeration is made. -/
theoremₛ sharp_devlin_blocks_l {ω θ H E : M.Domain}
    (hw : M.IsOmega ω) (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) θ) (wθ : M.mem ω θ)
    (sub : M.MemberSubset H C) (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) E θ H)
    (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) E θ) (r n : Nat) :
    Nonempty (Devlin_blocks_m (hn := hn) Z θ H E r n) := by
  obtain_dep ⟨p, np⟩ := num_exists_l (ZF.modelsKP Z) r
  obtain_dep ⟨w, nw⟩ := num_exists_l (ZF.modelsKP Z) (n + 1)
  have pω := num_mem_l Z.1 hw np
  have wω := num_mem_l Z.1 hw nw
  let oθ := reg.isCardinal.1
  have chooseHead (i : Fin r) : ∃ a : ((rt_model_l C hn)).Domain, M.mem a.val H ∧
      ∀ b, Num_d i.val b → Rd_entry_d b a.val E := by
    obtain_dep ⟨j, nj⟩ := num_exists_l (ZF.modelsKP Z) i.val
    have jθ := oθ.transitive ω wθ j (num_mem_l Z.1 hw nj)
    obtain_dep ⟨a, aH, edge⟩ := en.2.2 j jθ
    exact ⟨⟨a, sub a aH⟩, aH, fun b nb => (num_unique_l Z.1 nj nb) ▸ edge⟩
  obtain_dep ⟨head, hr⟩ := wt_collect_l chooseHead
  have chooseTail (i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) θ) : ∃ a : Fin (n + 1) → ((rt_model_l C hn)).Domain,
      ∀ (j : Fin (n + 1)), M.mem (a j).val H ∧ ∀ b, Num_d j.val b →
        ∃ q, Devlin_block_index_d (kp_pair_l (ZF.modelsKP Z)) p w i.val b q ∧ Rd_entry_d q (a j).val E := by
    refine wt_collect_l (P := fun (j : Fin (n + 1)) (a : ((rt_model_l C hn)).Domain) =>
      M.mem a.val H ∧ ∀ b, Num_d j.val b →
        ∃ q, Devlin_block_index_d (kp_pair_l (ZF.modelsKP Z)) p w i.val b q ∧ Rd_entry_d q a.val E) ?_
    intro j
    obtain_dep ⟨b, nb⟩ := num_exists_l (ZF.modelsKP Z) j.val
    have bw := num_lt_l Z.1 nb nw j.isLt
    obtain_dep ⟨q, qθ, index, _⟩ := sharp_devlin_block_index_exists_l Z hw reg wθ pω wω bw i.property
    obtain_dep ⟨a, aH, edge⟩ := en.2.2 q qθ
    exact ⟨⟨a, sub a aH⟩, aH, fun b' nb' => ⟨q, (num_unique_l Z.1 nb nb') ▸ index, edge⟩⟩
  obtain ⟨tail, tr⟩ := Classical.axiomOfChoice chooseTail
  have row (i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) θ) (j : Fin (n + 1)) a (na : Num_d j.val a) :=
    (tr i j).2 a na
  refine ⟨⟨p, w, np, nw, head, tail, fun i => (hr i).1, fun i j => (tr i j).1,
    ?_, ?_, ?_, ?_, row⟩⟩
  · intro i j ij
    obtain_dep ⟨a, na⟩ := num_exists_l (ZF.modelsKP Z) i.val
    obtain_dep ⟨b, nb⟩ := num_exists_l (ZF.modelsKP Z) j.val
    have ae := (hr i).2 a na
    have be := (hr j).2 b nb
    exact inc.2 a (en.input_mem_of_pairMember ae) b (en.input_mem_of_pairMember be)
      (num_lt_l Z.1 na nb ij) _ _ ae be
  · intro i j l jl
    obtain_dep ⟨a, na⟩ := num_exists_l (ZF.modelsKP Z) j.val
    obtain_dep ⟨b, nb⟩ := num_exists_l (ZF.modelsKP Z) l.val
    obtain_dep ⟨q, qi, qe⟩ := row i j a na
    obtain_dep ⟨s, si, se⟩ := row i l b nb
    exact inc.2 q (en.input_mem_of_pairMember qe) s (en.input_mem_of_pairMember se)
      (sharp_devlin_block_index_order_l Z hw oθ pω wω i.property i.property
        (num_lt_l Z.1 na nw j.isLt) (num_lt_l Z.1 nb nw l.isLt)
        (Or.inr ⟨rfl, num_lt_l Z.1 na nb jl⟩) qi si) _ _ qe se
  · intro i j l
    obtain_dep ⟨a, na⟩ := num_exists_l (ZF.modelsKP Z) i.val
    obtain_dep ⟨b, nb⟩ := num_exists_l (ZF.modelsKP Z) l.val
    obtain_dep ⟨q, qi, qe⟩ := row j l b nb
    have ae := (hr i).2 a na
    exact inc.2 a (en.input_mem_of_pairMember ae) q (en.input_mem_of_pairMember qe)
      (sharp_devlin_block_above_prefix_l Z hw oθ pω wω j.property
        (num_lt_l Z.1 nb nw l.isLt) (num_lt_l Z.1 na np i.isLt) qi) _ _ ae qe
  · intro i j ij s t
    obtain_dep ⟨a, na⟩ := num_exists_l (ZF.modelsKP Z) s.val
    obtain_dep ⟨b, nb⟩ := num_exists_l (ZF.modelsKP Z) t.val
    obtain_dep ⟨q, qi, qe⟩ := row i s a na
    obtain_dep ⟨l, li, le⟩ := row j t b nb
    exact inc.2 q (en.input_mem_of_pairMember qe) l (en.input_mem_of_pairMember le)
      (sharp_devlin_block_index_order_l Z hw oθ pω wω i.property j.property
        (num_lt_l Z.1 na nw s.isLt) (num_lt_l Z.1 nb nw t.isLt) (Or.inl ij) qi li) _ _ qe le

/-- The first input of the actual block at `ω` is read from the original `ω` row. -/
theoremₛ Devlin_blocks_m.omega_row_l {ω θ H E x : M.Domain} {r n : Nat}
    (blocks : Devlin_blocks_m (hn := hn) Z θ H E r n)
    (hw : M.IsOmega ω) (wθ : M.mem ω θ) (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) E θ H)
    (row : Rd_entry_d ω x E) : (blocks.tail ⟨ω, wθ⟩ 0).val = x := by
  obtain_dep ⟨zero, nz⟩ := num_exists_l (ZF.modelsKP Z) 0
  obtain_dep ⟨q, idx, edge⟩ := blocks.row ⟨ω, wθ⟩ 0 zero nz
  have eq := sharp_devlin_block_omega_first_l Z hw (num_mem_l Z.1 hw blocks.prefixNum)
    (num_mem_l Z.1 hw blocks.blockNum)
    ⟨zero, num_lt_l Z.1 nz blocks.blockNum (Nat.succ_pos _)⟩ nz idx
  subst q
  exact en.1.2 _ _ _ edge row

end YesMetaZFC.SetTheory.InnerModel
