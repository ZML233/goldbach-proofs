import Conjectures.Erdos.P114.M1429
import Conjectures.Erdos.P114.M2280
import Conjectures.Erdos.P114.M2151
import Conjectures.Erdos.P114.M2152
import Conjectures.Erdos.P114.M2153
import Conjectures.Erdos.P114.M2281
import Conjectures.Erdos.P114.M2398
import Conjectures.Erdos.P114.M2156
import Conjectures.Erdos.P114.M2157
import Conjectures.Erdos.P114.M2283
import Conjectures.Erdos.P114.M2284
import Conjectures.Erdos.P114.M2399
import Conjectures.Erdos.P114.M2400
import Conjectures.Erdos.P114.M2162
import Conjectures.Erdos.P114.M2287
import Conjectures.Erdos.P114.M2288
import Conjectures.Erdos.P114.M2289
import Conjectures.Erdos.P114.M2290
import Conjectures.Erdos.P114.M2401
import Conjectures.Erdos.P114.M2402
import Conjectures.Erdos.P114.M2403
import Conjectures.Erdos.P114.M2404
import Conjectures.Erdos.P114.M2295
import Conjectures.Erdos.P114.M2296
import Conjectures.Erdos.P114.M2297
import Conjectures.Erdos.P114.M2298
import Conjectures.Erdos.P114.M2299
import Conjectures.Erdos.P114.M2300
import Conjectures.Erdos.P114.M2301
import Conjectures.Erdos.P114.M2405
import Conjectures.Erdos.P114.M2406
import Conjectures.Erdos.P114.M2407
import Conjectures.Erdos.P114.M2408
import Conjectures.Erdos.P114.M2409
import Conjectures.Erdos.P114.M2410
import Conjectures.Erdos.P114.M2411
import Conjectures.Erdos.P114.M2412
import Conjectures.Erdos.P114.M2413
import Conjectures.Erdos.P114.M2414
import Conjectures.Erdos.P114.M2415
import Conjectures.Erdos.P114.M2416
import Conjectures.Erdos.P114.M2417
import Conjectures.Erdos.P114.M2418
import Conjectures.Erdos.P114.M2419
import Conjectures.Erdos.P114.M2420
import Conjectures.Erdos.P114.M2421
import Conjectures.Erdos.P114.M2422
import Conjectures.Erdos.P114.M2423
import Conjectures.Erdos.P114.M2424
import Conjectures.Erdos.P114.M2425
import Conjectures.Erdos.P114.M2426
import Conjectures.Erdos.P114.M2427
namespace EHP.QuarticCertificates.Branch1
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def ranges : List (ℕ × ℕ) := [(0, 16), (16, 24), (24, 32), (32, 40), (40, 48), (48, 56), (56, 60), (60, 64), (64, 68), (68, 72), (72, 76), (76, 80), (80, 82), (82, 84), (84, 86), (86, 88), (88, 90), (90, 92), (92, 94), (94, 96), (96, 98), (98, 99), (99, 100), (100, 101), (101, 102), (102, 103), (103, 104), (104, 105), (105, 106), (106, 107), (107, 108), (108, 109), (109, 110), (110, 111), (111, 112), (112, 113), (113, 114), (114, 115), (115, 116), (116, 117), (117, 118), (118, 119), (119, 120), (120, 121), (121, 122), (122, 123), (123, 124), (124, 125), (125, 126), (126, 127), (127, 128)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem coverage : ∀ j : Fin 128, ∃ r ∈ ranges, r.1 ≤ j.val ∧ j.val + 1 ≤ r.2 := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem bounds : ∀ r ∈ ranges, ∀ t ∈ Set.Icc ((r.1 : ℝ) / 128) ((r.2 : ℝ) / 128),
    quarticChartValue 1 t ≠ 0 → QuarticNormalizedComparison (quarticChartValue 1 t) := by
  unfold ranges
  exact List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P000To016.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P016To024.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P024To032.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P032To040.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P040To048.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P048To056.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P056To060.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P060To064.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P064To068.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P068To072.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P072To076.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P076To080.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P080To082.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P082To084.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P084To086.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P086To088.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P088To090.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P090To092.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P092To094.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P094To096.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P096To098.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P098.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P099.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P100.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P101.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P102.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P103.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P104.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P105.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P106.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P107.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P108.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P109.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P110.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P111.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P112.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P113.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P114.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P115.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P116.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P117.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P118.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P119.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P120.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P121.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P122.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P123.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P124.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P125.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P126.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S1P127.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), (by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem all_parameters (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    QuarticNormalizedComparison (quarticChartValue 1 t) :=
  quarticComparison_of_parameterRanges 1 ranges coverage bounds t ht
end EHP.QuarticCertificates.Branch1
