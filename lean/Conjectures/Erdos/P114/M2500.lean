import Conjectures.Erdos.P114.M1429
import Conjectures.Erdos.P114.M2201
import Conjectures.Erdos.P114.M2325
import Conjectures.Erdos.P114.M2428
import Conjectures.Erdos.P114.M2204
import Conjectures.Erdos.P114.M2327
import Conjectures.Erdos.P114.M2328
import Conjectures.Erdos.P114.M2329
import Conjectures.Erdos.P114.M2429
import Conjectures.Erdos.P114.M2209
import Conjectures.Erdos.P114.M2210
import Conjectures.Erdos.P114.M2211
import Conjectures.Erdos.P114.M2331
import Conjectures.Erdos.P114.M2332
import Conjectures.Erdos.P114.M2333
import Conjectures.Erdos.P114.M2334
import Conjectures.Erdos.P114.M2335
import Conjectures.Erdos.P114.M2336
import Conjectures.Erdos.P114.M2337
import Conjectures.Erdos.P114.M2338
import Conjectures.Erdos.P114.M2430
import Conjectures.Erdos.P114.M2431
import Conjectures.Erdos.P114.M2432
import Conjectures.Erdos.P114.M2433
import Conjectures.Erdos.P114.M2343
import Conjectures.Erdos.P114.M2344
import Conjectures.Erdos.P114.M2345
import Conjectures.Erdos.P114.M2346
import Conjectures.Erdos.P114.M2347
import Conjectures.Erdos.P114.M2348
import Conjectures.Erdos.P114.M2349
import Conjectures.Erdos.P114.M2350
import Conjectures.Erdos.P114.M2351
import Conjectures.Erdos.P114.M2352
import Conjectures.Erdos.P114.M2353
import Conjectures.Erdos.P114.M2354
import Conjectures.Erdos.P114.M2355
import Conjectures.Erdos.P114.M2356
import Conjectures.Erdos.P114.M2357
import Conjectures.Erdos.P114.M2434
import Conjectures.Erdos.P114.M2435
import Conjectures.Erdos.P114.M2436
import Conjectures.Erdos.P114.M2437
import Conjectures.Erdos.P114.M2438
import Conjectures.Erdos.P114.M2439
import Conjectures.Erdos.P114.M2440
import Conjectures.Erdos.P114.M2441
import Conjectures.Erdos.P114.M2442
import Conjectures.Erdos.P114.M2443
import Conjectures.Erdos.P114.M2444
import Conjectures.Erdos.P114.M2445
import Conjectures.Erdos.P114.M2476
import Conjectures.Erdos.P114.M2477
import Conjectures.Erdos.P114.M2478
import Conjectures.Erdos.P114.M2479
import Conjectures.Erdos.P114.M2480
import Conjectures.Erdos.P114.M2481
import Conjectures.Erdos.P114.M2482
import Conjectures.Erdos.P114.M2483
import Conjectures.Erdos.P114.M2484
import Conjectures.Erdos.P114.M2485
import Conjectures.Erdos.P114.M2486
import Conjectures.Erdos.P114.M2487
import Conjectures.Erdos.P114.M2488
import Conjectures.Erdos.P114.M2489
import Conjectures.Erdos.P114.M2490
import Conjectures.Erdos.P114.M2491
import Conjectures.Erdos.P114.M2492
import Conjectures.Erdos.P114.M2493
import Conjectures.Erdos.P114.M2494
import Conjectures.Erdos.P114.M2495
import Conjectures.Erdos.P114.M2496
import Conjectures.Erdos.P114.M2497
import Conjectures.Erdos.P114.M2468
import Conjectures.Erdos.P114.M2469
import Conjectures.Erdos.P114.M2470
import Conjectures.Erdos.P114.M2471
import Conjectures.Erdos.P114.M2472
namespace EHP.QuarticCertificates.Branch2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def ranges : List (ℕ × ℕ) := [(0, 8), (8, 16), (16, 24), (24, 28), (28, 32), (32, 36), (36, 40), (40, 44), (44, 46), (46, 48), (48, 50), (50, 52), (52, 54), (54, 56), (56, 58), (58, 60), (60, 62), (62, 64), (64, 66), (66, 68), (68, 70), (70, 72), (72, 74), (74, 75), (75, 76), (76, 77), (77, 78), (78, 79), (79, 80), (80, 81), (81, 82), (82, 83), (83, 84), (84, 85), (85, 86), (86, 87), (87, 88), (88, 89), (89, 90), (90, 91), (91, 92), (92, 93), (93, 94), (94, 95), (95, 96), (96, 97), (97, 98), (98, 99), (99, 100), (100, 101), (101, 102), (102, 103), (103, 104), (104, 105), (105, 106), (106, 107), (107, 108), (108, 109), (109, 110), (110, 111), (111, 112), (112, 113), (113, 114), (114, 115), (115, 116), (116, 117), (117, 118), (118, 119), (119, 120), (120, 121), (121, 122), (122, 123), (123, 124), (124, 125), (125, 126), (126, 127), (127, 128)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem coverage : ∀ j : Fin 128, ∃ r ∈ ranges, r.1 ≤ j.val ∧ j.val + 1 ≤ r.2 := by
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem bounds : ∀ r ∈ ranges, ∀ t ∈ Set.Icc ((r.1 : ℝ) / 128) ((r.2 : ℝ) / 128),
    quarticChartValue 2 t ≠ 0 → QuarticNormalizedComparison (quarticChartValue 2 t) := by
  unfold ranges
  exact List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P000To008.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P008To016.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P016To024.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P024To028.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P028To032.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P032To036.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P036To040.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P040To044.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P044To046.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P046To048.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P048To050.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P050To052.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P052To054.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P054To056.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P056To058.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P058To060.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P060To062.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P062To064.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P064To066.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P066To068.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P068To070.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P070To072.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P072To074.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P074.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P075.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P076.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P077.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P078.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P079.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P080.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P081.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P082.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P083.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P084.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P085.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P086.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P087.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P088.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P089.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P090.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P091.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P092.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P093.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P094.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P095.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P096.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P097.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P098.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P099.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P100.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P101.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P102.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P103.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P104.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P105.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P106.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P107.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P108.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P109.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P110.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P111.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P112.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P113.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P114.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P115.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P116.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P117.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P118.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P119.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P120.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P121.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P122.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P123.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P124.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P125.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P126.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), List.forall_mem_cons.mpr ⟨(fun t ht h0 w0 => S2P127.closed_parameter_bound t (by norm_num at ht ⊢; exact ht) w0 h0), (by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem all_parameters (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    QuarticNormalizedComparison (quarticChartValue 2 t) :=
  quarticComparison_of_parameterRanges 2 ranges coverage bounds t ht
end EHP.QuarticCertificates.Branch2
