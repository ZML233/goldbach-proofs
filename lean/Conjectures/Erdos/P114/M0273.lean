import Conjectures.Erdos.P114.M0065
import Mathlib.Tactic.IntervalCases
section
namespace EHP.Certificates.PeeledRoots
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
def caps2 : Array ℕ := #[100000000000000000000000000000000000000000000000000, 0, 100000000000000000000000000000000000000000000000000]
end EHP.Certificates.PeeledRoots
end
section
namespace EHP.Certificates.PeeledRoots
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
def caps3 : Array ℕ := #[100000000000000000000000000000000000000000000000000, 0, 104151916503906250000000000000000000000000000000000, 45621813707804698721893346656983290717381254387909]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
def cover3 : ℕ → PeelCoefficientProof
  | 2 => .intervals [.newton (115/128), .translated (29/32) (1/2) (167/256), .translated (117/128) (1/2) (41/64), .translated (59/64) (1/2) (161/256), .translated (15/16) (1/2) (79/128), .translated (61/64) (1/2) (19/32), .translated (125/128) (3/4) (91/160), .translated (1) (3/4) (31/64)]
  | 3 => .mean
  | _ => .mean
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert3_2 : (cover3 2).valid 2 2 caps2 caps3 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert3_3 : (cover3 3).valid 2 3 caps2 caps3 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem checked3 (j : ℕ) (hl : 2≤j) (hh : j≤3) :
    (cover3 j).valid 2 j caps2 caps3 := by
  interval_cases j
  · exact cert3_2
  · exact cert3_3
end EHP.Certificates.PeeledRoots
end
section
namespace EHP.Certificates.PeeledRoots
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
def caps4 : Array ℕ := #[100000000000000000000000000000000000000000000000000, 0, 94088894128799438476562500000000000000000000000000, 55807261051587915851271372362711073250297864023317, 11112414929549715515761406247641354371475298322690]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
def cover4 : ℕ → PeelCoefficientProof
  | 2 => .intervals [.newton (13/16), .translated (105/128) (1/3) (11/16), .translated (53/64) (1/3) (87/128), .translated (107/128) (1/3) (43/64), .translated (109/128) (1/2) (53/80), .translated (7/8) (1/2) (51/80), .translated (117/128) (1/2) (3/5), .translated (125/128) (1/2) (43/80), .translated (1) (3/4) (41/104)]
  | 3 => .intervals [.newton (27/32), .translated (109/128) (1/2) (13/20), .translated (111/128) (1/2) (51/80), .translated (115/128) (1/2) (49/80), .translated (123/128) (1/2) (9/16), .translated (1) (2/3) (7/16)]
  | 4 => .mean
  | _ => .mean
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert4_2 : (cover4 2).valid 3 2 caps3 caps4 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert4_3 : (cover4 3).valid 3 3 caps3 caps4 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert4_4 : (cover4 4).valid 3 4 caps3 caps4 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem checked4 (j : ℕ) (hl : 2≤j) (hh : j≤4) :
    (cover4 j).valid 3 j caps3 caps4 := by
  interval_cases j
  · exact cert4_2
  · exact cert4_3
  · exact cert4_4
end EHP.Certificates.PeeledRoots
end
section
namespace EHP.Certificates.PeeledRoots
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
def caps5 : Array ℕ := #[100000000000000000000000000000000000000000000000000, 0, 83736082063114736229181289672851562500000000000000, 49847726917340261739799846035411855273287143956890, 22758225775717817376279359995169493752781410964870, 2102376515077858418132042493780091801642624569503]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
def cover5 : ℕ → PeelCoefficientProof
  | 2 => .intervals [.newton (23/32), .translated (93/128) (1/4) (47/64), .translated (47/64) (1/4) (559/768), .translated (95/128) (1/4) (277/384), .translated (3/4) (1/4) (183/256), .translated (97/128) (1/4) (17/24), .translated (99/128) (1/4) (539/768), .translated (101/128) (1/4) (529/768), .translated (103/128) (1/4) (173/256), .translated (53/64) (1/2) (253/384), .translated (111/128) (1/2) (119/192), .translated (119/128) (1/2) (71/128), .translated (1) (1/2) (173/384)]
  | 3 => .intervals [.newton (103/128), .translated (13/16) (1/2) (253/384), .translated (107/128) (1/2) (31/48), .translated (113/128) (1/2) (233/384), .translated (31/32) (1/2) (203/384), .translated (1) (3/4) (47/128)]
  | 4 => .mean
  | 5 => .mean
  | _ => .mean
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert5_2 : (cover5 2).valid 4 2 caps4 caps5 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert5_3 : (cover5 3).valid 4 3 caps4 caps5 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert5_4 : (cover5 4).valid 4 4 caps4 caps5 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert5_5 : (cover5 5).valid 4 5 caps4 caps5 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem checked5 (j : ℕ) (hl : 2≤j) (hh : j≤5) :
    (cover5 j).valid 4 j caps4 caps5 := by
  interval_cases j
  · exact cert5_2
  · exact cert5_3
  · exact cert5_4
  · exact cert5_5
end EHP.Certificates.PeeledRoots
end
section
namespace EHP.Certificates.PeeledRoots
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
def caps6 : Array ℕ := #[100000000000000000000000000000000000000000000000000, 0, 74090472148133116723239467835720674491222993827161, 40638419276847575057736720554272517321016166281756, 31228988387079123992321769946018896179682612356782, 5069387816063508917177957402054619506275618657174, 325210919685880736282907197976303535172929090145]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
def cover6 : ℕ → PeelCoefficientProof
  | 2 => .intervals [.newton (41/64), .translated (83/128) (1/4) (55/72), .translated (21/32) (1/4) (109/144), .translated (85/128) (1/4) (3/4), .translated (87/128) (1/4) (107/144), .translated (89/128) (1/4) (35/48), .translated (23/32) (1/4) (103/144), .translated (95/128) (1/4) (25/36), .translated (99/128) (1/4) (97/144), .translated (13/16) (2/5) (61/96), .translated (111/128) (2/5) (7/12), .translated (119/128) (2/5) (49/96), .translated (1) (1/2) (13/32)]
  | 3 => .intervals [.newton (93/128), .translated (47/64) (1/4) (11/16), .translated (95/128) (1/4) (49/72), .translated (3/4) (1/4) (97/144), .translated (49/64) (2/5) (2/3), .translated (101/128) (2/5) (31/48), .translated (53/64) (2/5) (59/96), .translated (113/128) (2/5) (9/16), .translated (121/128) (1/2) (109/224), .translated (1) (3/5) (191/512)]
  | 4 => .intervals [.newton (67/128), .translated (17/32) (1/5) (439/512), .translated (69/128) (1/5) (109/128), .translated (71/128) (1/5) (433/512), .translated (37/64) (1/5) (427/512), .translated (39/64) (1/5) (209/256), .translated (21/32) (1/4) (19/24), .translated (95/128) (1/4) (3/4), .translated (7/8) (1/4) (97/144), .translated (1) (2/5) (1/2)]
  | 5 => .mean
  | 6 => .mean
  | _ => .mean
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert6_2 : (cover6 2).valid 5 2 caps5 caps6 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert6_3 : (cover6 3).valid 5 3 caps5 caps6 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert6_4 : (cover6 4).valid 5 4 caps5 caps6 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert6_5 : (cover6 5).valid 5 5 caps5 caps6 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert6_6 : (cover6 6).valid 5 6 caps5 caps6 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem checked6 (j : ℕ) (hl : 2≤j) (hh : j≤6) :
    (cover6 j).valid 5 j caps5 caps6 := by
  interval_cases j
  · exact cert6_2
  · exact cert6_3
  · exact cert6_4
  · exact cert6_5
  · exact cert6_6
end EHP.Certificates.PeeledRoots
end
section
namespace EHP.Certificates.PeeledRoots
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
def caps7 : Array ℕ := #[100000000000000000000000000000000000000000000000000, 0, 66758083140877598152424942263279445727482678983834, 33898976762156075851216985026928611066394216310006, 29133093418824321026833574236355199505037628874228, 8208987850418543386084089287458709138025658200371, 902781023910540348189166313368383277029105707728, 42549890366712558240522520307695870152665584566]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
def cover7 : ℕ → PeelCoefficientProof
  | 2 => .intervals [.newton (37/64), .translated (75/128) (1/4) (127/160), .translated (19/32) (1/4) (151/192), .translated (39/64) (1/4) (187/240), .translated (81/128) (1/4) (367/480), .translated (85/128) (1/4) (713/960), .translated (45/64) (1/4) (137/192), .translated (95/128) (1/4) (65/96), .translated (101/128) (1/3) (487/768), .translated (27/32) (1/3) (445/768), .translated (57/64) (1/3) (33/64), .translated (121/128) (1/2) (113/256), .translated (127/128) (1/2) (177/512), .translated (1) (3/4) (149/704)]
  | 3 => .intervals [.newton (21/32), .translated (43/64) (1/4) (173/240), .translated (89/128) (1/4) (113/160), .translated (93/128) (1/4) (219/320), .translated (49/64) (1/3) (167/256), .translated (13/16) (1/3) (233/384), .translated (55/64) (1/3) (53/96), .translated (57/64) (1/2) (127/256), .translated (59/64) (1/2) (113/256), .translated (121/128) (1/2) (99/256), .translated (123/128) (1/2) (177/512), .translated (125/128) (2/3) (99/320), .translated (63/64) (2/3) (17/64), .translated (127/128) (3/4) (85/352), .translated (1) (3/4) (149/704)]
  | 4 => .intervals [.newton (17/32), .translated (69/128) (1/6) (53/64), .translated (71/128) (1/6) (1053/1280), .translated (37/64) (1/6) (1039/1280), .translated (5/8) (1/4) (127/160), .translated (23/32) (1/4) (3/4), .translated (113/128) (1/3) (127/192), .translated (1) (1/2) (233/512)]
  | 5 => .mean
  | 6 => .mean
  | 7 => .mean
  | _ => .mean
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert7_2 : (cover7 2).valid 6 2 caps6 caps7 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert7_3 : (cover7 3).valid 6 3 caps6 caps7 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert7_4 : (cover7 4).valid 6 4 caps6 caps7 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert7_5 : (cover7 5).valid 6 5 caps6 caps7 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert7_6 : (cover7 6).valid 6 6 caps6 caps7 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert7_7 : (cover7 7).valid 6 7 caps6 caps7 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem checked7 (j : ℕ) (hl : 2≤j) (hh : j≤7) :
    (cover7 j).valid 6 j caps6 caps7 := by
  interval_cases j
  · exact cert7_2
  · exact cert7_3
  · exact cert7_4
  · exact cert7_5
  · exact cert7_6
  · exact cert7_7
end EHP.Certificates.PeeledRoots
end
section
namespace EHP.Certificates.PeeledRoots
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
def caps8 : Array ℕ := #[100000000000000000000000000000000000000000000000000, 0, 60764818713481381053191099380475823893837750650684, 33574136249354476240717284357847895830460923357394, 25000041220995293863100602809967543387871804149070, 11227901920734412328280866589706911172102639760224, 1620655589020556052003589288352614199206501120125, 133673341225713960079477836386721725437685674706, 4823662717440601908179771809567036859038888378]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
def cover8 : ℕ → PeelCoefficientProof
  | 2 => .intervals [.newton (67/128), .translated (17/32) (1/7) (157/192), .translated (69/128) (1/7) (13/16), .translated (35/64) (1/7) (155/192), .translated (71/128) (1/7) (77/96), .translated (9/16) (1/4) (35/44), .translated (37/64) (1/4) (26/33), .translated (77/128) (1/4) (17/22), .translated (81/128) (1/4) (3/4), .translated (43/64) (1/4) (95/132), .translated (23/32) (1/4) (15/22), .translated (49/64) (2/7) (19/30), .translated (13/16) (2/7) (7/12), .translated (109/128) (3/7) (17/32), .translated (57/64) (3/7) (121/256), .translated (59/64) (3/7) (53/128), .translated (61/64) (1/2) (13/36), .translated (125/128) (4/7) (3/10), .translated (127/128) (5/7) (47/192), .translated (1) (3/4) (19/100)]
  | 3 => .intervals [.newton (21/32), .translated (49/64) (1/4) (23/33), .translated (55/64) (2/7) (7/12), .translated (119/128) (3/7) (59/128), .translated (31/32) (1/2) (25/72), .translated (63/64) (4/7) (4/15), .translated (127/128) (5/7) (7/32), .translated (1) (3/4) (19/100)]
  | 4 => .intervals [.newton (1/2), .translated (65/128) (1/7) (5/6), .translated (33/64) (1/7) (53/64), .translated (17/32) (1/7) (79/96), .translated (71/128) (1/7) (13/16), .translated (19/32) (1/4) (35/44), .translated (87/128) (1/4) (25/33), .translated (107/128) (1/4) (89/132), .translated (1) (3/7) (127/256)]
  | 5 => .mean
  | 6 => .mean
  | 7 => .mean
  | 8 => .mean
  | _ => .mean
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert8_2 : (cover8 2).valid 7 2 caps7 caps8 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert8_3 : (cover8 3).valid 7 3 caps7 caps8 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert8_4 : (cover8 4).valid 7 4 caps7 caps8 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert8_5 : (cover8 5).valid 7 5 caps7 caps8 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert8_6 : (cover8 6).valid 7 6 caps7 caps8 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert8_7 : (cover8 7).valid 7 7 caps7 caps8 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert8_8 : (cover8 8).valid 7 8 caps7 caps8 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem checked8 (j : ℕ) (hl : 2≤j) (hh : j≤8) :
    (cover8 j).valid 7 j caps7 caps8 := by
  interval_cases j
  · exact cert8_2
  · exact cert8_3
  · exact cert8_4
  · exact cert8_5
  · exact cert8_6
  · exact cert8_7
  · exact cert8_8
end EHP.Certificates.PeeledRoots
end
section
namespace EHP.Certificates.PeeledRoots
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
def caps9 : Array ℕ := #[100000000000000000000000000000000000000000000000000, 0, 58068442544233535679162991473283955064484828353425, 33440921098100251151224968103506196034479745845224, 21662393221591783977833517467148876406742068874520, 11747964616750519698130855069465407050105923850506, 2398263243115630779501932916763522366378143742960, 263748294634953346475523250496373294443873720770, 16919957315560260872178807447804291406458411649, 482421159169739140426504931081010789110096418]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
def cover9 : ℕ → PeelCoefficientProof
  | 2 => .intervals [.newton (1/2), .translated (35/64) (1/8) (23/28), .translated (77/128) (1/4) (151/192), .translated (43/64) (1/4) (281/384), .translated (95/128) (1/4) (127/192), .translated (103/128) (1/4) (227/384), .translated (55/64) (3/8) (263/512), .translated (29/32) (3/8) (563/1280), .translated (15/16) (1/2) (59/160), .translated (123/128) (1/2) (5/16), .translated (125/128) (5/8) (203/768), .translated (63/64) (5/8) (173/768), .translated (127/128) (3/4) (13/64), .translated (1) (3/4) (155/896)]
  | 3 => .intervals [.newton (21/32), .translated (103/128) (1/4) (65/96), .translated (117/128) (3/8) (263/512), .translated (31/32) (1/2) (227/640), .translated (63/64) (5/8) (47/192), .translated (127/128) (3/4) (13/64), .translated (1) (3/4) (155/896)]
  | 4 => .intervals [.newton (15/32), .translated (61/128) (1/8) (377/448), .translated (31/64) (1/8) (1499/1792), .translated (1/2) (1/8) (745/896), .translated (67/128) (1/8) (23/28), .translated (9/16) (1/8) (1445/1792), .translated (81/128) (1/4) (37/48), .translated (49/64) (1/4) (269/384), .translated (61/64) (3/8) (145/256), .translated (1) (5/8) (109/384)]
  | 5 => .intervals [.newton (51/128), .translated (13/32) (1/8) (227/256), .translated (53/128) (1/8) (395/448), .translated (55/128) (1/8) (1571/1792), .translated (29/64) (1/8) (1553/1792), .translated (63/128) (1/8) (109/128), .translated (35/64) (1/8) (1481/1792), .translated (41/64) (1/4) (151/192), .translated (53/64) (1/4) (133/192), .translated (1) (3/8) (617/1280)]
  | 6 => .mean
  | 7 => .mean
  | 8 => .mean
  | 9 => .mean
  | _ => .mean
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert9_2 : (cover9 2).valid 8 2 caps8 caps9 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert9_3 : (cover9 3).valid 8 3 caps8 caps9 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert9_4 : (cover9 4).valid 8 4 caps8 caps9 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert9_5 : (cover9 5).valid 8 5 caps8 caps9 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert9_6 : (cover9 6).valid 8 6 caps8 caps9 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert9_7 : (cover9 7).valid 8 7 caps8 caps9 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert9_8 : (cover9 8).valid 8 8 caps8 caps9 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert9_9 : (cover9 9).valid 8 9 caps8 caps9 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem checked9 (j : ℕ) (hl : 2≤j) (hh : j≤9) :
    (cover9 j).valid 8 j caps8 caps9 := by
  interval_cases j
  · exact cert9_2
  · exact cert9_3
  · exact cert9_4
  · exact cert9_5
  · exact cert9_6
  · exact cert9_7
  · exact cert9_8
  · exact cert9_9
end EHP.Certificates.PeeledRoots
end
section
namespace EHP.Certificates.PeeledRoots
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
def caps10 : Array ℕ := #[100000000000000000000000000000000000000000000000000, 0, 57026903793506587058717635862995055794077415110345, 33383654992370203150100466285725948449717528105715, 19239777048013355564774229613198808839439300872273, 11015917678748892598773079365521508232231848691650, 3186338540461534842723216828044307724775917722255, 420499972347282724212895655301129359917640082119, 36417434094741575422594889315917669738825642216, 1868998413894871717864762089603164985313094289, 43163935655770709419509517080904503125013725]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
def cover10 : ℕ → PeelCoefficientProof
  | 2 => .intervals [.newton (63/128), .translated (73/128) (2/9) (183/224), .translated (85/128) (2/9) (499/672), .translated (97/128) (1/4) (407/624), .translated (107/128) (1/3) (283/512), .translated (115/128) (1/3) (233/512), .translated (15/16) (4/9) (29/80), .translated (123/128) (1/2) (13/44), .translated (125/128) (5/9) (127/512), .translated (63/64) (5/9) (331/1536), .translated (127/128) (3/4) (47/248), .translated (1) (7/9) (163/1024)]
  | 3 => .intervals [.newton (21/32), .translated (53/64) (1/4) (103/156), .translated (15/16) (1/3) (119/256), .translated (63/64) (1/2) (13/44), .translated (127/128) (3/4) (47/248), .translated (1) (7/9) (163/1024)]
  | 4 => .intervals [.newton (7/16), .translated (57/128) (1/9) (109/128), .translated (29/64) (1/9) (867/1024), .translated (15/32) (1/9) (431/512), .translated (63/128) (1/9) (213/256), .translated (67/128) (2/9) (183/224), .translated (75/128) (2/9) (529/672), .translated (89/128) (2/9) (163/224), .translated (109/128) (1/4) (129/208), .translated (1) (1/3) (223/512)]
  | 5 => .intervals [.newton (49/128), .translated (25/64) (1/9) (907/1024), .translated (51/128) (1/9) (451/512), .translated (53/128) (1/9) (897/1024), .translated (7/16) (1/9) (887/1024), .translated (61/128) (1/9) (109/128), .translated (17/32) (1/9) (847/1024), .translated (41/64) (2/9) (131/168), .translated (27/32) (2/9) (227/336), .translated (1) (1/3) (57/128)]
  | 6 => .mean
  | 7 => .mean
  | 8 => .mean
  | 9 => .mean
  | 10 => .mean
  | _ => .mean
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert10_2 : (cover10 2).valid 9 2 caps9 caps10 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert10_3 : (cover10 3).valid 9 3 caps9 caps10 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert10_4 : (cover10 4).valid 9 4 caps9 caps10 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert10_5 : (cover10 5).valid 9 5 caps9 caps10 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert10_6 : (cover10 6).valid 9 6 caps9 caps10 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert10_7 : (cover10 7).valid 9 7 caps9 caps10 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert10_8 : (cover10 8).valid 9 8 caps9 caps10 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert10_9 : (cover10 9).valid 9 9 caps9 caps10 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert10_10 : (cover10 10).valid 9 10 caps9 caps10 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem checked10 (j : ℕ) (hl : 2≤j) (hh : j≤10) :
    (cover10 j).valid 9 j caps9 caps10 := by
  interval_cases j
  · exact cert10_2
  · exact cert10_3
  · exact cert10_4
  · exact cert10_5
  · exact cert10_6
  · exact cert10_7
  · exact cert10_8
  · exact cert10_9
  · exact cert10_10
end EHP.Certificates.PeeledRoots
end
section
namespace EHP.Certificates.PeeledRoots
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
def caps11 : Array ℕ := #[100000000000000000000000000000000000000000000000000, 0, 56248744976305252016609182254950981666000656119124, 33357923477568363136962108849694758274355278652402, 17404461619003541078735386951958367649540493465169, 10000122761637140480000026230766183881269756945886, 3946612078573503113620393498835031449858266773733, 593403179945938531347347981950846400318194070257, 62293006502827895375535165016884988486058583903, 4359507768411218096125352720056336236689662251, 183057223111955410292897447829365367906347355, 3493925202068127618057707095019666136818800]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
def cover11 : ℕ → PeelCoefficientProof
  | 2 => .intervals [.newton (31/64), .translated (75/128) (1/5) (619/768), .translated (45/64) (1/5) (365/512), .translated (103/128) (1/4) (401/672), .translated (113/128) (3/10) (1721/3584), .translated (15/16) (2/5) (119/320), .translated (31/32) (1/2) (9/32), .translated (63/64) (1/2) (43/192), .translated (127/128) (7/10) (269/1536), .translated (1) (3/4) (161/1088)]
  | 3 => .intervals [.newton (21/32), .translated (27/32) (1/4) (31/48), .translated (61/64) (2/5) (103/240), .translated (63/64) (1/2) (97/384), .translated (127/128) (7/10) (269/1536), .translated (1) (3/4) (161/1088)]
  | 4 => .intervals [.newton (13/32), .translated (53/128) (1/10) (497/576), .translated (27/64) (1/10) (659/768), .translated (55/128) (1/10) (983/1152), .translated (57/128) (1/10) (1955/2304), .translated (15/32) (1/10) (1933/2304), .translated (65/128) (1/5) (105/128), .translated (37/64) (1/5) (1205/1536), .translated (11/16) (1/5) (553/768), .translated (107/128) (1/4) (103/168), .translated (1) (2/5) (141/320)]
  | 5 => .intervals [.newton (47/128), .translated (3/8) (1/10) (227/256), .translated (49/128) (1/10) (127/144), .translated (51/128) (1/10) (2021/2304), .translated (27/64) (1/10) (1999/2304), .translated (59/128) (1/10) (983/1152), .translated (33/64) (1/5) (1271/1536), .translated (5/8) (1/5) (199/256), .translated (103/128) (1/5) (65/96), .translated (1) (3/10) (1721/3584)]
  | 6 => .intervals [.newton (39/128), .translated (5/16) (1/10) (2131/2304), .translated (41/128) (1/10) (265/288), .translated (21/64) (1/10) (703/768), .translated (11/32) (1/10) (1049/1152), .translated (47/128) (1/10) (173/192), .translated (51/128) (1/10) (227/256), .translated (7/16) (1/10) (1999/2304), .translated (63/128) (1/10) (27/32), .translated (75/128) (1/5) (409/512), .translated (97/128) (1/5) (365/512), .translated (1) (3/10) (1919/3584)]
  | 7 => .mean
  | 8 => .mean
  | 9 => .mean
  | 10 => .mean
  | 11 => .mean
  | _ => .mean
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert11_2 : (cover11 2).valid 10 2 caps10 caps11 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert11_3 : (cover11 3).valid 10 3 caps10 caps11 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert11_4 : (cover11 4).valid 10 4 caps10 caps11 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert11_5 : (cover11 5).valid 10 5 caps10 caps11 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert11_6 : (cover11 6).valid 10 6 caps10 caps11 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert11_7 : (cover11 7).valid 10 7 caps10 caps11 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert11_8 : (cover11 8).valid 10 8 caps10 caps11 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert11_9 : (cover11 9).valid 10 9 caps10 caps11 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert11_10 : (cover11 10).valid 10 10 caps10 caps11 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert11_11 : (cover11 11).valid 10 11 caps10 caps11 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem checked11 (j : ℕ) (hl : 2≤j) (hh : j≤11) :
    (cover11 j).valid 10 j caps10 caps11 := by
  interval_cases j
  · exact cert11_2
  · exact cert11_3
  · exact cert11_4
  · exact cert11_5
  · exact cert11_6
  · exact cert11_7
  · exact cert11_8
  · exact cert11_9
  · exact cert11_10
  · exact cert11_11
end EHP.Certificates.PeeledRoots
end
section
namespace EHP.Certificates.PeeledRoots
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
def caps12 : Array ℕ := #[100000000000000000000000000000000000000000000000000, 0, 55624642596782717576531393590498516877351187550115, 33342716576441604704016484057160021650373055323126, 15948987232355007995530613332293905656326546209184, 9050217186413516400862976533274336466153883680176, 3957328187704085326613971594009477299294604482885, 774535244632943439472859233055572795951693127510, 93164843705848662369233452782858544547692110219, 7968937105966013375180348369075232618911308718, 460100294801732873855678312302265162754694499, 16099807362367306104544695650579647377517479, 258208355182950123565317802966699502462110]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
def cover12 : ℕ → PeelCoefficientProof
  | 2 => .intervals [.newton (61/128), .translated (77/128) (2/11) (115/144), .translated (93/128) (2/11) (11/16), .translated (107/128) (3/11) (571/1024), .translated (29/32) (4/11) (17/40), .translated (61/64) (5/11) (31/96), .translated (125/128) (1/2) (25/104), .translated (63/64) (7/11) (191/1024), .translated (127/128) (7/11) (85/512), .translated (1) (3/4) (41/296)]
  | 3 => .intervals [.newton (21/32), .translated (55/64) (1/4) (19/30), .translated (123/128) (4/11) (11/28), .translated (127/128) (1/2) (47/208), .translated (1) (3/4) (41/296)]
  | 4 => .intervals [.newton (49/128), .translated (25/64) (1/11) (557/640), .translated (51/128) (1/11) (277/320), .translated (13/32) (1/11) (551/640), .translated (27/64) (1/11) (137/160), .translated (7/16) (1/11) (271/320), .translated (15/32) (2/11) (5/6), .translated (67/128) (2/11) (29/36), .translated (39/64) (2/11) (109/144), .translated (93/128) (2/11) (49/72), .translated (111/128) (3/11) (571/1024), .translated (1) (4/11) (107/280)]
  | 5 => .intervals [.newton (11/32), .translated (45/128) (1/11) (143/160), .translated (23/64) (1/11) (569/640), .translated (3/8) (1/11) (283/320), .translated (51/128) (1/11) (7/8), .translated (55/128) (1/11) (551/640), .translated (61/128) (2/11) (121/144), .translated (9/16) (2/11) (115/144), .translated (45/64) (2/11) (13/18), .translated (59/64) (1/4) (7/12), .translated (1) (5/11) (19/64)]
  | 6 => .intervals [.newton (5/16), .translated (41/128) (1/11) (73/80), .translated (21/64) (1/11) (581/640), .translated (11/32) (1/11) (289/320), .translated (47/128) (1/11) (143/160), .translated (13/32) (1/11) (563/640), .translated (59/128) (1/11) (137/160), .translated (71/128) (2/11) (13/16), .translated (93/128) (2/11) (35/48), .translated (1) (3/11) (571/1024)]
  | 7 => .mean
  | 8 => .mean
  | 9 => .mean
  | 10 => .mean
  | 11 => .mean
  | 12 => .mean
  | _ => .mean
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert12_2 : (cover12 2).valid 11 2 caps11 caps12 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert12_3 : (cover12 3).valid 11 3 caps11 caps12 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert12_4 : (cover12 4).valid 11 4 caps11 caps12 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert12_5 : (cover12 5).valid 11 5 caps11 caps12 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert12_6 : (cover12 6).valid 11 6 caps11 caps12 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert12_7 : (cover12 7).valid 11 7 caps11 caps12 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert12_8 : (cover12 8).valid 11 8 caps11 caps12 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert12_9 : (cover12 9).valid 11 9 caps11 caps12 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert12_10 : (cover12 10).valid 11 10 caps11 caps12 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert12_11 : (cover12 11).valid 11 11 caps11 caps12 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert12_12 : (cover12 12).valid 11 12 caps11 caps12 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem checked12 (j : ℕ) (hl : 2≤j) (hh : j≤12) :
    (cover12 j).valid 11 j caps11 caps12 := by
  interval_cases j
  · exact cert12_2
  · exact cert12_3
  · exact cert12_4
  · exact cert12_5
  · exact cert12_6
  · exact cert12_7
  · exact cert12_8
  · exact cert12_9
  · exact cert12_10
  · exact cert12_11
  · exact cert12_12
end EHP.Certificates.PeeledRoots
end
section
namespace EHP.Certificates.PeeledRoots
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
def caps13 : Array ℕ := #[100000000000000000000000000000000000000000000000000, 0, 55113514602080285569554779481513720583410103720857, 33333709060588122309981663768298538034756190780175, 14706193838345847361515028589982017800956784443213, 8257385961823884940241463944655348979261705225584, 3686517518693970996869798035887280424203799351360, 958293501114320033451054766888936968314685935016, 127681670960337542207903903920181688796591659489, 12601574283999283690403259304019037207772414628, 895475166743598059364239424694904047452294520, 43386125425649545019989313039369371959445139, 1284601333145305413039299847201082843591081, 17554714365788504762962404132460784721854]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
def cover13 : ℕ → PeelCoefficientProof
  | 2 => .intervals [.newton (61/128), .translated (79/128) (1/6) (1511/1920), .translated (3/4) (1/4) (1021/1536), .translated (55/64) (1/4) (25/48), .translated (119/128) (1/3) (49/128), .translated (31/32) (1/2) (35/128), .translated (63/64) (7/12) (251/1280), .translated (127/128) (7/12) (411/2560), .translated (1) (3/4) (167/1280)]
  | 3 => .intervals [.newton (21/32), .translated (111/128) (1/4) (239/384), .translated (31/32) (5/12) (667/1792), .translated (127/128) (7/12) (251/1280), .translated (1) (3/4) (167/1280)]
  | 4 => .intervals [.newton (47/128), .translated (3/8) (1/12) (2461/2816), .translated (49/128) (1/12) (153/176), .translated (25/64) (1/12) (2435/2816), .translated (13/32) (1/12) (1211/1408), .translated (55/128) (1/6) (407/480), .translated (15/32) (1/6) (1589/1920), .translated (17/32) (1/6) (127/160), .translated (5/8) (1/6) (71/96), .translated (47/64) (1/4) (21/32), .translated (111/128) (1/4) (413/768), .translated (63/64) (5/12) (667/1792), .translated (1) (7/12) (411/2560)]
  | 5 => .intervals [.newton (41/128), .translated (21/64) (1/12) (2539/2816), .translated (43/128) (1/12) (1263/1408), .translated (45/128) (1/12) (2513/2816), .translated (47/128) (1/12) (2487/2816), .translated (25/64) (1/12) (2461/2816), .translated (27/64) (1/12) (1211/1408), .translated (61/128) (1/6) (267/320), .translated (73/128) (1/6) (1511/1920), .translated (45/64) (1/6) (271/384), .translated (29/32) (1/4) (439/768), .translated (1) (5/12) (419/1344)]
  | 6 => .intervals [.newton (39/128), .translated (5/16) (1/12) (2565/2816), .translated (41/128) (1/12) (29/32), .translated (43/128) (1/12) (2539/2816), .translated (23/64) (1/12) (2513/2816), .translated (51/128) (1/12) (1237/1408), .translated (29/64) (1/6) (547/640), .translated (71/128) (1/6) (155/192), .translated (93/128) (1/6) (1381/1920), .translated (1) (1/4) (839/1536)]
  | 7 => .mean
  | 8 => .mean
  | 9 => .mean
  | 10 => .mean
  | 11 => .mean
  | 12 => .mean
  | 13 => .mean
  | _ => .mean
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert13_2 : (cover13 2).valid 12 2 caps12 caps13 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert13_3 : (cover13 3).valid 12 3 caps12 caps13 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert13_4 : (cover13 4).valid 12 4 caps12 caps13 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert13_5 : (cover13 5).valid 12 5 caps12 caps13 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert13_6 : (cover13 6).valid 12 6 caps12 caps13 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert13_7 : (cover13 7).valid 12 7 caps12 caps13 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert13_8 : (cover13 8).valid 12 8 caps12 caps13 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert13_9 : (cover13 9).valid 12 9 caps12 caps13 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert13_10 : (cover13 10).valid 12 10 caps12 caps13 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert13_11 : (cover13 11).valid 12 11 caps12 caps13 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert13_12 : (cover13 12).valid 12 12 caps12 caps13 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert13_13 : (cover13 13).valid 12 13 caps12 caps13 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem checked13 (j : ℕ) (hl : 2≤j) (hh : j≤13) :
    (cover13 j).valid 12 j caps12 caps13 := by
  interval_cases j
  · exact cert13_2
  · exact cert13_3
  · exact cert13_4
  · exact cert13_5
  · exact cert13_6
  · exact cert13_7
  · exact cert13_8
  · exact cert13_9
  · exact cert13_10
  · exact cert13_11
  · exact cert13_12
  · exact cert13_13
end EHP.Certificates.PeeledRoots
end
section
namespace EHP.Certificates.PeeledRoots
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
def caps14 : Array ℕ := #[100000000000000000000000000000000000000000000000000, 0, 54687392233035332056783622751968510818899768129600, 33328376069970167372857575536908828465628030017983, 13656440993135509524652829287441548699360168510884, 7548247819300415959910094209941290832360543824050, 3330694883784037147044125411033402303523458299244, 1137811335854266456246297129639758424772482251253, 164675077288897296163973740726053048277763566133, 18110093180347222716812244663593208872513314213, 1493739127379348623953500879544144578729240698, 89603738782840864038481202096166556415778813, 3695304304802081162919878014523530040241621, 93782308575541993323347918039832754872513, 1105037335338902687978365438561445478538]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
def cover14 : ℕ → PeelCoefficientProof
  | 2 => .intervals [.newton (15/32), .translated (79/128) (2/13) (69/88), .translated (97/128) (3/13) (1669/2560), .translated (111/128) (1/4) (409/816), .translated (15/16) (5/13) (369/1024), .translated (31/32) (1/2) (1/4), .translated (63/64) (7/13) (145/768), .translated (127/128) (9/13) (191/1280), .translated (1) (3/4) (85/688)]
  | 3 => .intervals [.newton (21/32), .translated (113/128) (3/13) (391/640), .translated (125/128) (5/13) (1037/3072), .translated (127/128) (7/13) (177/1024), .translated (1) (3/4) (85/688)]
  | 4 => .intervals [.newton (45/128), .translated (23/64) (1/13) (1349/1536), .translated (47/128) (1/13) (671/768), .translated (3/8) (1/13) (445/512), .translated (25/64) (2/13) (19/22), .translated (53/128) (2/13) (449/528), .translated (29/64) (2/13) (877/1056), .translated (33/64) (2/13) (421/528), .translated (77/128) (2/13) (131/176), .translated (45/64) (3/13) (1711/2560), .translated (105/128) (1/4) (229/408), .translated (119/128) (4/13) (61/144), .translated (1) (1/2) (127/480)]
  | 5 => .intervals [.newton (39/128), .translated (5/16) (1/13) (1391/1536), .translated (41/128) (1/13) (173/192), .translated (21/64) (1/13) (459/512), .translated (11/32) (1/13) (685/768), .translated (47/128) (1/13) (113/128), .translated (25/64) (1/13) (445/512), .translated (55/128) (2/13) (449/528), .translated (1/2) (2/13) (863/1056), .translated (77/128) (2/13) (25/33), .translated (95/128) (3/13) (1711/2560), .translated (121/128) (1/4) (141/272), .translated (1) (1/2) (113/480)]
  | 6 => .intervals [.newton (19/64), .translated (39/128) (1/13) (233/256), .translated (5/16) (1/13) (1391/1536), .translated (21/64) (1/13) (173/192), .translated (45/128) (1/13) (685/768), .translated (25/64) (1/13) (1349/1536), .translated (29/64) (2/13) (449/528), .translated (9/16) (2/13) (421/528), .translated (47/64) (2/13) (31/44), .translated (1) (1/4) (215/408)]
  | 7 => .intervals [.newton (31/128), .translated (1/4) (1/13) (1447/1536), .translated (33/128) (1/13) (15/16), .translated (17/64) (1/13) (1433/1536), .translated (9/32) (1/13) (713/768), .translated (39/128) (1/13) (353/384), .translated (43/128) (1/13) (1391/1536), .translated (3/8) (1/13) (1363/1536), .translated (55/128) (2/13) (19/22), .translated (67/128) (2/13) (863/1056), .translated (11/16) (2/13) (779/1056), .translated (127/128) (3/13) (37/64), .translated (1) (3/4) (85/688)]
  | 8 => .mean
  | 9 => .mean
  | 10 => .mean
  | 11 => .mean
  | 12 => .mean
  | 13 => .mean
  | 14 => .mean
  | _ => .mean
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert14_2 : (cover14 2).valid 13 2 caps13 caps14 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert14_3 : (cover14 3).valid 13 3 caps13 caps14 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert14_4 : (cover14 4).valid 13 4 caps13 caps14 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert14_5 : (cover14 5).valid 13 5 caps13 caps14 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert14_6 : (cover14 6).valid 13 6 caps13 caps14 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert14_7 : (cover14 7).valid 13 7 caps13 caps14 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert14_8 : (cover14 8).valid 13 8 caps13 caps14 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert14_9 : (cover14 9).valid 13 9 caps13 caps14 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert14_10 : (cover14 10).valid 13 10 caps13 caps14 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert14_11 : (cover14 11).valid 13 11 caps13 caps14 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert14_12 : (cover14 12).valid 13 12 caps13 caps14 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert14_13 : (cover14 13).valid 13 13 caps13 caps14 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert14_14 : (cover14 14).valid 13 14 caps13 caps14 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem checked14 (j : ℕ) (hl : 2≤j) (hh : j≤14) :
    (cover14 j).valid 13 j caps13 caps14 := by
  interval_cases j
  · exact cert14_2
  · exact cert14_3
  · exact cert14_4
  · exact cert14_5
  · exact cert14_6
  · exact cert14_7
  · exact cert14_8
  · exact cert14_9
  · exact cert14_10
  · exact cert14_11
  · exact cert14_12
  · exact cert14_13
  · exact cert14_14
end EHP.Certificates.PeeledRoots
end
section
namespace EHP.Certificates.PeeledRoots
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
def caps15 : Array ℕ := #[100000000000000000000000000000000000000000000000000, 0, 54326805647381926471403329234043610841959588701996, 33325280274376641501536793051229336205075378445384, 12768571621798636037063181464547418008234188045862, 6937178317147449886810180032512409766640942391910, 2993787242354185362572093134411126847258021146867, 1143180462256463112293630625547085609545049482877, 203196071839704251344361180929296456911892868502, 24332777399331618499880733324866567417385169439, 2247831630423244203222238644329475050104865538, 157312032362183791953407421396142140814953149, 8073494090951182548288807872524615900177221, 286853582908196217739875923699577754491996, 6309327678614235516108565351359897822325, 64760869167197695828674009251833695893]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
def cover15 : ℕ → PeelCoefficientProof
  | 2 => .intervals [.newton (15/32), .translated (5/8) (1/7) (149/192), .translated (99/128) (3/14) (223/352), .translated (113/128) (2/7) (151/320), .translated (121/128) (5/14) (253/768), .translated (125/128) (1/2) (233/1024), .translated (127/128) (9/14) (209/1280), .translated (1) (3/4) (173/1472)]
  | 3 => .intervals [.newton (21/32), .translated (57/64) (3/14) (77/128), .translated (125/128) (5/14) (367/1152), .translated (127/128) (9/14) (209/1280), .translated (1) (3/4) (173/1472)]
  | 4 => .intervals [.newton (43/128), .translated (11/32) (1/14) (2939/3328), .translated (45/128) (1/14) (731/832), .translated (23/64) (1/7) (671/768), .translated (3/8) (1/7) (111/128), .translated (51/128) (1/7) (41/48), .translated (7/16) (1/7) (641/768), .translated (1/2) (1/7) (77/96), .translated (37/64) (1/7) (3/4), .translated (43/64) (3/14) (1919/2816), .translated (25/32) (3/14) (1649/2816), .translated (113/128) (2/7) (37/80), .translated (31/32) (5/14) (253/768), .translated (1) (1/2) (47/256)]
  | 5 => .intervals [.newton (37/128), .translated (19/64) (1/14) (233/256), .translated (39/128) (1/14) (1507/1664), .translated (5/16) (1/14) (2999/3328), .translated (21/64) (1/14) (373/416), .translated (11/32) (1/14) (1477/1664), .translated (47/128) (1/14) (731/832), .translated (13/32) (1/7) (661/768), .translated (59/128) (1/7) (53/64), .translated (69/128) (1/7) (601/768), .translated (41/64) (1/7) (551/768), .translated (101/128) (3/14) (1739/2816), .translated (127/128) (2/7) (29/64), .translated (1) (3/4) (173/1472)]
  | 6 => .intervals [.newton (9/32), .translated (37/128) (1/14) (761/832), .translated (19/64) (1/14) (233/256), .translated (5/16) (1/14) (1507/1664), .translated (43/128) (1/14) (373/416), .translated (47/128) (1/14) (2939/3328), .translated (27/64) (1/7) (661/768), .translated (33/64) (1/7) (313/384), .translated (21/32) (1/7) (283/384), .translated (111/128) (3/14) (77/128), .translated (1) (5/14) (809/2304)]
  | 7 => .intervals [.newton (1/4), .translated (33/128) (1/14) (97/104), .translated (17/64) (1/14) (3089/3328), .translated (9/32) (1/14) (1537/1664), .translated (39/128) (1/14) (761/832), .translated (43/128) (1/14) (2999/3328), .translated (49/128) (1/14) (2939/3328), .translated (15/32) (1/7) (217/256), .translated (79/128) (1/7) (149/192), .translated (7/8) (3/14) (3613/5632), .translated (1) (5/14) (49/144)]
  | 8 => .mean
  | 9 => .mean
  | 10 => .mean
  | 11 => .mean
  | 12 => .mean
  | 13 => .mean
  | 14 => .mean
  | 15 => .mean
  | _ => .mean
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert15_2 : (cover15 2).valid 14 2 caps14 caps15 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert15_3 : (cover15 3).valid 14 3 caps14 caps15 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert15_4 : (cover15 4).valid 14 4 caps14 caps15 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert15_5 : (cover15 5).valid 14 5 caps14 caps15 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert15_6 : (cover15 6).valid 14 6 caps14 caps15 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert15_7 : (cover15 7).valid 14 7 caps14 caps15 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert15_8 : (cover15 8).valid 14 8 caps14 caps15 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert15_9 : (cover15 9).valid 14 9 caps14 caps15 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert15_10 : (cover15 10).valid 14 10 caps14 caps15 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert15_11 : (cover15 11).valid 14 11 caps14 caps15 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert15_12 : (cover15 12).valid 14 12 caps14 caps15 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert15_13 : (cover15 13).valid 14 13 caps14 caps15 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert15_14 : (cover15 14).valid 14 14 caps14 caps15 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert15_15 : (cover15 15).valid 14 15 caps14 caps15 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem checked15 (j : ℕ) (hl : 2≤j) (hh : j≤15) :
    (cover15 j).valid 14 j caps14 caps15 := by
  interval_cases j
  · exact cert15_2
  · exact cert15_3
  · exact cert15_4
  · exact cert15_5
  · exact cert15_6
  · exact cert15_7
  · exact cert15_8
  · exact cert15_9
  · exact cert15_10
  · exact cert15_11
  · exact cert15_12
  · exact cert15_13
  · exact cert15_14
  · exact cert15_15
end EHP.Certificates.PeeledRoots
end
section
namespace EHP.Certificates.PeeledRoots
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
def caps16 : Array ℕ := #[100000000000000000000000000000000000000000000000000, 0, 54017792254963197254932646415103353836444236106443, 33323573791931469996769784532210543948120005677803, 12012534883363515357393743784155944828631788784448, 6418343122221161674091864361778805153595220342032, 2700029022021154385914470007378349962334769590050, 1065964176695761001276279533145446823758214147714, 242502106146330259993256496832530329593087864894, 31113947414207115729183538213052390248022564139, 3143730252590210884877089600048596012357938063, 247511829670654856567060382115940269711154057, 14885959732886767258892680795079163642173912, 661128074830643420629449315823377315783173, 20448946557364836913233544493052333670298, 393551704337275537206188308180375936688, 3550372621402962048987697641638784071]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
def cover16 : ℕ → PeelCoefficientProof
  | 2 => .intervals [.newton (59/128), .translated (5/8) (2/15) (121/156), .translated (25/32) (1/5) (5/8), .translated (57/64) (4/15) (5/11), .translated (61/64) (1/3) (5/16), .translated (63/64) (1/2) (7/34), .translated (127/128) (3/5) (11/80), .translated (1) (3/4) (11/98)]
  | 3 => .intervals [.newton (21/32), .translated (57/64) (1/5) (19/32), .translated (125/128) (1/3) (5/16), .translated (127/128) (3/5) (5/32), .translated (1) (3/4) (11/98)]
  | 4 => .intervals [.newton (41/128), .translated (21/64) (1/15) (199/224), .translated (43/128) (1/15) (99/112), .translated (11/32) (2/15) (137/156), .translated (23/64) (2/15) (34/39), .translated (49/128) (2/15) (67/78), .translated (27/64) (2/15) (131/156), .translated (61/128) (2/15) (21/26), .translated (35/64) (2/15) (119/156), .translated (81/128) (1/5) (45/64), .translated (47/64) (1/5) (79/128), .translated (107/128) (1/4) (29/57), .translated (59/64) (1/3) (37/96), .translated (125/128) (7/15) (67/256), .translated (1) (3/5) (5/32)]
  | 5 => .intervals [.newton (35/128), .translated (9/32) (1/15) (205/224), .translated (37/128) (1/15) (51/56), .translated (19/64) (1/15) (29/32), .translated (5/16) (1/15) (101/112), .translated (21/64) (1/15) (25/28), .translated (45/128) (1/15) (99/112), .translated (49/128) (2/15) (45/52), .translated (55/128) (2/15) (131/156), .translated (1/2) (2/15) (125/156), .translated (75/128) (2/15) (29/39), .translated (45/64) (1/5) (85/128), .translated (55/64) (1/4) (31/57), .translated (1) (1/3) (17/48)]
  | 6 => .intervals [.newton (17/64), .translated (35/128) (1/15) (103/112), .translated (9/32) (1/15) (205/224), .translated (19/64) (1/15) (51/56), .translated (41/128) (1/15) (101/112), .translated (45/128) (1/15) (199/224), .translated (51/128) (2/15) (45/52), .translated (61/128) (2/15) (43/52), .translated (19/32) (2/15) (119/156), .translated (97/128) (1/5) (21/32), .translated (1) (4/15) (53/110)]
  | 7 => .intervals [.newton (1/4), .translated (33/128) (1/15) (13/14), .translated (17/64) (1/15) (207/224), .translated (9/32) (1/15) (103/112), .translated (39/128) (1/15) (51/56), .translated (11/32) (1/15) (201/224), .translated (13/32) (2/15) (34/39), .translated (67/128) (2/15) (32/39), .translated (91/128) (2/15) (113/156), .translated (1) (1/4) (61/114)]
  | 8 => .mean
  | 9 => .mean
  | 10 => .mean
  | 11 => .mean
  | 12 => .mean
  | 13 => .mean
  | 14 => .mean
  | 15 => .mean
  | 16 => .mean
  | _ => .mean
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert16_2 : (cover16 2).valid 15 2 caps15 caps16 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert16_3 : (cover16 3).valid 15 3 caps15 caps16 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert16_4 : (cover16 4).valid 15 4 caps15 caps16 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert16_5 : (cover16 5).valid 15 5 caps15 caps16 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert16_6 : (cover16 6).valid 15 6 caps15 caps16 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert16_7 : (cover16 7).valid 15 7 caps15 caps16 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert16_8 : (cover16 8).valid 15 8 caps15 caps16 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert16_9 : (cover16 9).valid 15 9 caps15 caps16 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert16_10 : (cover16 10).valid 15 10 caps15 caps16 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert16_11 : (cover16 11).valid 15 11 caps15 caps16 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert16_12 : (cover16 12).valid 15 12 caps15 caps16 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert16_13 : (cover16 13).valid 15 13 caps15 caps16 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert16_14 : (cover16 14).valid 15 14 caps15 caps16 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert16_15 : (cover16 15).valid 15 15 caps15 caps16 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert16_16 : (cover16 16).valid 15 16 caps15 caps16 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem checked16 (j : ℕ) (hl : 2≤j) (hh : j≤16) :
    (cover16 j).valid 15 j caps15 caps16 := by
  interval_cases j
  · exact cert16_2
  · exact cert16_3
  · exact cert16_4
  · exact cert16_5
  · exact cert16_6
  · exact cert16_7
  · exact cert16_8
  · exact cert16_9
  · exact cert16_10
  · exact cert16_11
  · exact cert16_12
  · exact cert16_13
  · exact cert16_14
  · exact cert16_15
  · exact cert16_16
end EHP.Certificates.PeeledRoots
end
section
namespace EHP.Certificates.PeeledRoots
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
def caps17 : Array ℕ := #[100000000000000000000000000000000000000000000000000, 0, 53750080928153775296452194998940489841537388825398, 33322741257448684276593578014668246277789122563949, 11363236515664537246147849692508977582630005601742, 5979614243170841252203822987475496435709784971793, 2426467026075059411709976145252485770045375709621, 968652705904498501294947853801882688926479524313, 281414627753825579576875948894187974360102340576, 38313656322983185512206942978373635927541489654, 4163962105472972206190131012457398280401194366, 359977457834419797746488459907890330646878025, 24451668104498016420764057866315061176937782, 1277610070982099862098798128719711012139749, 49589926484448924334768107156236963616735, 1347369283642138957608153977889878103974, 22880201121487212294663666245922396821, 182841215000257416229122212023001965]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
def cover17 : ℕ → PeelCoefficientProof
  | 2 => .intervals [.newton (59/128), .translated (81/128) (1/8) (2069/2688), .translated (101/128) (3/16) (4061/6656), .translated (115/128) (5/16) (3703/8448), .translated (123/128) (7/16) (2699/9216), .translated (63/64) (1/2) (71/384), .translated (127/128) (9/16) (601/4480), .translated (1) (3/4) (179/1664)]
  | 3 => .intervals [.newton (21/32), .translated (115/128) (3/16) (977/1664), .translated (63/64) (7/16) (2699/9216), .translated (127/128) (9/16) (601/4480), .translated (1) (3/4) (179/1664)]
  | 4 => .intervals [.newton (39/128), .translated (5/16) (1/16) (3433/3840), .translated (41/128) (1/16) (427/480), .translated (21/64) (1/8) (2375/2688), .translated (11/32) (1/8) (393/448), .translated (47/128) (1/8) (83/96), .translated (13/32) (1/8) (2273/2688), .translated (59/128) (1/8) (547/672), .translated (17/32) (1/8) (2069/2688), .translated (39/64) (3/16) (1181/1664), .translated (45/64) (3/16) (2107/3328), .translated (51/64) (1/4) (103/192), .translated (7/8) (5/16) (603/1408), .translated (119/128) (5/16) (173/528), .translated (31/32) (7/16) (247/1024), .translated (63/64) (9/16) (377/2240), .translated (127/128) (9/16) (601/4480), .translated (1) (3/4) (179/1664)]
  | 5 => .intervals [.newton (33/128), .translated (17/64) (1/16) (707/768), .translated (35/128) (1/16) (1759/1920), .translated (9/32) (1/16) (1167/1280), .translated (37/128) (1/16) (871/960), .translated (39/128) (1/16) (3467/3840), .translated (41/128) (1/16) (3433/3840), .translated (11/32) (1/8) (2375/2688), .translated (49/128) (1/8) (83/96), .translated (7/16) (1/8) (2239/2688), .translated (65/128) (1/8) (265/336), .translated (75/128) (1/8) (281/384), .translated (89/128) (3/16) (4367/6656), .translated (107/128) (1/4) (349/640), .translated (1) (5/16) (3193/8448)]
  | 6 => .intervals [.newton (33/128), .translated (17/64) (1/16) (707/768), .translated (35/128) (1/16) (1759/1920), .translated (37/128) (1/16) (1167/1280), .translated (39/128) (1/16) (3467/3840), .translated (21/64) (1/16) (3433/3840), .translated (47/128) (1/8) (393/448), .translated (55/128) (1/8) (2273/2688), .translated (67/128) (1/8) (2137/2688), .translated (41/64) (3/16) (4775/6656), .translated (13/16) (3/16) (2005/3328), .translated (1) (5/16) (431/1056)]
  | 7 => .intervals [.newton (31/128), .translated (1/4) (1/16) (3569/3840), .translated (33/128) (1/16) (37/40), .translated (35/128) (1/16) (707/768), .translated (19/64) (1/16) (1167/1280), .translated (43/128) (1/16) (115/128), .translated (51/128) (1/8) (2341/2688), .translated (65/128) (1/8) (105/128), .translated (87/128) (1/8) (281/384), .translated (123/128) (1/4) (1081/1920), .translated (1) (1/2) (71/384)]
  | 8 => .intervals [.newton (27/128), .translated (7/32) (1/16) (3637/3840), .translated (29/128) (1/16) (181/192), .translated (31/128) (1/16) (1201/1280), .translated (17/64) (1/16) (3569/3840), .translated (19/64) (1/16) (1759/1920), .translated (43/128) (1/16) (115/128), .translated (51/128) (1/8) (2341/2688), .translated (1/2) (1/8) (105/128), .translated (43/64) (1/8) (31/42), .translated (1) (3/16) (1903/3328)]
  | 9 => .mean
  | 10 => .mean
  | 11 => .mean
  | 12 => .mean
  | 13 => .mean
  | 14 => .mean
  | 15 => .mean
  | 16 => .mean
  | 17 => .mean
  | _ => .mean
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert17_2 : (cover17 2).valid 16 2 caps16 caps17 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert17_3 : (cover17 3).valid 16 3 caps16 caps17 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert17_4 : (cover17 4).valid 16 4 caps16 caps17 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert17_5 : (cover17 5).valid 16 5 caps16 caps17 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert17_6 : (cover17 6).valid 16 6 caps16 caps17 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert17_7 : (cover17 7).valid 16 7 caps16 caps17 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert17_8 : (cover17 8).valid 16 8 caps16 caps17 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert17_9 : (cover17 9).valid 16 9 caps16 caps17 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert17_10 : (cover17 10).valid 16 10 caps16 caps17 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert17_11 : (cover17 11).valid 16 11 caps16 caps17 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert17_12 : (cover17 12).valid 16 12 caps16 caps17 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert17_13 : (cover17 13).valid 16 13 caps16 caps17 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert17_14 : (cover17 14).valid 16 14 caps16 caps17 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert17_15 : (cover17 15).valid 16 15 caps16 caps17 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert17_16 : (cover17 16).valid 16 16 caps16 caps17 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
private theorem cert17_17 : (cover17 17).valid 16 17 caps16 caps17 := by
  decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 18000000 in
theorem checked17 (j : ℕ) (hl : 2≤j) (hh : j≤17) :
    (cover17 j).valid 16 j caps16 caps17 := by
  interval_cases j
  · exact cert17_2
  · exact cert17_3
  · exact cert17_4
  · exact cert17_5
  · exact cert17_6
  · exact cert17_7
  · exact cert17_8
  · exact cert17_9
  · exact cert17_10
  · exact cert17_11
  · exact cert17_12
  · exact cert17_13
  · exact cert17_14
  · exact cert17_15
  · exact cert17_16
  · exact cert17_17
end EHP.Certificates.PeeledRoots
end
section
namespace EHP.Certificates.PeeledRoots
def peeledRow : ℕ → Array ℕ
  | 2 => caps2
  | 3 => caps3
  | 4 => caps4
  | 5 => caps5
  | 6 => caps6
  | 7 => caps7
  | 8 => caps8
  | 9 => caps9
  | 10 => caps10
  | 11 => caps11
  | 12 => caps12
  | 13 => caps13
  | 14 => caps14
  | 15 => caps15
  | 16 => caps16
  | 17 => caps17
  | _ => #[]
end EHP.Certificates.PeeledRoots
end
