import Conjectures.TriangleLogSaving.Je02
-- The family extension and packed rank certificates adapt JR03 and Je02.Dense.
namespace TLS02
open Finset
open Puncture (I)
def dv (e i : ℕ) (l : Fin 4) := vec i l - (if i < 29 then vec e l else 0)
def mask4 (e : ℕ) : ℕ := (([[14, 46, 68, 134, 159, 162], [2, 10, 16, 23, 27, 39, 49, 55, 56, 59, 60, 74, 79, 94, 119, 122, 123, 144, 147, 148, 151, 167, 171], [10, 16, 23, 26, 31, 39, 49, 55, 56, 59, 60, 94, 122, 123, 124, 137, 144, 147, 148, 167], [8, 14, 25, 34, 35, 63, 81, 94, 99, 105, 130, 163, 174], [80, 91, 111, 115, 124, 128, 166], [12, 18, 20, 38, 56, 65, 88, 93, 96, 99, 107, 129, 133, 151, 154, 159, 161, 165, 171, 172], [7, 8, 12, 17, 18, 19, 21, 24, 25, 28, 33, 34, 35, 38, 39, 49, 53, 55, 56, 59, 60, 83, 94, 122, 123, 128, 144, 147, 148, 157, 167], [12, 17, 18, 19, 21, 24, 28, 39, 49, 51, 53, 55, 56, 58, 59, 60, 70, 94, 103, 109, 116, 122, 123, 144, 147, 148, 158, 167], [15, 17, 34, 39, 49, 55, 56, 59, 60, 94, 123, 144, 148, 167, 171], [35, 37, 72, 129, 130, 147], [16, 23, 39, 45, 48, 49, 55, 56, 59, 60, 74, 88, 94, 105, 112, 117, 122, 123, 130, 144, 147, 148, 167], [14, 42, 49, 55, 56, 59, 76, 94, 122, 123, 144, 147, 148, 165, 167], [16, 17, 18, 19, 21, 24, 28, 30, 39, 49, 55, 56, 57, 59, 60, 75, 79, 94, 99, 104, 121, 122, 123, 130, 133, 139, 144, 147, 148, 153, 167], [18, 39, 49, 55, 56, 59, 60, 73, 94, 122, 123, 144, 147, 148, 157, 167], [49, 55, 56, 59, 93, 94, 122, 123, 144, 147, 148, 157, 167], [21, 37, 39, 49, 55, 56, 59, 60, 94, 122, 123, 132, 144, 147, 148, 159, 167, 171], [23, 32, 38, 39, 47, 49, 55, 56, 59, 60, 64, 94, 96, 102, 122, 123, 129, 144, 147, 148, 167], [18, 19, 21, 24, 28, 39, 49, 55, 56, 59, 60, 94, 122, 123, 142, 144, 147, 148, 161, 167, 172], [19, 21, 24, 28, 30, 39, 49, 55, 56, 59, 60, 94, 103, 114, 122, 123, 130, 144, 147, 148, 161, 167], [21, 22, 24, 28, 39, 49, 55, 56, 59, 60, 64, 94, 102, 116, 122, 123, 130, 144, 147, 148, 151, 159, 166, 167], [58, 92, 101, 111, 167], [22, 24, 28, 39, 49, 55, 56, 59, 60, 72, 82, 92, 94, 100, 116, 119, 122, 123, 128, 144, 146, 147, 148, 159, 167, 171], [42, 47, 53, 102, 114], [39, 49, 55, 56, 59, 60, 74, 86, 93, 94, 122, 123, 144, 147, 148, 167], [28, 34, 39, 49, 55, 56, 59, 60, 72, 74, 94, 98, 99, 122, 123, 139, 144, 147, 148, 162, 164, 166, 167], [34, 39, 49, 51, 55, 56, 59, 60, 62, 66, 72, 82, 94, 100, 112, 117, 122, 128, 140, 144, 147, 148, 167, 168], [32, 35, 54, 67, 71, 92, 111, 117, 126, 131, 132, 134, 137, 161, 165], [62, 98], [39, 49, 55, 56, 58, 59, 60, 76, 78, 94, 122, 123, 141, 144, 147, 148, 166, 167]] : List (List ℕ)).getD e []).foldr (fun i a => 2^Puncture.pos i ||| a) 0
def unit4 (w : ℕ → ℝ) := (∀ x ∈ D, 0 < w x) ∧ (∑ x ∈ D, w x) = 1
def fail4 (E : Finset ℕ) := ∃ w v : ℕ → ℝ, unit4 w ∧ unit4 v ∧ (∃ x ∈ D, w x ≠ v x) ∧
    ∀ i ∈ I \ E, (score w i)^2 = (score v i)^2
def wit (e : ℕ) : List (ℕ × ℕ × ℕ × ℕ) := ([[(159, 4, 14, 70), (14, 4, 70, 159), (68, 12, 101, 161), (162, 14, 99, 155), (134, 21, 26, 118), (46, 21, 129, 133)], [(16, 2, 10, 122), (23, 2, 10, 122), (39, 2, 10, 122), (49, 2, 10, 122), (55, 2, 10, 122), (56, 2, 10, 122), (59, 2, 10, 122), (60, 2, 10, 122), (94, 2, 10, 122), (123, 2, 10, 122), (144, 2, 10, 122), (147, 2, 10, 122), (148, 2, 10, 122), (167, 2, 10, 122), (151, 2, 12, 94), (119, 2, 21, 171), (10, 2, 23, 56), (122, 2, 23, 56), (27, 8, 16, 134), (2, 10, 122, 147), (74, 12, 14, 138), (79, 12, 107, 138), (171, 21, 103, 142)], [(10, 1, 23, 144), (16, 1, 23, 144), (39, 1, 23, 144), (49, 1, 23, 144), (55, 1, 23, 144), (56, 1, 23, 144), (59, 1, 23, 144), (60, 1, 23, 144), (94, 1, 23, 144), (122, 1, 23, 144), (123, 1, 23, 144), (147, 1, 23, 144), (148, 1, 23, 144), (167, 1, 23, 144), (23, 1, 55, 144), (124, 1, 119, 156), (144, 1, 148, 167), (26, 3, 10, 92), (137, 5, 24, 90), (31, 14, 16, 18)], [(94, 5, 7, 131), (130, 5, 140, 171), (25, 6, 8, 27), (34, 6, 8, 27), (8, 6, 25, 27), (99, 11, 19, 154), (163, 12, 16, 130), (63, 16, 151, 159), (105, 18, 107, 115), (81, 21, 25, 46), (174, 21, 25, 46), (35, 26, 152, 173), (14, 63, 131, 152)], [(166, 1, 57, 78), (124, 5, 35, 85), (80, 6, 16, 127), (128, 6, 28, 91), (91, 18, 130, 167), (115, 23, 137, 158), (111, 26, 30, 80)], [(99, 0, 108, 141), (107, 1, 20, 115), (18, 1, 25, 151), (20, 1, 107, 115), (151, 2, 9, 120), (65, 6, 103, 156), (88, 12, 20, 68), (96, 12, 20, 132), (93, 13, 14, 15), (161, 13, 15, 17), (172, 13, 15, 17), (56, 13, 127, 148), (129, 14, 99, 155), (38, 15, 19, 23), (165, 15, 63, 71), (12, 15, 129, 139), (154, 16, 23, 166), (133, 18, 22, 165), (159, 18, 107, 115), (171, 26, 92, 111)], [(33, 0, 82, 150), (25, 3, 8, 27), (34, 3, 8, 27), (8, 3, 25, 27), (83, 4, 5, 84), (128, 4, 5, 84), (18, 7, 12, 17), (19, 7, 12, 17), (21, 7, 12, 17), (24, 7, 12, 17), (28, 7, 12, 17), (39, 7, 12, 17), (49, 7, 12, 17), (55, 7, 12, 17), (56, 7, 12, 17), (59, 7, 12, 17), (60, 7, 12, 17), (94, 7, 12, 17), (122, 7, 12, 17), (123, 7, 12, 17), (144, 7, 12, 17), (147, 7, 12, 17), (148, 7, 12, 17), (167, 7, 12, 17), (17, 7, 12, 147), (157, 11, 18, 100), (53, 11, 117, 122), (7, 12, 17, 19), (35, 14, 134, 138), (12, 17, 18, 19), (38, 24, 28, 171)], [(158, 0, 19, 140), (70, 8, 18, 161), (18, 12, 17, 19), (21, 12, 17, 19), (24, 12, 17, 19), (28, 12, 17, 19), (39, 12, 17, 19), (49, 12, 17, 19), (55, 12, 17, 19), (56, 12, 17, 19), (59, 12, 17, 19), (60, 12, 17, 19), (94, 12, 17, 19), (122, 12, 17, 19), (123, 12, 17, 19), (144, 12, 17, 19), (147, 12, 17, 19), (148, 12, 17, 19), (167, 12, 17, 19), (19, 12, 17, 123), (17, 12, 19, 49), (103, 16, 151, 159), (12, 17, 18, 19), (58, 17, 158, 160), (53, 19, 21, 110), (109, 20, 22, 88), (51, 22, 23, 53), (116, 22, 23, 53)], [(17, 2, 87, 166), (34, 3, 25, 27), (55, 14, 41, 161), (15, 20, 134, 138), (171, 23, 27, 28), (39, 27, 122, 147), (49, 27, 122, 147), (56, 27, 122, 147), (59, 27, 122, 147), (60, 27, 122, 147), (94, 27, 122, 147), (123, 27, 122, 147), (144, 27, 122, 147), (148, 27, 122, 147), (167, 27, 122, 147)], [(35, 1, 57, 113), (147, 2, 12, 149), (130, 7, 12, 17), (37, 11, 119, 152), (129, 15, 141, 162), (72, 16, 159, 169)], [(49, 0, 30, 80), (16, 1, 2, 23), (39, 1, 2, 23), (55, 1, 2, 23), (56, 1, 2, 23), (59, 1, 2, 23), (60, 1, 2, 23), (94, 1, 2, 23), (122, 1, 2, 23), (123, 1, 2, 23), (144, 1, 2, 23), (147, 1, 2, 23), (148, 1, 2, 23), (167, 1, 2, 23), (23, 1, 2, 122), (105, 2, 6, 143), (74, 3, 5, 24), (112, 3, 7, 115), (117, 3, 22, 88), (88, 3, 22, 117), (130, 3, 27, 28), (45, 13, 127, 148), (48, 23, 28, 91)], [(14, 0, 39, 60), (49, 0, 39, 60), (55, 0, 39, 60), (56, 0, 39, 60), (59, 0, 39, 60), (94, 0, 39, 60), (122, 0, 39, 60), (123, 0, 39, 60), (144, 0, 39, 60), (147, 0, 39, 60), (148, 0, 39, 60), (167, 0, 39, 60), (42, 8, 122, 172), (76, 13, 21, 104), (165, 21, 22, 43)], [(79, 1, 107, 138), (147, 2, 9, 149), (133, 3, 11, 152), (139, 5, 15, 129), (17, 6, 7, 28), (18, 6, 7, 28), (19, 6, 7, 28), (21, 6, 7, 28), (24, 6, 7, 28), (39, 6, 7, 28), (49, 6, 7, 28), (55, 6, 7, 28), (56, 6, 7, 28), (59, 6, 7, 28), (60, 6, 7, 28), (94, 6, 7, 28), (122, 6, 7, 28), (123, 6, 7, 28), (144, 6, 7, 28), (148, 6, 7, 28), (167, 6, 7, 28), (28, 6, 7, 147), (130, 7, 9, 17), (104, 11, 103, 122), (75, 17, 44, 106), (30, 18, 20, 103), (57, 18, 20, 173), (121, 18, 20, 173), (16, 20, 47, 173), (153, 26, 88, 121), (99, 27, 139, 147)], [(73, 2, 12, 149), (157, 2, 87, 166), (49, 9, 39, 60), (55, 9, 39, 60), (56, 9, 39, 60), (59, 9, 39, 60), (94, 9, 39, 60), (122, 9, 39, 60), (123, 9, 39, 60), (144, 9, 39, 60), (147, 9, 39, 60), (148, 9, 39, 60), (167, 9, 39, 60), (39, 9, 123, 144), (60, 9, 123, 144), (18, 12, 19, 159)], [(49, 0, 39, 60), (55, 0, 39, 60), (56, 0, 39, 60), (59, 0, 39, 60), (94, 0, 39, 60), (122, 0, 39, 60), (123, 0, 39, 60), (144, 0, 39, 60), (147, 0, 39, 60), (148, 0, 39, 60), (167, 0, 39, 60), (93, 5, 13, 15), (157, 7, 12, 147)], [(132, 0, 25, 149), (39, 8, 27, 122), (49, 8, 27, 122), (55, 8, 27, 122), (56, 8, 27, 122), (59, 8, 27, 122), (60, 8, 27, 122), (94, 8, 27, 122), (123, 8, 27, 122), (144, 8, 27, 122), (147, 8, 27, 122), (148, 8, 27, 122), (167, 8, 27, 122), (122, 8, 27, 148), (159, 11, 21, 129), (37, 14, 128, 167), (171, 17, 21, 158), (21, 28, 59, 107)], [(39, 1, 2, 23), (49, 1, 2, 23), (55, 1, 2, 23), (56, 1, 2, 23), (59, 1, 2, 23), (60, 1, 2, 23), (94, 1, 2, 23), (122, 1, 2, 23), (123, 1, 2, 23), (144, 1, 2, 23), (147, 1, 2, 23), (148, 1, 2, 23), (167, 1, 2, 23), (23, 1, 2, 122), (64, 1, 3, 115), (129, 8, 35, 155), (38, 12, 13, 72), (102, 12, 22, 101), (96, 17, 100, 108), (32, 20, 21, 141), (47, 20, 21, 141)], [(142, 1, 2, 3), (161, 5, 13, 15), (172, 5, 13, 15), (18, 6, 7, 28), (19, 6, 7, 28), (21, 6, 7, 28), (24, 6, 7, 28), (39, 6, 7, 28), (49, 6, 7, 28), (55, 6, 7, 28), (56, 6, 7, 28), (59, 6, 7, 28), (60, 6, 7, 28), (94, 6, 7, 28), (122, 6, 7, 28), (123, 6, 7, 28), (144, 6, 7, 28), (147, 6, 7, 28), (148, 6, 7, 28), (167, 6, 7, 28), (28, 6, 7, 147)], [(19, 6, 7, 28), (21, 6, 7, 28), (24, 6, 7, 28), (39, 6, 7, 28), (49, 6, 7, 28), (55, 6, 7, 28), (56, 6, 7, 28), (59, 6, 7, 28), (60, 6, 7, 28), (94, 6, 7, 28), (122, 6, 7, 28), (123, 6, 7, 28), (144, 6, 7, 28), (147, 6, 7, 28), (148, 6, 7, 28), (167, 6, 7, 28), (28, 6, 7, 147), (114, 12, 13, 104), (30, 12, 20, 103), (130, 19, 26, 137), (161, 19, 26, 137), (103, 26, 45, 53)], [(166, 0, 89, 172), (159, 1, 26, 115), (102, 2, 27, 122), (64, 4, 89, 128), (151, 4, 89, 128), (21, 6, 7, 28), (24, 6, 7, 28), (39, 6, 7, 28), (49, 6, 7, 28), (55, 6, 7, 28), (56, 6, 7, 28), (59, 6, 7, 28), (60, 6, 7, 28), (94, 6, 7, 28), (122, 6, 7, 28), (123, 6, 7, 28), (144, 6, 7, 28), (147, 6, 7, 28), (148, 6, 7, 28), (167, 6, 7, 28), (28, 6, 7, 147), (116, 22, 99, 165), (130, 25, 104, 131), (22, 26, 28, 88)], [(111, 2, 137, 174), (92, 5, 24, 116), (58, 14, 74, 151), (101, 17, 158, 160), (167, 26, 30, 80)], [(119, 1, 2, 171), (128, 1, 5, 90), (92, 1, 38, 144), (59, 4, 96, 159), (24, 6, 7, 28), (39, 6, 7, 28), (49, 6, 7, 28), (55, 6, 7, 28), (56, 6, 7, 28), (60, 6, 7, 28), (94, 6, 7, 28), (122, 6, 7, 28), (123, 6, 7, 28), (144, 6, 7, 28), (147, 6, 7, 28), (148, 6, 7, 28), (167, 6, 7, 28), (28, 6, 7, 147), (22, 6, 88, 127), (159, 11, 15, 129), (72, 12, 16, 159), (171, 15, 17, 158), (146, 18, 20, 115), (82, 22, 101, 163), (100, 24, 32, 92), (116, 26, 118, 137)], [(47, 8, 13, 18), (53, 9, 13, 104), (102, 12, 16, 101), (42, 18, 20, 115), (114, 18, 26, 80)], [(86, 0, 5, 10), (39, 1, 2, 122), (49, 1, 2, 122), (55, 1, 2, 122), (56, 1, 2, 122), (59, 1, 2, 122), (60, 1, 2, 122), (94, 1, 2, 122), (123, 1, 2, 122), (144, 1, 2, 122), (147, 1, 2, 122), (148, 1, 2, 122), (167, 1, 2, 122), (122, 1, 55, 144), (74, 5, 82, 116), (93, 19, 69, 125)], [(74, 3, 5, 10), (166, 3, 25, 33), (34, 5, 113, 152), (39, 6, 7, 28), (49, 6, 7, 28), (55, 6, 7, 28), (56, 6, 7, 28), (59, 6, 7, 28), (60, 6, 7, 28), (94, 6, 7, 28), (122, 6, 7, 28), (123, 6, 7, 28), (144, 6, 7, 28), (147, 6, 7, 28), (148, 6, 7, 28), (167, 6, 7, 28), (28, 6, 7, 147), (72, 9, 13, 104), (162, 12, 19, 104), (139, 13, 21, 40), (98, 20, 21, 42), (99, 20, 21, 42), (164, 20, 21, 42)], [(117, 0, 1, 80), (140, 0, 21, 141), (51, 1, 3, 115), (62, 1, 3, 115), (66, 1, 3, 115), (128, 1, 3, 115), (168, 1, 3, 115), (112, 1, 26, 173), (39, 3, 5, 123), (49, 3, 5, 123), (55, 3, 5, 123), (56, 3, 5, 123), (59, 3, 5, 123), (60, 3, 5, 123), (94, 3, 5, 123), (122, 3, 5, 123), (144, 3, 5, 123), (147, 3, 5, 123), (148, 3, 5, 123), (167, 3, 5, 123), (34, 3, 8, 27), (72, 5, 24, 113), (100, 12, 89, 155), (82, 16, 101, 163)], [(134, 0, 21, 118), (71, 1, 112, 122), (92, 2, 3, 10), (126, 2, 137, 174), (35, 3, 152, 173), (117, 6, 16, 127), (165, 11, 16, 122), (131, 11, 16, 151), (111, 11, 103, 122), (32, 17, 22, 76), (67, 17, 22, 76), (137, 18, 19, 130), (161, 18, 19, 130), (132, 20, 25, 131), (54, 23, 25, 91)], [(98, 8, 91, 151), (62, 10, 12, 20)], [(78, 0, 19, 140), (141, 0, 89, 155), (39, 6, 7, 147), (49, 6, 7, 147), (55, 6, 7, 147), (56, 6, 7, 147), (59, 6, 7, 147), (60, 6, 7, 147), (94, 6, 7, 147), (122, 6, 7, 147), (123, 6, 7, 147), (144, 6, 7, 147), (148, 6, 7, 147), (167, 6, 7, 147), (147, 7, 12, 17), (58, 14, 18, 126), (166, 19, 41, 49), (76, 25, 120, 122)]] : List (List (ℕ × ℕ × ℕ × ℕ))).getD e []
lemma parentSum (d : ℕ → ℝ) : (∑ i ∈ Finset.range 29, score d i) = 23 * ∑ x ∈ D, d x := by
  have cnt (x : ℕ) (hx : x ∈ D) :
      ((range 29).filter (fun i => hit x i)).card = 3 := by
    have e : ((range 29).filter (fun i => hit x i)) = parents x := by
      unfold parents
      rw [← point_eq hx]
      ext i
      constructor
      · intro h
        obtain ⟨hi,hh⟩ := mem_filter.mp h
        have hi' := mem_range.mp hi
        exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega : i < 175),hh⟩,Nat.mod_eq_of_lt hi'⟩
      · intro h
        obtain ⟨j,hj,rfl⟩ := mem_image.mp h
        exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 29)),
          (mem_filter.mp (par (mem_filter.mpr ⟨hx,(mem_filter.mp hj).2⟩ : x ∈ R j))).2⟩
    rw [e]
    exact three_labels ⟨x,mem_range.mp hx⟩
  have s : (∑ i ∈ range 29, ∑ x ∈ R i, d x) = 3 * ∑ x ∈ D, d x := by
    simp only [R,sum_filter]
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [← sum_filter,sum_const,cnt x hx,nsmul_eq_mul]
    norm_num
  simp only [score,sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,← mul_sum,s]
  push_cast
  ring
open Puncture in
lemma volZero (a b c d : Puncture.V) (h : Puncture.vol a b c d = 0) :
    ∃ l : Fin 4 → ℝ, l ≠ 0 ∧ ∀ v ∈ ({a,b,c,d} : Finset Puncture.V), ∑ u, l u * (v u : ℝ) = 0 := by
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => ((![d,a,b,c] i j : ℤ) : ℝ)
  have hd : M.det = 0 := by
    have hh : (vol a b c d : ℝ) = 0 := by rw [h];norm_num
    rw [Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_succ,Matrix.det_fin_three, Matrix.submatrix_apply, M, Matrix.of_apply]
    norm_num [vol,bil,normal,minor,Fin.succAbove,Fin.succ] at hh ⊢
    linarith only [hh]
  obtain ⟨l,hl,e⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  refine ⟨l,hl,?_⟩
  have u (i : Fin 4) : (∑ j, l j * M i j) = 0 := by
    simpa only [Matrix.mulVec,dotProduct,Pi.zero_apply,mul_comm] using congrFun e i
  intro v hv
  simp only [mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact u 1
  · exact u 2
  · exact u 3
  · exact u 0
def hasBits (i j k : ℕ) (a b c : Bool) : Bool :=
  (List.range 171).any fun x => ((rb i).testBit x == a) && ((rb j).testBit x == b) && ((rb k).testBit x == c)
def balanced (i j k : ℕ) : Bool :=
  hasBits i j k false false false &&
  ((hasBits i j k true true false && hasBits i j k true false true && hasBits i j k false true true) ||
   (hasBits i j k true false false && hasBits i j k false true false && hasBits i j k false false true && hasBits i j k true true true))
lemma extractBits {i j k : ℕ} {a b c : Bool} (h : hasBits i j k a b c = true) :
    ∃ x ∈ D, (x ∈ R i ↔ a = true) ∧ (x ∈ R j ↔ b = true) ∧ (x ∈ R k ↔ c = true) := by
  simp only [hasBits,List.any_eq_true,List.mem_range,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨x,hx,⟨ha,hb⟩,hc⟩ := h
  have hd : x ∈ D := mem_range.mpr hx
  exact ⟨x,hd,by simp only [R,mem_filter,hd,true_and]; simp [hit,ha,hb,hc]⟩
theorem balance (i j k : ℕ) (h : balanced i j k = true) :
    ∃ m : ℕ → ℝ, (∀ x ∈ D, 0 < m x) ∧ Half m (R i) ∧ Half m (R j) ∧ Half m (R k) := by
  let a : ℝ := 2*((R i).card:ℝ)-D.card
  let b : ℝ := 2*((R j).card:ℝ)-D.card
  let c : ℝ := 2*((R k).card:ℝ)-D.card
  let L := |a|+|b|+|c|
  have hp : 0 ≤ L := by unfold L;positivity
  simp only [balanced,Bool.and_eq_true,Bool.or_eq_true] at h
  obtain ⟨h0,h⟩ := h
  rcases h with ⟨⟨h3,h5⟩,h6⟩|⟨⟨⟨h1,h2⟩,h4⟩,h7⟩
  · obtain ⟨x0,d0,i0,j0,k0⟩ := extractBits h0
    obtain ⟨x3,d3,i3,j3,k3⟩ := extractBits h3
    obtain ⟨x5,d5,i5,j5,k5⟩ := extractBits h5
    obtain ⟨x6,d6,i6,j6,k6⟩ := extractBits h6
    simp only [Bool.false_eq_true,iff_false,iff_true] at i0 j0 k0 i3 j3 k3 i5 j5 k5 i6 j6 k6
    have p0 : 0 ≤ L+a+b+c := by unfold L; linarith [le_abs_self a,neg_le_abs a,le_abs_self b,neg_le_abs b,le_abs_self c,neg_le_abs c]
    have p3 : 0 ≤ L-a-b+c := by unfold L; linarith [le_abs_self a,neg_le_abs a,le_abs_self b,neg_le_abs b,le_abs_self c,neg_le_abs c]
    have p5 : 0 ≤ L-a+b-c := by unfold L; linarith [le_abs_self a,neg_le_abs a,le_abs_self b,neg_le_abs b,le_abs_self c,neg_le_abs c]
    have p6 : 0 ≤ L+a-b-c := by unfold L; linarith [le_abs_self a,neg_le_abs a,le_abs_self b,neg_le_abs b,le_abs_self c,neg_le_abs c]
    refine ⟨fun x => 4 + (if x = x0 then L+a+b+c else 0) + (if x = x3 then L-a-b+c else 0) + (if x = x5 then L-a+b-c else 0) + (if x = x6 then L+a-b-c else 0), ?_, ?_, ?_, ?_⟩
    · intro x hx
      have z0 : 0 ≤ (if x = x0 then L+a+b+c else 0) := by split <;> [exact p0;exact le_rfl]
      have z3 : 0 ≤ (if x = x3 then L-a-b+c else 0) := by split <;> [exact p3;exact le_rfl]
      have z5 : 0 ≤ (if x = x5 then L-a+b-c else 0) := by split <;> [exact p5;exact le_rfl]
      have z6 : 0 ≤ (if x = x6 then L+a-b-c else 0) := by split <;> [exact p6;exact le_rfl]
      linarith only [z0, z3, z5, z6]
    · simp only [Half,sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq', d0, d3, d5, d6, i0, i3, i5, i6,ite_true,ite_false]
      dsimp only [a,b,c]
      ring
    · simp only [Half,sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq', d0, d3, d5, d6, j0, j3, j5, j6,ite_true,ite_false]
      dsimp only [a,b,c]
      ring
    · simp only [Half,sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq', d0, d3, d5, d6, k0, k3, k5, k6,ite_true,ite_false]
      dsimp only [a,b,c]
      ring
  · obtain ⟨x0,d0,i0,j0,k0⟩ := extractBits h0
    obtain ⟨x1,d1,i1,j1,k1⟩ := extractBits h1
    obtain ⟨x2,d2,i2,j2,k2⟩ := extractBits h2
    obtain ⟨x4,d4,i4,j4,k4⟩ := extractBits h4
    obtain ⟨x7,d7,i7,j7,k7⟩ := extractBits h7
    simp only [Bool.false_eq_true,iff_false,iff_true] at i0 j0 k0 i1 j1 k1 i2 j2 k2 i4 j4 k4 i7 j7 k7
    have p0 : 0 ≤ L := by unfold L; linarith [le_abs_self a,neg_le_abs a,le_abs_self b,neg_le_abs b,le_abs_self c,neg_le_abs c]
    have p1 : 0 ≤ L-a := by unfold L; linarith [le_abs_self a,neg_le_abs a,le_abs_self b,neg_le_abs b,le_abs_self c,neg_le_abs c]
    have p2 : 0 ≤ L-b := by unfold L; linarith [le_abs_self a,neg_le_abs a,le_abs_self b,neg_le_abs b,le_abs_self c,neg_le_abs c]
    have p4 : 0 ≤ L-c := by unfold L; linarith [le_abs_self a,neg_le_abs a,le_abs_self b,neg_le_abs b,le_abs_self c,neg_le_abs c]
    have p7 : 0 ≤ 2*L-a-b-c := by unfold L; linarith [le_abs_self a,neg_le_abs a,le_abs_self b,neg_le_abs b,le_abs_self c,neg_le_abs c]
    refine ⟨fun x => 2 + (if x = x0 then L else 0) + (if x = x1 then L-a else 0) + (if x = x2 then L-b else 0) + (if x = x4 then L-c else 0) + (if x = x7 then 2*L-a-b-c else 0), ?_, ?_, ?_, ?_⟩
    · intro x hx
      have z0 : 0 ≤ (if x = x0 then L else 0) := by split <;> [exact p0;exact le_rfl]
      have z1 : 0 ≤ (if x = x1 then L-a else 0) := by split <;> [exact p1;exact le_rfl]
      have z2 : 0 ≤ (if x = x2 then L-b else 0) := by split <;> [exact p2;exact le_rfl]
      have z4 : 0 ≤ (if x = x4 then L-c else 0) := by split <;> [exact p4;exact le_rfl]
      have z7 : 0 ≤ (if x = x7 then 2*L-a-b-c else 0) := by split <;> [exact p7;exact le_rfl]
      linarith only [z0, z1, z2, z4, z7]
    · simp only [Half,sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq', d0, d1, d2, d4, d7, i0, i1, i2, i4, i7,ite_true,ite_false]
      dsimp only [a,b,c]
      ring
    · simp only [Half,sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq', d0, d1, d2, d4, d7, j0, j1, j2, j4, j7,ite_true,ite_false]
      dsimp only [a,b,c]
      ring
    · simp only [Half,sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq', d0, d1, d2, d4, d7, k0, k1, k2, k4, k7,ite_true,ite_false]
      dsimp only [a,b,c]
      ring
lemma smallSystem4 (A : Finset ℕ) (ha : A.card ≤ 169) :
    ∃ d : ℕ → ℝ, (∑ x ∈ D, d x) = 0 ∧ (∃ x ∈ D, d x ≠ 0) ∧ ∀ i ∈ A, score d i = 0 := by
  classical
  let ext4 := fun (v : ↥D → ℝ) (x : ℕ) => if h : x ∈ D then v ⟨x,h⟩ else 0
  let B := fun i : Option ↥A => i.elim D (fun j => R j.val)
  let F : (↥D → ℝ) →ₗ[ℝ] (Option ↥A → ℝ) :=
    { toFun := fun v i => ∑ x ∈ B i, ext4 v x
      map_add' := by
        intro v w
        funext i
        simp only [Pi.add_apply,← sum_add_distrib]
        apply sum_congr rfl
        intro x _
        dsimp only [ext4]
        split <;> simp
      map_smul' := by
        intro c v
        funext i
        simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
        apply sum_congr rfl
        intro x _
        dsimp only [ext4]
        split <;> simp }
  have hn : ¬ Function.Injective F := by
    intro hi
    have hi' := LinearMap.finrank_le_finrank_of_injective hi
    simp only [Module.finrank_pi,Fintype.card_option,Fintype.card_coe] at hi'
    have hc : D.card = 171 := card_range _
    omega
  rw [← LinearMap.ker_eq_bot] at hn
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have h (i : Option ↥A) : (∑ x ∈ B i, ext4 v x) = 0 :=
    congrFun (LinearMap.mem_ker.mp hv) i
  have ht : (∑ x ∈ D, ext4 v x) = 0 := h none
  refine ⟨ext4 v,ht,?_,?_⟩
  · by_contra! he
    apply hne
    funext x
    simpa [ext4,x.property] using he x.val x.property
  · intro i hi
    have e : (∑ x ∈ R i, ext4 v x) = 0 := h (some ⟨i,hi⟩)
    rw [score,ht,e,mul_zero,sub_zero]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
lemma dvNonzero4 (e : ℕ) (l : Fin 4 → ℝ) (hl : l ≠ 0) :
    ∃ a ∈ I, (∑ u, l u * (dv e a u : ℝ)) ≠ 0 := by
  by_contra! h
  have aux (i : ℕ) (hi : 29 ≤ i) (hi' : i < 175) :
      l 0 * (vec i 0 : ℝ) + l 1 * (vec i 1 : ℝ) + l 2 * (vec i 2 : ℝ) + l 3 * (vec i 3 : ℝ) = 0 := by
    simpa [Fin.sum_univ_succ,dv,not_lt.mpr hi,add_assoc] using h i (mem_range.mpr hi')
  have h29 := aux 29 (by decide) (by decide)
  rw [show vec 29 0 = 11 by decide +kernel,show vec 29 1 = -16 by decide +kernel,show vec 29 2 = 8 by decide +kernel,show vec 29 3 = 89 by decide +kernel] at h29
  have h30 := aux 30 (by decide) (by decide)
  rw [show vec 30 0 = -27 by decide +kernel,show vec 30 1 = -6 by decide +kernel,show vec 30 2 = 4 by decide +kernel,show vec 30 3 = 36 by decide +kernel] at h30
  have h31 := aux 31 (by decide) (by decide)
  rw [show vec 31 0 = -7 by decide +kernel,show vec 31 1 = 46 by decide +kernel,show vec 31 2 = -37 by decide +kernel,show vec 31 3 = -114 by decide +kernel] at h31
  have h32 := aux 32 (by decide) (by decide)
  rw [show vec 32 0 = -4 by decide +kernel,show vec 32 1 = 0 by decide +kernel,show vec 32 2 = -31 by decide +kernel,show vec 32 3 = 18 by decide +kernel] at h32
  norm_num at h29 h30 h31 h32
  apply hl
  funext u
  fin_cases u <;> norm_num <;> linarith only [h29,h30,h31,h32]
theorem dimRev {e f i j k : ℕ} (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I) (he : e ∈ I) (hf : f ∈ I)
    (hc : ({e,f,i,j,k} : Finset ℕ).card = 5)
    (hz : (29 ≤ e ∧ 29 ≤ f ∧ 29 ≤ i ∧ 29 ≤ j ∧ 29 ≤ k) ∨
      (e < 29 ∧ Puncture.vol (dv e i) (dv e j) (dv e k) (dv e f) = 0)) :
    ∃ d : ℕ → ℝ, (∑ x ∈ D, d x) = 0 ∧ (∃ x ∈ D, d x ≠ 0) ∧
      ∀ a ∈ I, a ∉ ({e,f,i,j,k} : Finset ℕ) → score d a = 0 := by
  classical
  let B : Finset ℕ := {e,f,i,j,k}
  have sub : B ⊆ I := by
    intro a ha
    simp only [B,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl <;> assumption
  have par (d : ℕ → ℝ) (hd : (∑ x ∈ D, d x) = 0) :
      (∑ a ∈ I, if a < 29 then score d a else 0) = 0 := by
    rw [← sum_filter,show I.filter (fun a => a < 29) = range 29 by
      ext a; simp [I];omega,parentSum,hd,mul_zero]
  have rel : ∃ w : ℕ → ℝ, (∀ a ∈ B, w a = 0) ∧ (∃ a ∈ I, w a ≠ 0) ∧
      ∀ d : ℕ → ℝ, (∑ x ∈ D, d x) = 0 → ∑ a ∈ I, w a * score d a = 0 := by
    rcases hz with ⟨ee,ff,ii,jj,kk⟩|⟨eh,hv⟩
    · refine ⟨fun a => if a < 29 then 1 else 0,?_,⟨0,mem_range.mpr (by decide),by simp⟩,?_⟩
      · simp [B,ee,ff,ii,jj,kk]
      · intro d hd
        simpa only [ite_mul,one_mul,zero_mul] using par d hd
    obtain ⟨l,hl,hh⟩ := volZero _ _ _ _ hv
    refine ⟨fun a => ∑ u, l u * (dv e a u : ℝ),?_,dvNonzero4 e l hl,?_⟩
    · intro a ha
      simp only [B, mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl
      · simp [dv,eh]
      all_goals apply hh; simp
    · intro d hd
      simp only [sum_mul]
      rw [sum_comm]
      apply sum_eq_zero
      intro u _
      simp only [dv,Int.cast_sub,apply_ite (Int.cast (R:=ℝ)),Int.cast_zero,mul_assoc,← mul_sum,
        sub_mul,ite_mul,zero_mul,sum_sub_distrib,annihilate]
      have z := congrArg (fun x : ℝ => (vec e u : ℝ) * x) (par d hd)
      simp only [mul_sum,mul_ite,mul_zero] at z
      rw [z,sub_zero,mul_zero]
  obtain ⟨w,wb,⟨a,ha,hwa⟩,hw⟩ := rel
  have hat : a ∈ I \ B := mem_sdiff.mpr ⟨ha,fun hb => hwa (wb a hb)⟩
  have ca : ((I \ B).erase a).card ≤ 169 := by
    rw [card_erase_of_mem hat,card_sdiff_of_subset sub,show B.card = 5 from hc,show I.card = 175 from card_range _]
  obtain ⟨d,hd,hne,hz⟩ := smallSystem4 _ ca
  refine ⟨d,hd,hne,?_⟩
  intro b hb hbn
  by_cases hba : b = a
  · subst b
    have z := hw d hd
    rw [sum_eq_single_of_mem a ha] at z
    · exact (mul_eq_zero.mp z).resolve_left hwa
    · intro c hc hca
      by_cases hm : c ∈ B
      · rw [wb c hm,zero_mul]
      · rw [hz c (mem_erase.mpr ⟨hca,mem_sdiff.mpr ⟨hc,hm⟩⟩),mul_zero]
  exact hz b (mem_erase.mpr ⟨hba,mem_sdiff.mpr ⟨hb,hbn⟩⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem fromDim {e f i j k : ℕ} (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I) (he : e ∈ I) (hf : f ∈ I)
    (hc : ({e,f,i,j,k} : Finset ℕ).card = 5)
    (hz : (29 ≤ e ∧ 29 ≤ f ∧ 29 ≤ i ∧ 29 ≤ j ∧ 29 ≤ k) ∨
      (e < 29 ∧ Puncture.vol (dv e i) (dv e j) (dv e k) (dv e f) = 0))
    (hb : balanced i j k = true) : fail4 {e,f} := by
  obtain ⟨d,hd,⟨x,hx,hn⟩,hh⟩ := dimRev hi hj hk he hf hc hz
  obtain ⟨m,hm,mi,mj,mk⟩ := balance i j k hb
  let L := (∑ a ∈ D, |d a| / m a) + 1
  have hnn (a) (ha : a ∈ D) : 0 ≤ |d a| / m a :=
    div_nonneg (abs_nonneg _) (hm a ha).le
  have hl : 0 < L := by
    unfold L
    exact add_pos_of_nonneg_of_pos (sum_nonneg (f := fun a => |d a| / m a) hnn) zero_lt_one
  have lt (a) (ha : a ∈ D) : |d a| < L * m a := by
    apply (div_lt_iff₀ (hm a ha)).mp
    exact lt_of_le_of_lt (single_le_sum (f := fun b => |d b| / m b) hnn ha)
      (lt_add_one _)
  let t := L * ∑ a ∈ D, m a
  have ht : 0 < t := by unfold t;exact mul_pos hl (sum_pos hm ⟨x,hx⟩)
  let w := fun a => (L * m a + d a) / t
  let v := fun a => (L * m a - d a) / t
  have sd (A : Finset ℕ) (g : ℕ → ℝ) : (∑ a ∈ A, g a / t) = (∑ a ∈ A, g a) / t := by
    simp only [div_eq_mul_inv, sum_mul]
  refine ⟨w,v,⟨?_,?_⟩,⟨?_,?_⟩,⟨x,hx,?_⟩,?_⟩
  · intro a ha
    exact div_pos (by linarith only [(abs_lt.mp (lt a ha)).1]) ht
  · unfold w
    rw [sd,sum_add_distrib,hd,add_zero,← mul_sum]
    exact div_self ht.ne'
  · intro a ha
    exact div_pos (sub_pos.mpr (abs_lt.mp (lt a ha)).2) ht
  · unfold v
    rw [sd,sum_sub_distrib,hd,sub_zero,← mul_sum]
    exact div_self ht.ne'
  · intro h
    have h' : L * m x + d x = L * m x - d x := by
      simpa only [w,v,div_mul_cancel₀ _ ht.ne'] using congrArg (fun z => z * t) h
    apply hn
    linarith only [h']
  · intro a ha
    obtain ⟨ha,hout⟩ := mem_sdiff.mp ha
    have rw1 : score w a = (L * score m a + score d a) / t := by
      simp only [score,w,sd,sum_add_distrib,← mul_sum]
      ring
    have rw2 : score v a = (L * score m a - score d a) / t := by
      simp only [score,v,sd,sum_sub_distrib,← mul_sum]
      ring
    rw [rw1,rw2]
    by_cases ha' : a ∈ ({e,f,i,j,k} : Finset ℕ)
    · have hs : score m a = 0 := by
        simp only [mem_insert,mem_singleton] at ha' hout
        have hs' : a = i ∨ a = j ∨ a = k :=
          (ha'.resolve_left (fun h => hout (Or.inl h))).resolve_left (fun h => hout (Or.inr h))
        unfold score
        apply sub_eq_zero.mpr
        rcases hs' with rfl|rfl|rfl
        · exact mi.symm
        · exact mj.symm
        · exact mk.symm
      rw [hs]
      ring
    · rw [hh a ha ha',add_zero,sub_zero]
def revTest (e : ℕ) (t : ℕ × ℕ × ℕ × ℕ) :=
  let (f,i,j,k) := t
  decide (i < 175 ∧ j < 175 ∧ k < 175 ∧ ({e,f,i,j,k} : Finset ℕ).card = 5 ∧
    Puncture.vol (dv e i) (dv e j) (dv e k) (dv e f) = 0) && balanced i j k
set_option maxHeartbeats 250000000 in
set_option maxRecDepth 16384 in
lemma revChecked : ∀ e : Fin 29,
    mask4 e = Puncture.mask ((wit e).map fun t => Puncture.pos t.1) ∧
    (wit e).all (revTest e) = true := by decide +kernel
lemma threeChecked : balanced 29 141 172 = true ∧ balanced 30 142 173 = true ∧
    balanced 31 91 157 = true := by decide +kernel
theorem reverse4 (e f : ℕ) (hef : e < f) (hf : f < 175)
    (h : 29 ≤ e ∨ (mask4 e).testBit (Puncture.pos f) = true) : fail4 {e,f} := by
  have heI : e ∈ I := mem_range.mpr (hef.trans hf)
  have hfI : f ∈ I := mem_range.mpr hf
  by_cases he : e < 29
  · obtain ⟨eq,chk⟩ := revChecked ⟨e,he⟩
    have hh := h.resolve_left (not_le.mpr he)
    change mask4 e = _ at eq
    rw [eq,Puncture.mark] at hh
    obtain ⟨⟨g,i,j,k⟩,ht,eqg⟩ := List.mem_map.mp hh
    have eg : g = f := by simp only [Puncture.pos] at eqg;omega
    subst g
    have heq : revTest e (f,i,j,k) = true := List.all_eq_true.mp chk _ ht
    simp only [revTest,Bool.and_eq_true,decide_eq_true_eq] at heq
    obtain ⟨⟨hi,hj,hk,hc,hz⟩,hb⟩ := heq
    exact fromDim (mem_range.mpr hi) (mem_range.mpr hj) (mem_range.mpr hk) heI hfI hc (.inr ⟨he,hz⟩) hb
  have aux (i j k : ℕ) (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I) (hb : balanced i j k = true)
      (hz : 29 ≤ i ∧ 29 ≤ j ∧ 29 ≤ k) (hc : ({i,j,k} : Finset ℕ).card = 3)
      (h1 : e ∉ ({i,j,k} : Finset ℕ)) (h2 : f ∉ ({i,j,k} : Finset ℕ)) : fail4 {e,f} := by
    apply fromDim hi hj hk heI hfI _ (.inl ⟨by omega,by omega,hz⟩) hb
    rw [card_insert_of_notMem (by simp [hef.ne,h1]),card_insert_of_notMem h2,hc]
  by_cases a : e ∉ ({29,141,172} : Finset ℕ) ∧ f ∉ ({29,141,172} : Finset ℕ)
  · exact aux 29 141 172 (by decide) (by decide) (by decide) threeChecked.1 (by decide) (by decide) a.1 a.2
  by_cases b : e ∉ ({30,142,173} : Finset ℕ) ∧ f ∉ ({30,142,173} : Finset ℕ)
  · exact aux 30 142 173 (by decide) (by decide) (by decide) threeChecked.2.1 (by decide) (by decide) b.1 b.2
  apply aux 31 91 157 (by decide) (by decide) (by decide) threeChecked.2.2 (by decide) (by decide)
  all_goals simp only [mem_insert,mem_singleton] at a b ⊢;omega
open scoped Classical
open Puncture (independent equation)
namespace Double4
open Puncture (V normal vol bil)
abbrev Ten := Fin 10 → ℤ
def dot10 (a b : Ten) := a 0*b 0 + a 1*b 1 + a 2*b 2 + a 3*b 3 + a 4*b 4 +
  a 5*b 5 + a 6*b 6 + a 7*b 7 + a 8*b 8 + a 9*b 9
def ix (e f : ℕ) := 175*e+f
def pos (e f : ℕ) := 56*(ix e f)+55
def steps : ℕ := (2^(56*175*29)-1)/(2^56-1)
def heads : ℕ := steps * 2^55
def bias : ℤ := ↑(heads + steps)
def ind (i : ℕ) : ℤ := if i < 29 then 1 else 0
def wedge (e f : ℕ) (i j : Fin 4) : ℤ := vec e i * vec f j - vec e j * vec f i
def biv (e f : ℕ) : Ten := ![dv e f 0,dv e f 1,dv e f 2,dv e f 3,
    wedge e f 0 1,wedge e f 0 2,wedge e f 0 3,wedge e f 1 2,wedge e f 1 3,wedge e f 2 3]
def val (a : Fin 5) (i : ℕ) := if h : a.val < 4 then vec i ⟨a.val,h⟩ else ind i
def left (a : Fin 5) : ℤ := (List.range 29).foldr (fun i z => val a i + 2^9800 * z) 0
def right (a : Fin 5) : ℤ := (List.range 175).foldr (fun i z => val a i + 2^56 * z) 0
def baseL (e : ℕ) : ℤ := 2^(9800*e)
def baseR (f : ℕ) : ℤ := 2^(56*f)
def topL (a : Fin 5) (e : ℕ) := (left a + baseL e*2^9799)/(baseL e*2^9800)
def topR (a : Fin 5) (f : ℕ) := (right a + baseR f*2^55)/(baseR f*2^56)
def remL (a : Fin 5) (e : ℕ) := left a - baseL e * (2^9800 * topL a e + val a e)
def remR (a : Fin 5) (f : ℕ) := right a - baseR f * (2^56 * topR a f + val a f)
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 16384 in
lemma ranges :
    (∀ a : Fin 5, ∀ e : Fin 29, |remL a e| * 2^9791 ≤ baseL e ∧ |val a e| ≤ 256) ∧
    (∀ a : Fin 5, ∀ f : Fin 175, |remR a f| * 2^47 ≤ baseR f) ∧
    (∀ a : Fin 5, |right a| ≤ 2^9753) := by decide +kernel

def width (e f : ℕ) := baseL e * baseR f
structure Slice (e f : ℕ) (x y : ℤ) (n : ℕ) : Prop where
  ok : ∃ q t : ℤ, x = width e f * (2^56 * q + y) + t ∧ |t| * (2:ℤ)^n ≤ width e f

set_option maxHeartbeats 4000000 in
lemma prod (a b : Fin 5) {e f : ℕ} (he : e < 29) (hf : f < 175) :
    Slice e f (left a * right b) (val a e * val b f) 37 := by
  have u := ranges.1 a ⟨e,he⟩
  have v := ranges.2.1 b ⟨f,hf⟩
  have w := ranges.2.2 b
  change |remL a e| * 2^9791 ≤ baseL e ∧ |val a e| ≤ 256 at u
  change |remR b f| * 2^47 ≤ baseR f at v
  have le : 0 < baseL e := by unfold baseL; positivity
  have lf : 0 < baseR f := by unfold baseR; positivity
  have split : (2:ℤ)^9800 = 2^56 * baseR f * 2^(9744-56*f) := by
    unfold baseR
    rw [← pow_add,← pow_add,show 56+56*f+(9744-56*f)=9800 by omega]
  refine ⟨⟨2^(9744-56*f)*topL a e * right b + val a e * topR b f,
    remL a e * right b + baseL e * val a e * remR b f,?_,?_⟩⟩
  · unfold width remL remR
    rw [split]
    ring
  · have A : |remL a e * right b| * 2^38 ≤ baseL e * baseR f := by
      rw [abs_mul,mul_assoc]
      apply le_trans _ (le_mul_of_one_le_right le.le (show 1 ≤ baseR f by omega))
      apply le_trans _ u.1
      exact mul_le_mul_of_nonneg_left (by
        calc |right b| * 2^38 ≤ 2^9753 * 2^38 := mul_le_mul_of_nonneg_right w (by positivity)
             _ = _ := by rw [← pow_add])  (abs_nonneg _)
    have B : |baseL e * val a e * remR b f| * 2^38 ≤ baseL e * baseR f := by
      rw [abs_mul,abs_mul,abs_of_pos le,mul_assoc,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ le.le
      rw [← mul_assoc]
      calc
        _ ≤ 256 * |remR b f| * 2^38 := by gcongr; exact u.2
        _ ≤ |remR b f| * 2^47 := by linarith [abs_nonneg (remR b f)]
        _ ≤ _ := v
    unfold width
    linarith only [A,B,abs_add_le (remL a e * right b) (baseL e * val a e * remR b f)]
def paired (a b : Fin 5) := left a * right b - left b * right a
def big : Ten := ![paired 4 0, paired 4 1, paired 4 2, paired 4 3,
   paired 0 1,paired 0 2,paired 0 3,paired 1 2,paired 1 3,paired 2 3]

lemma wp {e f : ℕ} : 0 < width e f := by unfold width baseL baseR; positivity

lemma sl (a b : Fin 5) {e f : ℕ} (he : e < 29) (hf : f < 175) :
    Slice e f (paired a b) (val a e * val b f - val b e * val a f) 36 := by
  obtain ⟨q,t,eq,h⟩ := (prod a b he hf).ok
  obtain ⟨r,s,er,g⟩ := (prod b a he hf).ok
  refine ⟨⟨q-r,t-s,?_,?_⟩⟩
  · rw [paired,eq,er];ring
  · linarith only [h,g,abs_sub t s]

set_option maxHeartbeats 3000000 in
lemma decom {e f : ℕ} (he : e < 29) (hf : f < 175) (i : Fin 10) :
    Slice e f (big i) (biv e f i) 36 := by
  have H (a : Fin 4) : Slice e f (paired 4 a.castSucc) (dv e f a) 36 := by
    have u := sl 4 a.castSucc he hf
    have ff : val a.castSucc f = vec f a := by simp [val,a.isLt]
    have ee : val a.castSucc e = vec e a := by simp [val,a.isLt]
    rw [ee,ff,show val 4 e = 1 by change ind e = _;simp [ind,he], show val 4 f = ind f by rfl] at u
    by_cases h : f < 29 <;> simpa [ind,h,dv] using u
  fin_cases i
  · exact H 0
  · exact H 1
  · exact H 2
  · exact H 3
  · exact sl 0 1 he hf
  · exact sl 0 2 he hf
  · exact sl 0 3 he hf
  · exact sl 1 2 he hf
  · exact sl 1 3 he hf
  · exact sl 2 3 he hf

def small10 (a : Ten) := ∀ i, |a i| ≤ 2^28
instance (a : Ten) : Decidable (small10 a) := by unfold small10;infer_instance

set_option maxHeartbeats 6000000 in
lemma dotSlice {e f : ℕ} (he : e < 29) (hf : f < 175) {a : Ten} (ha : small10 a)
    (hz : dot10 a (biv e f) = 0) :
    ∃ q t : ℤ, dot10 a big = width e f * 2^56 * q + t ∧ |2*t| ≤ width e f := by
  choose q t h g using fun i => (decom he hf i).ok
  refine ⟨dot10 a q,dot10 a t,?_,?_⟩
  · have hh : dot10 a big = width e f * 2^56 * dot10 a q + dot10 a t + width e f * dot10 a (biv e f) := by
      unfold dot10
      simp only [h]
      ring
    rwa [hz,mul_zero,add_zero] at hh
  · have H (i) : 20*|a i*t i| ≤ width e f := by
      rw [abs_mul]
      linarith only [mul_le_mul_of_nonneg_right (ha i) (abs_nonneg (t i)),g i,abs_nonneg (t i)]
    have b (i) := abs_le.mp (show |20*(a i*t i)| ≤ width e f by rw [abs_mul,abs_of_pos (by decide : (0:ℤ)<20)];exact H i)
    rw [abs_le]
    unfold dot10
    constructor <;> linarith only [b 0,b 1,b 2,b 3,b 4,b 5,b 6,b 7,b 8,b 9]
lemma geom (n : ℕ) : ∃ z : ℤ, 0 ≤ z ∧ 2^(56*n) = (2^56-1)*z + 1 := by
  induction n with
  | zero => exact ⟨0,by decide,by norm_num⟩
  | succ n h =>
    obtain ⟨z,hz,e⟩ := h
    refine ⟨2^56*z+1,by positivity,?_⟩
    rw [Nat.mul_succ,pow_add,e]
    ring

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16384 in
lemma offset {e f : ℕ} (he : e < 29) (hf : f < 175) :
    ∃ r s : ℤ, bias = width e f * (2^56*r + 2^55) + s ∧
    width e f ≤ s ∧ s ≤ 2*width e f ∧ heads.testBit (pos e f) = true := by
  let n := ix e f
  let w := width e f
  have wn : w = 2^(56*n) := by
    unfold w width baseL baseR
    rw [← pow_add]
    congr 1
    unfold n ix; ring
  obtain ⟨z,hz,ez⟩ := geom n
  obtain ⟨u,hu,eu⟩ := geom (5075-(n+1))
  have split : (steps : ℤ) = w*(2^56*u + 1) + z := by
    have q : (2^56 - 1) * (steps : ℤ) + 1 = 2^(56*5075) := by decide +kernel
    have t : (2:ℤ)^(56*5075) = w*2^56*2^(56*(5075-(n+1))) := by
      rw [wn,← pow_add,← pow_add,show 56*n+56+56*(5075-(n+1))=56*5075 by unfold n ix;omega]
    rw [t,eu] at q
    have a := wn.trans ez
    linarith only [a,q]
  have h : (heads : ℤ) = w*(2^56*(u*2^55)+2^55) + z*2^55 := by
    have conv : (heads : ℤ) = (steps : ℤ) * 2^55 := by decide +kernel
    rw [conv,split]
    ring
  have a := wn.trans ez
  change ∃ r s : ℤ, bias = w * (2^56*r + 2^55) + s ∧ w ≤ s ∧ s ≤ 2*w ∧ _
  refine ⟨u*(2^55+1),w+z*(2^55+1),?_,by linarith only [hz],by linarith only [a,hz],?_⟩
  · have conv : bias = (heads : ℤ) + (steps : ℤ) := by decide +kernel
    rw [conv,h,split]
    ring
  · have pe : (2:ℤ)^(pos e f) = w*2^55 := by rw [wn,pos,pow_add]
    have H := Puncture.upper_bit (p:=pos e f) (t:=(heads : ℤ)) (h:=u*2^55)
      (y:=w*2^55+z*2^55) (by positivity)
    rw [Int.toNat_natCast] at H
    apply H
    · rw [h,pe];ring
    · rw [pe];linarith only [hz]
    · rw [pe];linarith only [hz,a]

def signed2 (a : Ten) : Prop :=
  small10 a ∧ 0 ≤ bias + 2*dot10 a big ∧ 0 ≤ bias - 2*dot10 a big
instance (a : Ten) : Decidable (signed2 a) := by unfold signed2;infer_instance
def both2 (a : Ten) : ℕ :=
  (bias+2*dot10 a big).toNat &&& (bias-2*dot10 a big).toNat &&& heads

set_option maxHeartbeats 3000000 in
lemma zero2 {e f : ℕ} (he : e < 29) (hf : f < 175) {a : Ten} (ha : signed2 a)
    (hz : dot10 a (biv e f) = 0) : (both2 a).testBit (pos e f) = true := by
  obtain ⟨q,t,eq,h⟩ := dotSlice he hf ha.1 hz
  obtain ⟨r,s,er,lo,hi,hb⟩ := offset he hf
  have hp : (2:ℤ)^(pos e f) = width e f * 2^55 := by
    rw [pos,width,baseL,baseR]
    rw [show 56*ix e f=9800*e+56*f by unfold ix;ring,pow_add,pow_add]
  have w := @wp e f
  have L : (bias + 2*dot10 a big).toNat.testBit (pos e f) = true := by
    apply Puncture.upper_bit (y:=width e f*2^55+s+2*t) (h:=r+2*q) ha.2.1
    · rw [er,eq,hp];ring
    · rw [hp]; linarith only [lo,abs_le.mp h]
    · rw [hp]; linarith only [hi,w,abs_le.mp h]
  have M : (bias - 2*dot10 a big).toNat.testBit (pos e f) = true := by
    apply Puncture.upper_bit (y:=width e f*2^55+s-2*t) (h:=r-2*q) ha.2.2
    · rw [er,eq,hp];ring
    · rw [hp]; linarith only [lo,abs_le.mp h]
    · rw [hp]; linarith only [hi,w,abs_le.mp h]
  rw [both2,Nat.testBit_and,Nat.testBit_and,L,M,hb];rfl
def baseAllow2 : ℕ :=
  (List.range 29).foldr (fun e a =>
    ((((List.range 175).foldr (fun f b =>
      if f ≤ e ∨ (mask4 e).testBit (Puncture.pos f) = true then 2^(56*f+55) ||| b else b) 0 : ℕ)
       <<< (56*175*e)) ||| a)) 0
def colAllow2 (i : ℕ) (l : List ℕ) : ℕ :=
  l.foldr (fun e a => 2^(pos e i) ||| a) 0
def oneAllow2 (i : ℕ) : ℕ :=
  (if i < 29 then ((2^(56*175)-1) <<< (56*175*i)) &&& heads else 0) ||| colAllow2 i (List.range 29)
def allow2 (i j k : ℕ) : ℕ := baseAllow2 ||| oneAllow2 i ||| oneAllow2 j ||| oneAllow2 k
set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
private lemma baOk : ∀ e : Fin 29, ∀ f : Fin 175, e.val < f.val →
    ¬ (mask4 e.val).testBit (Puncture.pos f.val) = true →
    baseAllow2.testBit (pos e.val f.val) = false := by
  decide +kernel
private lemma oaOk {e f i : ℕ} (hf : f < 175) (hi : i < 175) (ei : e ≠ i) (fi : f ≠ i) :
    (oneAllow2 i).testBit (pos e f) = false := by
  have c (l : List ℕ) : (colAllow2 i l).testBit (pos e f) = false := by
    induction l with
    | nil => simp [colAllow2]
    | cons x xs ih =>
      change ((2 ^ pos x i : ℕ) ||| colAllow2 i xs).testBit (pos e f) = false
      have ne : pos x i ≠ pos e f := by unfold pos ix;omega
      simp [ih,Nat.testBit_two_pow, ne,Ne.symm ne]
  unfold oneAllow2
  rw [Nat.testBit_or,c]
  split
  · rw [Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one]
    have bad : ¬ (pos e f ≥ 56*175*i ∧ pos e f - 56*175*i < 56*175) := by unfold pos ix;omega
    replace bad := not_and_or.mp bad
    rcases bad with h|h <;> simp only [decide_eq_false h,Bool.and_false,Bool.false_and,Bool.or_false]
  · simp
lemma allow2_ok {e f i j k : ℕ} (he : e < 29) (ef : e < f) (hf : f < 175)
    (hi : i < 175) (hj : j < 175) (hk : k < 175)
    (ei : e ∉ ({i,j,k} : Finset ℕ)) (fi : f ∉ ({i,j,k} : Finset ℕ))
    (h : ¬ (mask4 e).testBit (Puncture.pos f) = true) :
    (allow2 i j k).testBit (pos e f) = false := by
  simp only [mem_insert,mem_singleton,not_or] at ei fi
  have b : baseAllow2.testBit (pos e f) = false := baOk ⟨e,he⟩ ⟨f,hf⟩ ef h
  simp only [allow2,Nat.testBit_or,b,oaOk hf hi ei.1 fi.1,oaOk hf hj ei.2.1 fi.2.1,
    oaOk hf hk ei.2.2 fi.2.2,Bool.or_false]
def cofactor4 (i j k : ℕ) (a b : Fin 4) :=
  ind i * wedge j k a b - ind j * wedge i k a b + ind k * wedge i j a b
def cof (i j k : ℕ) : Ten :=
  let v := normal (vec i) (vec j) (vec k)
  ![v 0,v 1,v 2,v 3,cofactor4 i j k 2 3,-cofactor4 i j k 1 3,cofactor4 i j k 1 2,
    cofactor4 i j k 0 3,-cofactor4 i j k 0 2,cofactor4 i j k 0 1]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma lin (e f i j k : ℕ) :
    dot10 (cof i j k) (biv e f) = vol (dv e i) (dv e j) (dv e k) (dv e f) := by
  have hh (x : ℕ) (a : Fin 4) : dv e x a = vec x a - ind x * vec e a := by
    simp [dv,ind,ite_mul]
  change ((normal (vec i) (vec j) (vec k)) 0) * dv e f 0 +
      ((normal (vec i) (vec j) (vec k)) 1) * dv e f 1 +
      ((normal (vec i) (vec j) (vec k)) 2) * dv e f 2 +
      ((normal (vec i) (vec j) (vec k)) 3) * dv e f 3 +
      (cofactor4 i j k 2 3) * wedge e f 0 1 +
      (-cofactor4 i j k 1 3) * wedge e f 0 2 +
      (cofactor4 i j k 1 2) * wedge e f 0 3 +
      (cofactor4 i j k 0 3) * wedge e f 1 2 +
      (-cofactor4 i j k 0 2) * wedge e f 1 3 +
      (cofactor4 i j k 0 1) * wedge e f 2 3 = _
  simp [cofactor4,vol,bil,normal,Puncture.minor,wedge,hh]
  ring
def check2 (i j k : ℕ) :=
  let a := cof i j k
  decide (signed2 a) && ((both2 a ||| allow2 i j k) == allow2 i j k)
def root4 (i : ℕ) : Bool :=
  let a := (List.range 175).filter (later i)
  a.all fun j => a.all fun k => !(later j k) || check2 i j k
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 16384 in
lemma p0 : ∀ z : Fin 1, root4 (0+z.val) = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 16384 in
lemma p1 : ∀ z : Fin 1, root4 (1+z.val) = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 16384 in
lemma p2 : ∀ z : Fin 1, root4 (2+z.val) = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 16384 in
lemma p3 : ∀ z : Fin 1, root4 (3+z.val) = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 16384 in
lemma p4 : ∀ z : Fin 1, root4 (4+z.val) = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 16384 in
lemma p5 : ∀ z : Fin 1, root4 (5+z.val) = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 16384 in
lemma p6 : ∀ z : Fin 1, root4 (6+z.val) = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 16384 in
lemma p7 : ∀ z : Fin 1, root4 (7+z.val) = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 16384 in
lemma p8 : ∀ z : Fin 1, root4 (8+z.val) = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 16384 in
lemma p9 : ∀ z : Fin 1, root4 (9+z.val) = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 16384 in
lemma p10 : ∀ z : Fin 1, root4 (10+z.val) = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 16384 in
lemma p11 : ∀ z : Fin 1, root4 (11+z.val) = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 16384 in
lemma p12 : ∀ z : Fin 1, root4 (12+z.val) = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 16384 in
lemma p13 : ∀ z : Fin 2, root4 (13+z.val) = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 16384 in
lemma p15 : ∀ z : Fin 2, root4 (15+z.val) = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 16384 in
lemma p17 : ∀ z : Fin 2, root4 (17+z.val) = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 16384 in
lemma p19 : ∀ z : Fin 2, root4 (19+z.val) = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 16384 in
lemma p21 : ∀ z : Fin 2, root4 (21+z.val) = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 16384 in
lemma p23 : ∀ z : Fin 2, root4 (23+z.val) = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 16384 in
lemma p25 : ∀ z : Fin 2, root4 (25+z.val) = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 16384 in
lemma p27 : ∀ z : Fin 2, root4 (27+z.val) = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 16384 in
lemma p29 : ∀ z : Fin 11, root4 (29+z.val) = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 16384 in
lemma p40 : ∀ z : Fin 11, root4 (40+z.val) = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 16384 in
lemma p51 : ∀ z : Fin 11, root4 (51+z.val) = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 16384 in
lemma p62 : ∀ z : Fin 13, root4 (62+z.val) = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 16384 in
lemma p75 : ∀ z : Fin 13, root4 (75+z.val) = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 16384 in
lemma p88 : ∀ z : Fin 13, root4 (88+z.val) = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 16384 in
lemma p101 : ∀ z : Fin 13, root4 (101+z.val) = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 16384 in
lemma p114 : ∀ z : Fin 13, root4 (114+z.val) = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 16384 in
lemma p127 : ∀ z : Fin 13, root4 (127+z.val) = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 16384 in
lemma p140 : ∀ z : Fin 13, root4 (140+z.val) = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 16384 in
lemma p153 : ∀ z : Fin 13, root4 (153+z.val) = true := by decide +kernel
set_option maxHeartbeats 600000000 in
set_option maxRecDepth 16384 in
lemma p166 : ∀ z : Fin 9, root4 (166+z.val) = true := by decide +kernel
set_option maxHeartbeats 5000000 in
lemma pass (i : ℕ) (hi : i < 175) : root4 i = true := by
  by_cases h0 : i < 1
  · have h : root4 (0+(i-0)) = true := p0 ⟨i-0,by omega⟩
    rwa [show 0+(i-0) = i by omega] at h
  by_cases h1 : i < 2
  · have h : root4 (1+(i-1)) = true := p1 ⟨i-1,by omega⟩
    rwa [show 1+(i-1) = i by omega] at h
  by_cases h2 : i < 3
  · have h : root4 (2+(i-2)) = true := p2 ⟨i-2,by omega⟩
    rwa [show 2+(i-2) = i by omega] at h
  by_cases h3 : i < 4
  · have h : root4 (3+(i-3)) = true := p3 ⟨i-3,by omega⟩
    rwa [show 3+(i-3) = i by omega] at h
  by_cases h4 : i < 5
  · have h : root4 (4+(i-4)) = true := p4 ⟨i-4,by omega⟩
    rwa [show 4+(i-4) = i by omega] at h
  by_cases h5 : i < 6
  · have h : root4 (5+(i-5)) = true := p5 ⟨i-5,by omega⟩
    rwa [show 5+(i-5) = i by omega] at h
  by_cases h6 : i < 7
  · have h : root4 (6+(i-6)) = true := p6 ⟨i-6,by omega⟩
    rwa [show 6+(i-6) = i by omega] at h
  by_cases h7 : i < 8
  · have h : root4 (7+(i-7)) = true := p7 ⟨i-7,by omega⟩
    rwa [show 7+(i-7) = i by omega] at h
  by_cases h8 : i < 9
  · have h : root4 (8+(i-8)) = true := p8 ⟨i-8,by omega⟩
    rwa [show 8+(i-8) = i by omega] at h
  by_cases h9 : i < 10
  · have h : root4 (9+(i-9)) = true := p9 ⟨i-9,by omega⟩
    rwa [show 9+(i-9) = i by omega] at h
  by_cases h10 : i < 11
  · have h : root4 (10+(i-10)) = true := p10 ⟨i-10,by omega⟩
    rwa [show 10+(i-10) = i by omega] at h
  by_cases h11 : i < 12
  · have h : root4 (11+(i-11)) = true := p11 ⟨i-11,by omega⟩
    rwa [show 11+(i-11) = i by omega] at h
  by_cases h12 : i < 13
  · have h : root4 (12+(i-12)) = true := p12 ⟨i-12,by omega⟩
    rwa [show 12+(i-12) = i by omega] at h
  by_cases h13 : i < 15
  · have h : root4 (13+(i-13)) = true := p13 ⟨i-13,by omega⟩
    rwa [show 13+(i-13) = i by omega] at h
  by_cases h15 : i < 17
  · have h : root4 (15+(i-15)) = true := p15 ⟨i-15,by omega⟩
    rwa [show 15+(i-15) = i by omega] at h
  by_cases h17 : i < 19
  · have h : root4 (17+(i-17)) = true := p17 ⟨i-17,by omega⟩
    rwa [show 17+(i-17) = i by omega] at h
  by_cases h19 : i < 21
  · have h : root4 (19+(i-19)) = true := p19 ⟨i-19,by omega⟩
    rwa [show 19+(i-19) = i by omega] at h
  by_cases h21 : i < 23
  · have h : root4 (21+(i-21)) = true := p21 ⟨i-21,by omega⟩
    rwa [show 21+(i-21) = i by omega] at h
  by_cases h23 : i < 25
  · have h : root4 (23+(i-23)) = true := p23 ⟨i-23,by omega⟩
    rwa [show 23+(i-23) = i by omega] at h
  by_cases h25 : i < 27
  · have h : root4 (25+(i-25)) = true := p25 ⟨i-25,by omega⟩
    rwa [show 25+(i-25) = i by omega] at h
  by_cases h27 : i < 29
  · have h : root4 (27+(i-27)) = true := p27 ⟨i-27,by omega⟩
    rwa [show 27+(i-27) = i by omega] at h
  by_cases h29 : i < 40
  · have h : root4 (29+(i-29)) = true := p29 ⟨i-29,by omega⟩
    rwa [show 29+(i-29) = i by omega] at h
  by_cases h40 : i < 51
  · have h : root4 (40+(i-40)) = true := p40 ⟨i-40,by omega⟩
    rwa [show 40+(i-40) = i by omega] at h
  by_cases h51 : i < 62
  · have h : root4 (51+(i-51)) = true := p51 ⟨i-51,by omega⟩
    rwa [show 51+(i-51) = i by omega] at h
  by_cases h62 : i < 75
  · have h : root4 (62+(i-62)) = true := p62 ⟨i-62,by omega⟩
    rwa [show 62+(i-62) = i by omega] at h
  by_cases h75 : i < 88
  · have h : root4 (75+(i-75)) = true := p75 ⟨i-75,by omega⟩
    rwa [show 75+(i-75) = i by omega] at h
  by_cases h88 : i < 101
  · have h : root4 (88+(i-88)) = true := p88 ⟨i-88,by omega⟩
    rwa [show 88+(i-88) = i by omega] at h
  by_cases h101 : i < 114
  · have h : root4 (101+(i-101)) = true := p101 ⟨i-101,by omega⟩
    rwa [show 101+(i-101) = i by omega] at h
  by_cases h114 : i < 127
  · have h : root4 (114+(i-114)) = true := p114 ⟨i-114,by omega⟩
    rwa [show 114+(i-114) = i by omega] at h
  by_cases h127 : i < 140
  · have h : root4 (127+(i-127)) = true := p127 ⟨i-127,by omega⟩
    rwa [show 127+(i-127) = i by omega] at h
  by_cases h140 : i < 153
  · have h : root4 (140+(i-140)) = true := p140 ⟨i-140,by omega⟩
    rwa [show 140+(i-140) = i by omega] at h
  by_cases h153 : i < 166
  · have h : root4 (153+(i-153)) = true := p153 ⟨i-153,by omega⟩
    rwa [show 153+(i-153) = i by omega] at h
  by_cases h166 : i < 175
  · have h : root4 (166+(i-166)) = true := p166 ⟨i-166,by omega⟩
    rwa [show 166+(i-166) = i by omega] at h
  omega
lemma certified (e : ℕ) {f i j k : ℕ} (he : e < 29) (hef : e < f) (hf : f ∈ I)
    (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I)
    (a : later i j) (b : later i k) (c : later j k)
    (h : ¬(mask4 e).testBit (Puncture.pos f) = true)
    (ei : e ∉ ({i,j,k} : Finset ℕ)) (fi : f ∉ ({i,j,k} : Finset ℕ)) :
    vol (dv e i) (dv e j) (dv e k) (dv e f) ≠ 0 := by
  have u := pass i (mem_range.mp hi)
  unfold root4 at u
  have w := List.all_eq_true.mp (List.all_eq_true.mp u j
    (List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp hj),a⟩)) k
    (List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp hk),b⟩)
  simp only [c,Bool.not_true,Bool.false_or,check2,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at w
  intro hn
  have z := zero2 he (mem_range.mp hf) w.1 ((lin e f i j k).trans hn)
  have off := allow2_ok he hef (mem_range.mp hf) (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hk) ei fi h
  have eq := congrArg (fun x : ℕ => x.testBit (pos e f)) w.2
  simp only [Nat.testBit_or,z,off,Bool.true_or,Bool.true_eq_false] at eq
end Double4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
private lemma freq4 : ∀ x : Fin 171, ((range 29).filter fun i => x.val ∈ R i).card = 3 := by
  decide +kernel
lemma sumParent (d : ℕ → ℝ) (hd : (∑ x ∈ D, d x) = 0) :
    (∑ a ∈ I, if a < 29 then score d a else 0) = 0 := by
  rw [← sum_filter, show I.filter (fun a => a < 29) = range 29 by ext i; simp [Puncture.I]; omega]
  have eq (a:ℕ) : (∑ x ∈ R a, d x) = ∑ x ∈ D, if x ∈ R a then d x else 0 := by
    rw [sum_ite_mem, inter_eq_right.mpr (show R a ⊆ D from filter_subset _ _)]
  simp only [score,hd,zero_sub, sum_neg_distrib, ←mul_sum,eq]
  rw [sum_comm]
  have ex : (∑ x ∈ D, ∑ a ∈ range 29, if x ∈ R a then d x else 0) = ∑ x ∈ D, 3 * d x := by
    refine sum_congr rfl fun x hx => ?_
    rw [←sum_filter,sum_const,show ((range 29).filter fun i => x ∈ R i).card = 3 from freq4 ⟨x,mem_range.mp hx⟩]
    simp
  rw [ex,←mul_sum,hd]
  ring
private theorem one4 {W : Finset ℕ} {e : ℕ} {d : ℕ → ℝ} (fw : Family W) (cw : W.card = 3)
    (he : e ∈ I) (off0 : ∀ a ∈ I, a ∉ W → a ≠ e → score d a = 0) : ∀ x ∈ D, d x = 0 := by
  obtain ⟨i, hi, j, hj, k, hk, ij, jk, eq⟩ := fw.triangle cw
  obtain ⟨r, hr, hout, only⟩ := outside (show W.card ≤ 6 by omega) he
  have off (a : ℕ) (ha : a ∈ I) (hwa : a ∉ W) (hra : a ≠ r) :
      score d a = 0 := by
    exact off0 a ha hwa (only a ha hwa hra)
  have rb : r ∉ bundle i false ∪ bundle j false ∪ bundle k false := by
    simpa [bundle, eq, or_assoc, or_left_comm, or_comm] using hout
  have rank := nonsing (fw.rows hi) (fw.rows hj) (fw.rows hk) ij jk
    (fw.hits _ hi _ hj) (fw.hits _ hi _ hk) (fw.hits _ hj _ hk)
    (by simp : false = true → 29 ≤ i) (by simp : false = true → 29 ≤ j)
    (by simp : false = true → 29 ≤ k) hr rb
  have hneij : i ≠ j := fun h => ij.ne (congrArg label h)
  have hneik : i ≠ k := fun h => (ij.trans jk).ne (congrArg label h)
  have hnejk : j ≠ k := fun h => jk.ne (congrArg label h)
  have annih : equation (bv i false) (bv j false) (bv k false) (vec r)
      (score d i) (score d j) (score d k) (score d r) := by
    intro l
    have sub : insert r W ⊆ I := insert_subset hr fw.rows
    have hsum : ∑ a ∈ insert r W, (vec a l : ℝ) * score d a = 0 := by
      rw [sum_subset sub (by
        intro a ha han
        rw [off a ha (fun h => han (mem_insert_of_mem h))
          (fun h => han (mem_insert.mpr (Or.inl h))), mul_zero])]
      exact annihilate d l
    rw [sum_insert hout, eq] at hsum
    simp only [sum_insert, mem_insert, mem_singleton, hneij, hneik, hnejk,
      or_self, not_false_eq_true, sum_singleton] at hsum
    simp only [bv, Bool.false_eq_true, if_false]
    linarith only [hsum]
  obtain ⟨hz1, hz2, hz3, hzr⟩ := independent rank annih
  apply from_zero d
  intro a ha
  by_cases h : a ∈ W
  · rw [eq] at h
    simp only [mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl
    · exact hz1
    · exact hz2
    · exact hz3
  rcases eq_or_ne a r with rfl | h'
  · exact hzr
  · exact off a ha h h'

private theorem size_check : ∀ i : Fin 175, (R i).card ≤ 24 := by
  decide +kernel

private theorem gap_check : ∀ i : Fin 175, 29 ≤ i.val →
    12 ≤ (R (label i) \ R i).card := by
  decide +kernel

private theorem dCard : D.card = 171 := by simp [TLS02.D]
private theorem iCard : I.card = 175 := by simp [Puncture.I]

private theorem full_large {e f : ℕ} (ef : e < f) (pf : e < 29) (hf : f ∈ I) (bad : ¬ (mask4 e).testBit (Puncture.pos f) = true)  (he : e ∈ I) (m d : ℕ → ℝ) (tot : (∑ x ∈ D, d x) = 0)
    (hm : ∀ x ∈ D, 0 ≤ m x) (large : 159 < (live m).card)
    (hd : ∀ i ∈ I, i ≠ e → i ≠ f → score m i ≠ 0 → score d i = 0) :
    ∀ x ∈ D, d x = 0 := by
  let A := (active e d).erase f
  have aI : A ⊆ I := (erase_subset ..).trans (act_in e d)
  have bal : ∀ i ∈ A, Half m (R i) := by
    intro i hi
    have hmem := mem_filter.mp (mem_of_mem_erase hi)
    have hz : score m i = 0 := by
      by_contra h
      exact hmem.2 (hd i (aI hi) (mem_erase.mp hmem.1).1 (mem_erase.mp hi).1 h)
    unfold Half
    unfold score at hz
    linarith
  have scene : Scene e m (fun _ => 0) := by
    refine ⟨hm, ?_, by omega, ?_⟩
    · simp [diff]
    · intro i hi
      simp [active, score] at hi
  have touchAll : ∀ i ∈ A, ∀ j ∈ A, touch i j := by
    intro i hi j hj dis
    have h := card_le_card (TLS02.full scene (inside i) (inside j) (bal i hi) (bal j hj) dis)
    have hsize := card_union_le (R i) (R j)
    have hi' : (R i).card ≤ 24 := size_check ⟨i, mem_range.mp (aI hi)⟩
    have hj' : (R j).card ≤ 24 := size_check ⟨j, mem_range.mp (aI hj)⟩
    have hs : (live m).card ≤ 48 := h.trans (hsize.trans (add_le_add hi' hj'))
    exact (not_le.mpr large) (hs.trans (by decide))
  have notNested : ∀ i ∈ A, 29 ≤ i → label i ∉ A := by
    intro i hi hic hp
    have eq : ∑ x ∈ R i, m x = ∑ x ∈ R (label i), m x := by
      have h1 := bal i hi
      have h2 := bal (label i) hp
      unfold Half at h1 h2
      linarith
    have dis : Disjoint (live m) (R (label i) \ R i) := by
      rw [disjoint_left]
      intro x hx hgap
      have h := mem_sdiff.mp hgap
      exact h.2 (vanish scene (fun _ h => par h) (inside _) eq hx h.1)
    have hu : live m ∪ (R (label i) \ R i) ⊆ D :=
      union_subset (pos_in m) ((sdiff_subset).trans (inside _))
    have hc := card_le_card hu
    rw [card_union_of_disjoint dis] at hc
    have hg : 12 ≤ (R (label i) \ R i).card :=
      gap_check ⟨i, mem_range.mp (aI hi)⟩ hic
    have hBound : (live m).card + 12 ≤ 171 :=
      (Nat.add_le_add_left hg _).trans (hc.trans_eq dCard)
    omega
  have fam : Family A := by
    refine ⟨aI, touchAll, ?_⟩
    intro i hi j hj eq
    by_cases h1 : 29 ≤ i
    · by_cases h2 : 29 ≤ j
      · exact sibling (aI hi) (aI hj) (touchAll i hi j hj) eq h1 h2
      · have h : label j = j := Nat.mod_eq_of_lt (by omega)
        exact (notNested i hi h1 (by rw [eq,h]; exact hj)).elim
    · by_cases h2 : 29 ≤ j
      · have h : label i = i := Nat.mod_eq_of_lt (by omega)
        exact (notNested j hj h2 (by rw [← eq,h]; exact hi)).elim
      · simpa [label, Nat.mod_eq_of_lt (show i < 29 by omega),
          Nat.mod_eq_of_lt (show j < 29 by omega)] using eq
  obtain ⟨W, hw, fw, cw⟩ := fam.fill
  have off (a : ℕ) (ha : a ∈ I) (hwa : a ∉ W) (ae : a ≠ e) (af : a ≠ f) : score d a = 0 := by
    by_contra hn
    exact hwa (hw (mem_erase.mpr ⟨af,mem_filter.mpr ⟨mem_erase.mpr ⟨ae, ha⟩, hn⟩⟩))
  by_cases ew : e ∈ W
  · exact one4 fw cw hf fun a ha hw' af => off a ha hw' (fun h => hw' (h.symm ▸ ew)) af
  by_cases ff : f ∈ W
  · exact one4 fw cw he fun a ha hw' ae => off a ha hw' ae (fun h => hw' (h.symm ▸ ff))
  obtain ⟨i, hi, j, hj, k, hk, ij, jk, eq⟩ := fw.triangle cw
  have rank := Double4.certified e pf ef hf (fw.rows hi) (fw.rows hj) (fw.rows hk)
    (later_ok (fw.rows hi) (fw.rows hj) ij (fw.hits _ hi _ hj))
    (later_ok (fw.rows hi) (fw.rows hk) (ij.trans jk) (fw.hits _ hi _ hk))
    (later_ok (fw.rows hj) (fw.rows hk) jk (fw.hits _ hj _ hk)) bad
    (eq ▸ ew) (eq ▸ ff)
  have hneij : i ≠ j := fun h => ij.ne (congrArg label h)
  have hneik : i ≠ k := fun h => (ij.trans jk).ne (congrArg label h)
  have hnejk : j ≠ k := fun h => jk.ne (congrArg label h)
  have annih : equation (dv e i) (dv e j) (dv e k) (dv e f)
      (score d i) (score d j) (score d k) (score d f) := by
    intro l
    have sub : insert f W ⊆ I := insert_subset hf fw.rows
    have hsum : ∑ a ∈ insert f W, (dv e a l : ℝ) * score d a = 0 := by
      rw [sum_subset sub (by
        intro a ha han
        by_cases ae : a = e
        · simp [ae,dv,pf]
        · rw [off a ha (fun h => han (mem_insert_of_mem h)) ae (fun h => han (mem_insert.mpr (Or.inl h))),mul_zero])]
      have h := sumParent d tot
      simp only [dv,Int.cast_sub, Int.cast_ite, Int.cast_zero,sub_mul,sum_sub_distrib,annihilate]
      rw [zero_sub, neg_eq_zero]
      refine Eq.trans ?_ (show (vec e l : ℝ) * (∑ a ∈ I, if a < 29 then score d a else 0) = 0 by rw [h,mul_zero])
      rw [mul_sum]
      apply sum_congr rfl
      intro a ha
      split <;> simp
    rw [sum_insert ff, eq] at hsum
    simp only [sum_insert, mem_insert, mem_singleton, hneij, hneik, hnejk,
      or_self, not_false_eq_true, sum_singleton] at hsum
    linarith only [hsum]
  obtain ⟨hz1,hz2,hz3,hzf⟩ := independent rank annih
  have nz (a : ℕ) (ha : a ∈ I) (ae : a ≠ e) : score d a = 0 := by
    by_cases aw : a ∈ W
    · rw [eq] at aw
      simp only [mem_insert,mem_singleton] at aw
      rcases aw with rfl | rfl | rfl
      · exact hz1
      · exact hz2
      · exact hz3
    rcases eq_or_ne a f with rfl | af
    · exact hzf
    · exact off a ha aw ae af
  apply from_zero d
  intro a ha
  rcases eq_or_ne a e with rfl | ne
  · have h := sumParent d tot
    rw [sum_eq_single_of_mem _ he (by intro b hb ne; simp [nz b hb ne]),if_pos pf] at h
    exact h
  · exact nz a ha ne
theorem classify (e f : ℕ) (hef : e < f) (hf : f < 175) :
    fail4 {e,f} ↔ 29 ≤ e ∨ (mask4 e).testBit (Puncture.pos f) = true := by
  refine ⟨?_, reverse4 e f hef hf⟩
  rintro ⟨w,v,hw,hv,⟨x,hx,hxv⟩,hs⟩
  by_contra! bad
  have tot : (∑ x ∈ D, (w-v) x) = 0 := by
    simp only [Pi.sub_apply,sum_sub_distrib,hw.2,hv.2,sub_self]
  have hp (a : ℕ) (ha : a ∈ D) : 0 < (w+v) a := add_pos (hw.1 a ha) (hv.1 a ha)
  have hl : live (w+v) = D := filter_true_of_mem hp
  have h := full_large (e:=e) (f:=f) hef bad.1 (mem_range.mpr hf)
    (by simpa using bad.2) (mem_range.mpr (hef.trans hf)) (w+v) (w-v) tot (fun a ha => (hp a ha).le) (by rw [hl,dCard];decide)
  apply hxv
  apply sub_eq_zero.mp
  refine h ?_ x hx
  intro i hi ie jf hn
  have g := hs i (mem_sdiff.mpr ⟨hi,by simp [ie,jf]⟩)
  have mm : score (w+v) i = score w i + score v i := by
    simp only [score,Pi.add_apply,sum_add_distrib];ring
  have dd : score (w-v) i = score w i - score v i := by
    simp only [score,Pi.sub_apply,sum_sub_distrib];ring
  rw [mm] at hn
  rw [dd]
  exact (mul_eq_zero.mp (show (score w i + score v i) * (score w i - score v i) = 0 by
    nlinarith only [g])).resolve_left hn
private def bins4 (a e : ℕ) : Finset ℕ :=
  (Ico (e+1) 175).filter fun f =>
    (if e < 29 then if f < 29 then 2 else 1 else 0) = a ∧
    (29 ≤ e ∨ (mask4 e).testBit (Puncture.pos f) = true)
private def total4 (a : ℕ) := ∑ e ∈ I, (bins4 a e).card
set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
private theorem bins_ok4 : total4 0 = 10585 ∧ total4 1 = 442 ∧ total4 2 = 65 := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
private theorem counts4 (a : ℕ) [DecidablePred fail4] :
    ((I.powersetCard 2).filter fun E => (E ∩ range 29).card = a ∧ fail4 E).card =
      total4 a := by
  have num (e f : ℕ) (ef : e < f) :
      (({e,f} : Finset ℕ) ∩ range 29).card = (if e < 29 then if f < 29 then 2 else 1 else 0) := by
    by_cases h : e < 29
    · by_cases k : f < 29
      · rw [inter_eq_left.mpr (show ({e,f} : Finset ℕ) ⊆ range 29 by intro i hi; simp only [mem_insert,mem_singleton] at hi; exact mem_range.mpr (by omega)),card_pair ef.ne]
        simp [h,k]
      · have eq : ({e,f} : Finset ℕ) ∩ range 29 = {e} := by
          ext i; simp only [mem_inter,mem_insert,mem_singleton,mem_range]; omega
        simp [eq,h,k]
    · have eq : ({e,f} : Finset ℕ) ∩ range 29 = ∅ := by
        ext i; simp only [mem_inter,mem_insert,mem_singleton,mem_range];simp;omega
      simp [eq,h]
  unfold total4
  rw [← card_sigma]
  symm
  apply card_bij (fun p _ => ({p.1,p.2} : Finset ℕ))
  · rintro ⟨e,f⟩ hp
    obtain ⟨he,hf⟩ := mem_sigma.mp hp
    obtain ⟨hl,hq,hb⟩ := mem_filter.mp hf
    obtain ⟨ef,fl⟩ := mem_Ico.mp hl
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨by intro i hi; simp only [mem_insert,mem_singleton] at hi; rcases hi with rfl|rfl; exact he; exact mem_range.mpr fl,
      card_pair (show e ≠ f from Nat.ne_of_lt ef)⟩, (num e f ef).trans hq,(classify e f ef fl).mpr hb⟩
  · rintro ⟨e,f⟩ hp ⟨g,h⟩ hq he
    have ef : e+1 ≤ f := (mem_Ico.mp (mem_filter.mp (mem_sigma.mp hp).2).1).1
    have gh : g+1 ≤ h := (mem_Ico.mp (mem_filter.mp (mem_sigma.mp hq).2).1).1
    change ({e,f} : Finset ℕ) = {g,h} at he
    have k := Finset.ext_iff.mp he
    simp only [mem_insert,mem_singleton] at k
    have hea := k e
    have hga := k g
    have hfa := k f
    obtain rfl : e=g := by omega
    obtain rfl : f=h := by omega
    rfl
  · intro E hE
    obtain ⟨hm,ha,hf⟩ := mem_filter.mp hE
    obtain ⟨sub,hc⟩ := mem_powersetCard.mp hm
    obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp hc
    have gen (e f : ℕ) (ef : e < f) (eq : ({x,y} : Finset ℕ) = {e,f}) :
        (⟨e,f⟩ : Σ _ : ℕ, ℕ) ∈ I.sigma (bins4 a) := by
      rw [eq] at sub ha hf
      have l : f < 175 := mem_range.mp (sub (by simp))
      exact mem_sigma.mpr ⟨mem_range.mpr (ef.trans l),mem_filter.mpr ⟨mem_Ico.mpr ⟨ef,l⟩,
        (num e f ef).symm.trans ha,(classify e f ef l).mp hf⟩⟩
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨⟨x,y⟩,gen x y h rfl,rfl⟩
    · exact ⟨⟨y,x⟩,gen y x h (pair_comm _ _),pair_comm _ _⟩
private def tape4 : ℕ := 45947228761052739407608814774676537985658173843858441454939749575627361986718913911079615108504903486005917725715479679306592206387945052596794149018154867759116081559122142121852767939743082874150243755948991733987197589614795817798715104688473212844174093928598077764803791902103717654338503146228261708754869610114453421106651461317328817752816449531096488807147654527509510906712012909562178360280662093210970931253618669761964307785747042899906134978176235364550088292064369718858957714207887160389309907398888855527568538981165502207105262253730914031506070653354154651840814457348655601986668812601654759867484691971807323288506727767144280879796929700535009503212107773367676962512207793637346589455603166677337083964802047541805848355553534370046730835736375487916228109058267430164828448507490882602741053704813544086036678242813352186943488432272329927495452671067552290804133834298091294028089970619368939702258684041413264025570385181407961063952885420168899063876456323406988487322764201853058991463539637020724019382989590426672332759053003035447446995073636094896483019128335813042535845530205028188036632745810784479642159522274317457046905990712295038200443001360198746219132751454778509205908087104606584712482086207350536839893162077249039800580396405238914194377391183517772437958570611940064673812174342698048855681185582038238699909094158986061965183648457222114747431079552426953693589121003570355849318303620887684511594158440473245137993973796860133272072262538980742108685812387769004299360450682137619207231654529906613459189701795022787774417671676082572674620043919491297611011409505842583080920303923234351129121333912871920135108520922690757666139089546765936529337508901005991529536148448540895036606940194902034879285555643839699508636865480691998740758088899694511570865743517411424599859227985709022991167094648481492030586476854316558996858403703075478822473203667567560031816650877970166276260927248515912378570984592775558307087768046650198708334202591851524035237412967867127307432983978552932389024112199709845142906473214936124996579420824588211209774088251846900638005303089427507582428623186836775722534758080256522629653815610844433770836156159255015586856196893527491425177930520084835388190361099778197171034512459003505376930948185262834729014065513453222773592984285844856603248778240271876680668640907458604801493843724596161647781518475420016133080279723797698755002567544894985627586680024517144924781255874617388897293

private def row4 (i : ℕ) : Finset ℕ :=
  D.filter fun x => ∃ j ∈ range 6, tape4 / 2^(8*(6*x+j)) % 256 = i+1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 300000000 in
private theorem row_check4 : ∀ i : Fin 175, row4 i = R i := by
  decide +kernel
end TLS02
open TLS02 Finset in
theorem Conjectures.TriangleLogSaving.Jr04 : (open scoped Classical in
let sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
let D := Finset.range 171
let I := Finset.range 175
let tape : ℕ := 45947228761052739407608814774676537985658173843858441454939749575627361986718913911079615108504903486005917725715479679306592206387945052596794149018154867759116081559122142121852767939743082874150243755948991733987197589614795817798715104688473212844174093928598077764803791902103717654338503146228261708754869610114453421106651461317328817752816449531096488807147654527509510906712012909562178360280662093210970931253618669761964307785747042899906134978176235364550088292064369718858957714207887160389309907398888855527568538981165502207105262253730914031506070653354154651840814457348655601986668812601654759867484691971807323288506727767144280879796929700535009503212107773367676962512207793637346589455603166677337083964802047541805848355553534370046730835736375487916228109058267430164828448507490882602741053704813544086036678242813352186943488432272329927495452671067552290804133834298091294028089970619368939702258684041413264025570385181407961063952885420168899063876456323406988487322764201853058991463539637020724019382989590426672332759053003035447446995073636094896483019128335813042535845530205028188036632745810784479642159522274317457046905990712295038200443001360198746219132751454778509205908087104606584712482086207350536839893162077249039800580396405238914194377391183517772437958570611940064673812174342698048855681185582038238699909094158986061965183648457222114747431079552426953693589121003570355849318303620887684511594158440473245137993973796860133272072262538980742108685812387769004299360450682137619207231654529906613459189701795022787774417671676082572674620043919491297611011409505842583080920303923234351129121333912871920135108520922690757666139089546765936529337508901005991529536148448540895036606940194902034879285555643839699508636865480691998740758088899694511570865743517411424599859227985709022991167094648481492030586476854316558996858403703075478822473203667567560031816650877970166276260927248515912378570984592775558307087768046650198708334202591851524035237412967867127307432983978552932389024112199709845142906473214936124996579420824588211209774088251846900638005303089427507582428623186836775722534758080256522629653815610844433770836156159255015586856196893527491425177930520084835388190361099778197171034512459003505376930948185262834729014065513453222773592984285844856603248778240271876680668640907458604801493843724596161647781518475420016133080279723797698755002567544894985627586680024517144924781255874617388897293
let row := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
let unit := fun w : ℕ → ℝ => (∀ x ∈ D, 0 < w x) ∧ (∑ x ∈ D, w x) = 1
let fail := fun E : Finset ℕ =>
  ∃ w v : ℕ → ℝ, unit w ∧ unit v ∧ (∃ x ∈ D, w x ≠ v x) ∧
    ∀ i ∈ I \ E, sq D (row i) w = sq D (row i) v
let count := fun a : ℕ =>
  ((I.powersetCard 2).filter fun E => (E ∩ Finset.range 29).card = a ∧ fail E).card
count 0 = 10585 ∧ count 1 = 442 ∧ count 2 = 65) := by
  classical
  intro sq D0 I0 tape row unit fail count
  have re (i : ℕ) (hi : i ∈ Puncture.I) : row i = R i :=
    row_check4 ⟨i,mem_range.mp hi⟩
  have eq (E : Finset ℕ) : fail E ↔ fail4 E := by
    have rw4 (w : ℕ → ℝ) (i : ℕ) (hi : i ∈ I0 \ E) :
        sq D0 (row i) w = (score w i)^2 := by
      rw [re i (mem_sdiff.mp hi).1,← TLS02.readout]
      rfl
    constructor
    · rintro ⟨w,v,hw,hv,x,h⟩
      exact ⟨w,v,hw,hv,x,fun i hi => (rw4 w i hi).symm.trans ((h i hi).trans (rw4 v i hi))⟩
    · rintro ⟨w,v,hw,hv,x,h⟩
      exact ⟨w,v,hw,hv,x,fun i hi => (rw4 w i hi).trans ((h i hi).trans (rw4 v i hi).symm)⟩
  have ce (a : ℕ) : count a = total4 a := by
    unfold count
    refine Eq.trans ?_ (counts4 a)
    exact congrArg Finset.card (Finset.filter_congr fun E _ => and_congr_right fun _ => eq E)
  rw [ce,ce,ce]
  exact bins_ok4
