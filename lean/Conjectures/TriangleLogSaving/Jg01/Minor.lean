import Conjectures.TriangleLogSaving.Jg01.Data
namespace Conjectures.TriangleLogSaving.Jg01Data
open Finset Matrix
open scoped BigOperators Matrix

def pRows : Array Nat := #[0,3,4,5,6,7,8,9,10,11,12,13,2,14,16,17,18,19,20,1,21,23,24,25,26,27,28,29,30,31,33,32,15,34,36,38,39,40,41,42,43,44,45,46,37,48,49,50,51,52,53,54,55,56,22,58,59,60,61,62,63,64,65,66,67,47,69,35,71,72,68,75,76,77,78,79,81,80,82,84,83,57,86,85,73,74,94,96,70,89,93,95,88,100,101,87,109,98,97,106,90,102,115,104,99,114,133,118,91,105,141,107,126,113,137,175,134,135,146,108,123,168,130,154,124,164,150,122,160,165,144,140,103,148,112,131,172,176,110,119,171,128,117,163,138,125,158,92,167,162,136,132,142,127,161,174,159,178,147,129,152,151,143,173,120,157,169,145]
def pRow (i : Fin 168) : Fin 179 := Fin.ofNat 179 (pRows[i.val]!)
def pCols : Array Nat := #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,106,107,108,110,111,112,113,114,116,117,118,119,120,121,122,123,124,125,126,127,128,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171]
def pCol (i : Fin 168) : ℕ := pCols[i.val]!
def sign (r : Fin 179) (x : ℕ) : ℤ := if (mask r).testBit x then -1 else 1
private def lists : Array (List (Fin 168)) := #[[12],[0,35],[1,30,36],[2,37],[3,38],[4,39],[5,40],[6,41],[7,42],[8,43],[9,44],[10,45],[32],[11,46],[13,48],[14,49],[9,15,50],[16,51],[17,52],[19],[18,53],[20,55],[21,56],[22,57],[23,58],[24,59],[25,60],[26,61],[27,62],[28,63],[30,65],[29,64],[6,12,47],[31,66],[33,68],[0,70],[1,71],[2,72],[3,73],[4,74],[5,75],[6,76],[7,77],[8,78],[34,69],[10,80],[11,81],[11,12,82],[13,83],[14,84],[15,85],[16,86],[17,87],[18,88],[19,54],[20,90],[21,91],[22,92],[23,93],[24,94],[25,95],[26,96],[27,97],[28,98],[29,99],[9,79],[31,101],[32,67],[33,103],[34,104],[30,100],[35,86,106,124,138],[36,87,107,125,139],[37,88,140],[38,89,108,126,141],[39,90,109,127,142],[41,92,111,129,144],[40,91,110,128,143],[42,93,112,130,145],[44,95,113,132,147],[43,94,131,146],[18,19,89],[46,97,115,134,149],[45,96,114,133,148],[68,84,122,136],[69,85,105,123,137],[51,102,107,120,154],[52,103,121,155],[31,32,102],[37,81,123,136,151],[39,83,125,138,153],[40,84,139,154],[48,99,117,151],[42,86,127,141,156],[8,9,14,41,49,57,79,92,101,109,111,129,136,144,156],[47,98,116,135,150],[10,11,16,43,51,59,81,94,103,111,131,138,146,158],[53,104,108,122,156],[41,85,126,140,155],[55,71,110,124,158],[49,100,105,118,152],[54,70,109,123,157],[57,73,112,160],[43,87,128,142,157],[57,101,109,136,156],[23,24,29,37,56,64,72,81,94,111,123,125,136,151,159],[0,1,6,41,49,68,71,84,93,122,134,136,148,163],[12,13,18,45,53,61,70,83,96,114,133,140,148,160],[38,82,124,137,152],[9,10,15,42,50,58,80,93,102,110,112,130,137,145,157],[28,29,34,42,61,69,77,86,99,115,127,129,141,156,164],[59,103,111,138,158],[63,72,114,142,162],[11,12,17,44,52,60,82,95,104,112,113,132,139,147,159],[65,74,116,144,164],[56,100,108,155],[15,16,21,48,56,64,73,86,99,115,117,143,151,163],[27,28,33,41,60,68,76,85,98,114,126,128,140,155,163],[2,3,8,35,43,51,73,86,95,106,124,138,150,165],[44,88,129,143,158],[13,14,19,46,54,62,71,84,97,113,115,134,141,149,161],[35,79,121,149],[60,76,114,128,163],[1,30,31,36,44,63,79,88,101,117,129,131,143,158,166],[25,26,31,39,58,66,74,83,96,125,126,138,153,161],[5,6,11,38,46,54,76,89,98,107,108,126,141,153],[67,76,118,146,166],[47,91,132,146,161],[2,31,32,37,45,64,80,89,102,118,130,132,144,159,167],[20,21,26,53,61,69,78,91,104,108,120,122,148,156],[66,75,117,145,165],[16,17,22,49,57,65,74,87,100,105,116,118,144,152,164],[58,102,110,137,157],[0,29,30,35,43,62,78,87,100,116,128,130,142,157,165],[45,89,130,144,159],[64,73,115,143,163],[4,33,34,39,47,66,82,91,104,120,132,134,146,161],[7,8,13,40,48,56,78,91,100,108,110,128,143,155],[56,72,111,125,159],[24,25,30,38,57,65,73,82,95,112,124,137,152,160],[21,22,27,35,54,62,70,79,92,109,121,123,149,157],[14,15,20,47,55,63,72,85,98,114,116,135,142,150,162],[46,90,131,145,160],[54,98,107,153],[50,94,135,149,164],[59,75,113,127,162],[4,5,10,37,45,53,75,88,97,106,140,152,167],[50,101,106,119,153],[66,82,120,134],[69,78,120,148],[61,77,115,129,164],[49,93,134,148,163],[1,2,7,8,9,14,41,42,49,50,57,69,72,79,85,92,94,101,105,109,111,123,129,135,136,137,144,149,156,164],[48,92,133,147,162],[65,81,119,133],[36,80,122,150],[19,20,25,52,60,68,77,90,103,119,121,147,155,167],[0,5,34,40,48,67,70,83,92,121,133,135,147,162],[17,18,23,50,58,66,75,88,101,106,117,119,145,153,165],[26,27,32,40,59,67,75,84,97,113,127,139,154,162],[3,4,9,36,44,52,74,87,96,105,107,125,139,151,166],[52,96,105,151,166],[62,78,116,130,165],[67,83,121,135],[58,74,126,161],[53,97,106,152,167],[55,99,154],[51,95,150,165]]
def negs (i : Fin 168) := lists[i.val]!
theorem negs_nodup : ∀ i, (negs i).Nodup := by decide +kernel
private def checkNN (r : Nat) := (List.range 168).all fun c =>
    let i := Fin.ofNat 168 r
    let j := Fin.ofNat 168 c
    (negs i).contains j == (mask (pRow i)).testBit (pCol j)
private def checkNS (b : Nat) := (List.range 7).all fun k => checkNN (7*b+k)
private theorem ns0 : checkNS 0=true := by decide +kernel
private theorem ns1 : checkNS 1=true := by decide +kernel
private theorem ns2 : checkNS 2=true := by decide +kernel
private theorem ns3 : checkNS 3=true := by decide +kernel
private theorem ns4 : checkNS 4=true := by decide +kernel
private theorem ns5 : checkNS 5=true := by decide +kernel
private theorem ns6 : checkNS 6=true := by decide +kernel
private theorem ns7 : checkNS 7=true := by decide +kernel
private theorem ns8 : checkNS 8=true := by decide +kernel
private theorem ns9 : checkNS 9=true := by decide +kernel
private theorem ns10 : checkNS 10=true := by decide +kernel
private theorem ns11 : checkNS 11=true := by decide +kernel
private theorem ns12 : checkNS 12=true := by decide +kernel
private theorem ns13 : checkNS 13=true := by decide +kernel
private theorem ns14 : checkNS 14=true := by decide +kernel
private theorem ns15 : checkNS 15=true := by decide +kernel
private theorem ns16 : checkNS 16=true := by decide +kernel
private theorem ns17 : checkNS 17=true := by decide +kernel
private theorem ns18 : checkNS 18=true := by decide +kernel
private theorem ns19 : checkNS 19=true := by decide +kernel
private theorem ns20 : checkNS 20=true := by decide +kernel
private theorem ns21 : checkNS 21=true := by decide +kernel
private theorem ns22 : checkNS 22=true := by decide +kernel
private theorem ns23 : checkNS 23=true := by decide +kernel
private theorem checkNeg (b : Fin 24) : checkNS b.val=true := by
  fin_cases b
  · exact ns0
  · exact ns1
  · exact ns2
  · exact ns3
  · exact ns4
  · exact ns5
  · exact ns6
  · exact ns7
  · exact ns8
  · exact ns9
  · exact ns10
  · exact ns11
  · exact ns12
  · exact ns13
  · exact ns14
  · exact ns15
  · exact ns16
  · exact ns17
  · exact ns18
  · exact ns19
  · exact ns20
  · exact ns21
  · exact ns22
  · exact ns23

theorem signed_negs (i j : Fin 168) : sign (pRow i) (pCol j) = if j ∈ negs i then -1 else 1 := by
  let b : Fin 24 := ⟨i.val/7,by have := i.isLt; omega⟩
  have hr : 7*b.val + i.val % 7=i.val := by dsimp [b]; omega
  have ha := List.all_eq_true.mp (checkNeg b) (i.val % 7) (List.mem_range.mpr (by omega))
  rw [hr] at ha
  have hb := List.all_eq_true.mp ha j.val (List.mem_range.mpr j.isLt)
  have eq : (negs i).contains j = (mask (pRow i)).testBit (pCol j) := by
    simpa only [beq_iff_eq,Fin.ofNat_val_eq_self] using hb
  simp only [sign,←eq,List.contains_iff_mem]
theorem pCol_mem : ∀ i, pCol i ∈ D := by decide +kernel

def denom : ℤ := 17694324
def ColumnWitness (j : Fin 168) : Prop := ∃ v : Fin 168 → ℤ, ∀ i : Fin 168,
    ∑ k, sign (pRow i) (pCol k) * v k = if i=j then denom else 0

theorem sparse_dot {n : ℕ} (L : List (Fin n)) (nd : L.Nodup) (v : Fin n → ℤ) :
    (∑ k : Fin n, (if k∈L then -1 else 1 : ℤ)*v k) =
      ((List.finRange n).map v).sum-2*(L.map v).sum := by
  have ht : (Finset.univ.filter fun k=>k∈L)=L.toFinset := by ext; simp
  calc
    _ = ∑ k : Fin n, (v k - (if k∈L then 2*v k else 0)) := by
      apply Finset.sum_congr rfl; intro k _; by_cases h : k∈L <;> simp [h] <;> ring
    _ = _ := by
      rw [Finset.sum_sub_distrib,← Finset.sum_filter,ht,← Finset.mul_sum,List.sum_toFinset v nd,Fin.sum_univ_def]
theorem column_checked (j : Fin 168) (v : Fin 168→ℤ) (total : ℤ)
    (ht : ((List.finRange 168).map v).sum=total)
    (hd : (List.finRange 168).all (fun i => total-2*((negs i).map v).sum == if i=j then denom else 0)=true) :
    ColumnWitness j := by
  refine ⟨v,fun i=>?_⟩
  simp_rw [signed_negs i]
  rw [sparse_dot _ (negs_nodup i), ht]
  exact beq_iff_eq.mp (List.all_eq_true.mp hd i (List.mem_finRange _))
end Conjectures.TriangleLogSaving.Jg01Data
