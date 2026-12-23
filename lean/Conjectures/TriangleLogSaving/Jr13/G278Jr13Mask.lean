import Conjectures.TriangleLogSaving.Jr13.G278Jr13Geometry

namespace JR13
open Finset
open Puncture (mask mark)

def baseBits (r : ℕ) : ℕ :=
  if r < 1124 then TLS09.rb r &&& (2^1120 - 1) else 0

def tileBits (r : ℕ) : ℕ :=
  match attachmentAt r with
  | none => 0
  | some a => mask [attach a.left, attach a.right]

def singletonBits (r : ℕ) : ℕ :=
  if r ∈ singletonRows then 2^1128 else 0

def rb (r : ℕ) : ℕ := baseBits r ||| (tileBits r ||| singletonBits r)

private lemma base_bit (r x : ℕ) : (baseBits r).testBit x = true ↔ x ∈ basePart r := by
  by_cases h : r < 1124
  · simp [baseBits,basePart,baseSlice,h,Nat.testBit_two_pow_sub_one,TLS09.bit,and_comm]
  · simp [baseBits,basePart,h]

private lemma pair_bit (r x : ℕ) : (tileBits r).testBit x = true ↔ x ∈ tilePart r := by
  cases h : attachmentAt r with
  | none => simp [tileBits,tilePart,localPair,h]
  | some a =>
    unfold tileBits tilePart localPair
    rw [h,mark]
    simp only [List.mem_cons,List.not_mem_nil,or_false,image_insert,image_singleton,
      mem_insert,mem_singleton]

private lemma singleton_bit (r x : ℕ) :
    (singletonBits r).testBit x = true ↔ x ∈ singletonPart r := by
  by_cases h : r ∈ singletonRows <;>
    simp [singletonBits,singletonPart,h,Nat.testBit_two_pow] <;> exact eq_comm

lemma bit (r x : ℕ) : (rb r).testBit x = true ↔ x ∈ R r := by
  simp only [rb,Nat.testBit_or,Bool.or_eq_true,base_bit,pair_bit,singleton_bit,R,row,mem_union]

def rowList (r : ℕ) : List ℕ :=
  (if r < 1124 then (TLS09.rows r).filter (· < 1120) else []) ++
  ((attachmentAt r).elim [] (fun a => [attach a.left,attach a.right])) ++
  (if r ∈ singletonRows then [1128] else [])

lemma rowList_mem {r x : ℕ} : x ∈ rowList r ↔ x ∈ R r := by
  by_cases h : r < 1124 <;> by_cases hs : r ∈ singletonRows <;>
    cases he : attachmentAt r <;>
    simp [rowList, row, basePart, baseSlice, TLS09.R, tilePart, localPair,
      singletonPart, h, hs, he, and_comm, or_assoc, eq_comm] <;> tauto

def cols (x : ℕ) : List ℕ :=
  if x < 1120 then TLS09.cols x
  else if x = 1128 then [62,119,134,1061,1107,1132]
  else (attachments.filter fun a => attach a.left == x || attach a.right == x).flatMap
    fun a => [a.parentRow,a.childRow]

end JR13
