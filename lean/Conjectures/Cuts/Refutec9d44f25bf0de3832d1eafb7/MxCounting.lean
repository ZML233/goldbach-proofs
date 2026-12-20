import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.MxWalk
noncomputable section
open Finset Filter
open scoped Classical
namespace Mx
def repeatedGoal : Prop := ∀ {Y A B P Q : ℕ} (s : Scale Y A B P Q), 
 (walks (edges A B P Q)).card ≤ (regulars (edges A B P Q)).card + Y^11210

def identity4Goal : Prop := ∀ {Y A B P Q : ℕ} (s : Scale Y A B P Q) {z : Path4} (hz : z ∈ regulars (edges A B P Q)), 
 let b := z.1.1.1.2
 let c := z.1.2.1.1
 let e := z.2.1.1.1
 let f := z.2.1.1.2
 let h := z.2.2.1.2
 let d := z.1.2.1.2
 let g := z.2.2.1.1
 let a := z.1.1.1.1
 let p := z.1.1.2.1
 h ≠ f ∧ d ∈ validD B b c e f h ∧ p ∈ subD Y b c e f h d ∧ a ∈ possibilities Y A b c e f h d g p ∧
 (total z.1.1:ℤ)*rr b c e f h d + (p:ℤ)*det4 b c e f h d g a = 0

def harmonicGoal : Prop := ∀ {Y A B P Q : ℕ} (s : Scale Y A B P Q) {b c e f h : ℕ} (hb : b ∈ pr B) (hc : c ∈ smallA A) (he : e ∈ smallA A) (hf : f ∈ pr B) (hh : h ∈ pr B), 
 ∃ d₀ : ℕ, (∑ d ∈ (validD B b c e f h).erase d₀, 1 / ((rr b c e f h d).natAbs : ℝ)) * ((A:ℝ)*B) ≤ (Y:ℝ)^2

def divisorLimitGoal : Prop :=  ∀ᶠ Y : ℕ in atTop, ∀ n : ℕ, 0 < n → n ≤ Y^5000 → n.divisors.card ≤ Y

def factorTotalGoal : Prop := ∀ {Y A B P Q : ℕ} (s : Scale Y A B P Q) (dvlim : ∀ n : ℕ, 0 < n → n ≤ Y^5000 → n.divisors.card ≤ Y), 
 (∑ t ∈ parSet A B, factor t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) ≤ Y^8003

def possibleBoundGoal : Prop := ∀ {Y A B P Q : ℕ} (s : Scale Y A B P Q) {b c e f h : ℕ} (hb : b ∈ pr B) (hc : c ∈ smallA A) (he : e ∈ smallA A) (hf : f ∈ pr B) (hh : h ∈ pr B)  {d g p : ℕ} (hd : d ∈ validD B b c e f h) (hp : p ∈ subD Y b c e f h d) (hbh : b ≠ h) (hhf : h ≠ f) (hnd : ¬ d ∣ (rr b c e f h d).natAbs), 
 ((possibilities Y A b c e f h d g p).card:ℝ) ≤ 1 + 16 * (Y:ℝ)^4801 * factor c e f h / (rr b c e f h d).natAbs

def exceptionalGoal : Prop := ∀ {Y A B P Q : ℕ} (s : Scale Y A B P Q) {b c e f h : ℕ} (hb : b ∈ pr B) (hc : c ∈ smallA A) (he : e ∈ smallA A) (hf : f ∈ pr B) (hh : h ∈ pr B)  (hhf : h ≠ f) (dvlim : ∀ n : ℕ, 0 < n → n ≤ Y^5000 → n.divisors.card ≤ Y), 
 ((validD B b c e f h).filter fun d => d ∣ (rr b c e f h d).natAbs).card ≤ Y ∧
 (∀ d ∈ validD B b c e f h, (subD Y b c e f h d).card ≤ Y)

end Mx
