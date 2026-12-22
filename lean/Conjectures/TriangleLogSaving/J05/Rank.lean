import Conjectures.TriangleLogSaving.J05.Aliases
import Conjectures.TriangleLogSaving.J05.Recovery

namespace JFive
open Filter Finset

lemma rank_at {s t : ℕ} (hs : s < 20) (doneT : doneAt t) :
    rankTest (891+20*t+s) := by
  intro i j k _ _ _ ij jk a b c x y z hx hy hz f _ fi fj fk
  let n := 891+20*t+s
  let r := trio i j k x y z
  have test : r.test = true := tri_checks ij jk a b c hx hy hz
  have sound : works r s t := doneT s (mem_range.mpr hs)
    (kind i) (mem_range.mpr (kind_lt _)) (kind j) (mem_range.mpr (kind_lt _))
    (kind k) (mem_range.mpr (kind_lt _)) x y z test
  obtain ⟨u,hu,si,sj,sk⟩ := rows_time a b c x y z
  have ci : combined n i x = r.actual s t r.x (16^u) := combine_form hs hx r _ si
  have cj : combined n j y = r.actual s t r.y (16^u) := combine_form hs hy r _ sj
  have ck : combined n k z = r.actual s t r.z (16^u) := combine_form hs hz r _ sk
  apply free_of_vol
  have dir : vol (combined n i x) (combined n j y) (combined n k z)
      (signedV s t direction 0) ≠ 0 := by
    rw [ci,cj,ck]
    exact sound.1 _
  by_cases h1 : accepts r.x (kind f)
  · by_cases h2 : accepts r.y (kind f)
    · by_cases h3 : accepts r.z (kind f)
      · have ct : Context r (kind f) := ⟨kind_lt _,kind_lt _,kind_lt _,h1,h2,h3⟩
        have hf : epoch f = 0 ∨ scale (kind f) ≠ 0 := by
          rcases lt_or_ge f 895 with h|h
          · exact Or.inl (old_epoch h)
          · exact Or.inr (scale_ne h)
        have h := sound.2 _ (kind_lt _) ct u (epoch f) hu hf
        have ef : control n f = signedV s t (base (kind f) +
            ((16:ℤ)^epoch f * scale (kind f)) • direction) (topMark (kind f)) := by
          rw [control_form hs,mu,amp,mul_comm (scale _),top_kind]
        change vol (combined n i x) (combined n j y) (combined n k z) (control n f) ≠ 0
        rw [ci,cj,ck,ef]
        exact h
      · obtain ⟨w,nz,e⟩ := displaced (t:=t) hs fk h3
        rw [e,v4,eq34,zero_add]
        exact mul_ne_zero nz dir
    · obtain ⟨w,nz,e⟩ := displaced (t:=t) hs fj h2
      rw [e,v4,eq24,zero_add]
      exact mul_ne_zero nz dir
  · obtain ⟨w,nz,e⟩ := displaced (t:=t) hs fi h1
    rw [e,v4,eq14,zero_add]
    exact mul_ne_zero nz dir

theorem enough : ∃ n₀ : ℕ, 951 ≤ n₀ ∧ ∀ n ≥ n₀, rankTest n := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 ev_done
  refine ⟨951+20*T,by omega,?_⟩
  intro n hn
  have h := rank_at (s:=(n-891) % 20) (by omega) (hT ((n-891)/20) (by omega))
  rwa [show 891+20*((n-891)/20)+(n-891) % 20 = n by omega] at h

lemma signed_read (n i : ℕ) (w : ℕ → ℝ) :
    (∑ x ∈ range n, if x ∈ row n i then -w x else w x) = read n i w := by
  have u : (range n).filter (fun x => x ∈ row n i) = row n i := by
    ext x
    rw [mem_filter]
    exact and_iff_right_of_imp (fun h => small _ _ h)
  have v : (∑ x ∈ range n, if x ∈ row n i then w x else 0) = ∑ x ∈ row n i, w x := by
    rw [←sum_filter,u]
  rw [read,mass,←v,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  split <;> ring
end JFive
