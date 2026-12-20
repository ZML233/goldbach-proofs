import Conjectures.Cuts.Refute6af5df85eaa9a265b5dead03.Generic
import Conjectures.Cuts.Refute6af5df85eaa9a265b5dead03.Covers
import Conjectures.Cuts.Refute6af5df85eaa9a265b5dead03.Blowup
import Conjectures.Cuts.Refute6af5df85eaa9a265b5dead03.Sections
import Conjectures.Cuts.Refute6af5df85eaa9a265b5dead03.AtInfinity
import Conjectures.Cuts.Refute6af5df85eaa9a265b5dead03.Residual
import Conjectures.Cuts.Refute6af5df85eaa9a265b5dead03.Smooth
import Conjectures.Cuts.Refute6af5df85eaa9a265b5dead03.Arithmetic
import Conjectures.Cuts.Refute6af5df85eaa9a265b5dead03.Plane

noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry
namespace Paired
theorem normalized_false {f : B ℚ} {d : ℕ} (hn : Normal f d) (hq : RationalBij f) : False := by
  obtain ⟨u, hu, ht, hc⟩ := exists_generic
  have hf := lift_bij u f hq
  have hpoints := cover_points f (t u) ht hc hf hq
  obtain ⟨x, hx, hfx⟩ := (hpoints 0 1 zero_ne_one).1
  obtain ⟨φ, hφ⟩ := plane_embedding x hx
  have hr : RelClosed (emb f) := closed_pull φ (emb f) (by rw [hφ, hfx]; exact hc)
  rcases resolve_plane f d hn with hW | hH
  · obtain ⟨W⟩ := hW
    obtain ⟨s⟩ := sections hn hr W
    obtain ⟨p, hp, he⟩ := residual hn W s (res_degree hn W s)
    exact hp (unique_generic φ f hf p he)
  · obtain ⟨H⟩ := hH
    obtain ⟨D₀, D₁, hD⟩ := standard_exists
    obtain ⟨a,b,hab,U,hU,hm⟩ := make_menu hn H D₀ D₁ hD
    obtain ⟨y, hy, hfy⟩ := (hpoints a b hab).2
    obtain ⟨ψ, hψ⟩ := plane_embedding y hy
    have hpow : ψ (ratio f a b) = (t u) ^ 4 := by
      unfold ratio
      rw [map_div₀, map_sub, map_sub, hψ, map_ratCast, map_ratCast]
      exact hfy
    exact arithmetic u hu ψ D₀ D₁ hD _ _ U (high_ind hn hr H a b hab) hU hpow hm

end Paired

theorem Conjectures.Cuts.Refute6af5df85eaa9a265b5dead03 : ¬ (by
  classical
  exact
    ∃ F : MvPolynomial (Fin 2) ℚ,
      Function.Bijective (fun a : Fin 2 → ℚ => MvPolynomial.eval a F)) := by
  rintro ⟨f,hf⟩
  obtain ⟨g,d,hn,hg⟩ := Paired.normalize_exists f hf
  exact Paired.normalized_false hn hg
