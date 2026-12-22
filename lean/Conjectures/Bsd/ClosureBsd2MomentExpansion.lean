import Mathlib

theorem Conjectures.Bsd.ClosureBsd2MomentExpansion : (by
  classical
  exact
    ∀ {α : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α} [MeasureTheory.SFinite μ]
        {a b c d : α → ℝ} {u v w z s t : ℝ}
        (ha : MeasureTheory.Integrable a μ ∧ ∫ x, a x ∂μ = 0)
        (hb : MeasureTheory.Integrable b μ ∧ ∫ x, b x ∂μ = 0)
        (hc : MeasureTheory.Integrable c μ ∧ ∫ x, c x ∂μ = 0)
        (hd : MeasureTheory.Integrable d μ ∧ ∫ x, d x ∂μ = 0)
        (hab : MeasureTheory.Integrable (fun x => a x * b x) μ ∧ ∫ x, a x * b x ∂μ = u)
        (hcd : MeasureTheory.Integrable (fun x => c x * d x) μ ∧ ∫ x, c x * d x ∂μ = v)
        (hac : MeasureTheory.Integrable (fun x => a x * c x) μ ∧ ∫ x, a x * c x ∂μ = w)
        (hbd : MeasureTheory.Integrable (fun x => b x * d x) μ ∧ ∫ x, b x * d x ∂μ = z)
        (had : MeasureTheory.Integrable (fun x => a x * d x) μ ∧ ∫ x, a x * d x ∂μ = s)
        (hbc : MeasureTheory.Integrable (fun x => b x * c x) μ ∧ ∫ x, b x * c x ∂μ = t)
        (habc : MeasureTheory.Integrable (fun x => a x * b x * c x) μ)
        (habd : MeasureTheory.Integrable (fun x => a x * b x * d x) μ)
        (hacd : MeasureTheory.Integrable (fun x => a x * c x * d x) μ)
        (hbcd : MeasureTheory.Integrable (fun x => b x * c x * d x) μ),
      MeasureTheory.Integrable (fun x : α × α =>
          (a x.1 + a x.2) * (b x.1 + b x.2) * ((c x.1 + c x.2) * (d x.1 + d x.2))
          - a x.1 * b x.1 * (c x.1 * d x.1)
          - a x.2 * b x.2 * (c x.2 * d x.2)) (μ.prod μ) ∧
        ∫ x : α × α,
          ((a x.1 + a x.2) * (b x.1 + b x.2) * ((c x.1 + c x.2) * (d x.1 + d x.2))
          - a x.1 * b x.1 * (c x.1 * d x.1)
          - a x.2 * b x.2 * (c x.2 * d x.2)) ∂(μ.prod μ)
          = 2 * u * v + 2 * w * z + 2 * s * t) := by
  intro α _ μ _ a b c d u v w z s t ha hb hc hd hab hcd hac hbd had hbc habc habd hacd hbcd
  let term (f g : α → ℝ) (p : α × α) := f p.1 * g p.2
  let H (f : α × α → ℝ) (b : ℝ) := MeasureTheory.Integrable f (μ.prod μ) ∧
    ∫ x, f x ∂(μ.prod μ) = b
  have prod {f g : α → ℝ} (hf : MeasureTheory.Integrable f μ)
      (hg : MeasureTheory.Integrable g μ) :
      H (term f g) ((∫ x, f x ∂μ) * ∫ x, g x ∂μ) :=
    ⟨hf.mul_prod hg, MeasureTheory.integral_prod_mul f g⟩
  have sum {f g : α × α → ℝ} {m n : ℝ} (hf : H f m) (hg : H g n) :
      H (f + g) (m + n) := by
    refine ⟨hf.1.add hg.1, ?_⟩
    simp only [Pi.add_apply, MeasureTheory.integral_add hf.1 hg.1, hf.2, hg.2]
  have eq : (fun x : α × α =>
      (a x.1 + a x.2) * (b x.1 + b x.2) * ((c x.1 + c x.2) * (d x.1 + d x.2))
      - a x.1 * b x.1 * (c x.1 * d x.1)
      - a x.2 * b x.2 * (c x.2 * d x.2)) =
      term a (fun x => b x * c x * d x) +
      term b (fun x => a x * c x * d x) +
      term c (fun x => a x * b x * d x) +
      term d (fun x => a x * b x * c x) +
      term (fun x => a x * b x) (fun x => c x * d x) +
      term (fun x => c x * d x) (fun x => a x * b x) +
      term (fun x => a x * c x) (fun x => b x * d x) +
      term (fun x => b x * d x) (fun x => a x * c x) +
      term (fun x => a x * d x) (fun x => b x * c x) +
      term (fun x => b x * c x) (fun x => a x * d x) +
      term (fun x => a x * b x * c x) d +
      term (fun x => a x * b x * d x) c +
      term (fun x => a x * c x * d x) b +
      term (fun x => b x * c x * d x) a := by
    funext x
    simp only [Pi.add_apply, term]
    ring
  have out := sum (sum (sum (sum (sum (sum (sum (sum (sum (sum (sum (sum (sum
      (prod ha.1 hbcd)
      (prod hb.1 hacd))
      (prod hc.1 habd))
      (prod hd.1 habc))
      (prod hab.1 hcd.1))
      (prod hcd.1 hab.1))
      (prod hac.1 hbd.1))
      (prod hbd.1 hac.1))
      (prod had.1 hbc.1))
      (prod hbc.1 had.1))
      (prod habc hd.1))
      (prod habd hc.1))
      (prod hacd hb.1))
      (prod hbcd ha.1)
  rw [ha.2, hb.2, hc.2, hd.2, hab.2, hcd.2, hac.2, hbd.2, had.2, hbc.2] at out
  rw [eq]
  refine ⟨out.1, ?_⟩
  rw [out.2]
  ring
