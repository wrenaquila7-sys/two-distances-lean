module

public import Equality.Inverse

/-! Equal projected distributions up to translation.
Their first moments determine the translation in each direction. -/

open Set MeasureTheory Measure
open scoped Pointwise ENNReal

@[expose] public section

namespace TwoDistances.BM

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {K J : Set E} {f : E →L[ℝ] ℝ}
    {a b : ℝ → ℝ} {R : ℝ}

/-- A positive cut volume puts the cut at or above its quantile,
including when the level is outside the range of the functional. -/
theorem InverseCut.compare (ha : InverseCut μ K f R a) (hb : InverseCut μ J f R b)
    (hk : Body K) (hj : Body J) (hr : rootVol μ K = R)
    {s t : ℝ} (hc : ∀ u ∈ Icc 0 R, a u - b u = s - t) :
    μ.real (cut K f s) ≤ μ.real (cut J f t) := by
  by_cases he : cut K f s = ∅
  · rw [he,measureReal_empty]
    exact measureReal_nonneg
  let u := rootVol μ (cut K f s)
  have hu : u ∈ Icc 0 R := by rw [← hr]; exact cut_bounds μ hk.compact f s
  have h : a u ≤ s := by
    by_contra! hlt
    obtain ⟨x,hx,hxs⟩ := nonempty_iff_ne_empty.mpr he
    have hs := (hk.levels f).out (mem_image_of_mem f hx) (ha u hu).1
      (show s ∈ Icc (f x) (a u) from ⟨hxs,hlt.le⟩)
    exact (cut_increasing μ hk f hs (ha u hu).1 hlt).ne (ha u hu).2.symm
  have hle : b u ≤ t := by linarith [hc _ hu]
  have heq : μ.real (cut J f (b u)) = μ.real (cut K f s) :=
    (root_eq μ).mp (hb u hu).2
  exact heq.ge.trans (cut_mono μ hj.compact f hle)

theorem InverseCut.projections (ha : InverseCut μ K f R a) (hb : InverseCut μ J f R b)
    (hk : Body K) (hj : Body J) (hr : rootVol μ K = R) (hr' : rootVol μ J = R)
    {c : ℝ} (hc : ∀ u ∈ Icc 0 R, a u - b u = c) :
    (μ.restrict K).map f = (μ.restrict J).map (fun x => f x + c) := by
  have : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr hk.compact.measure_lt_top.ne
  apply Measure.ext_of_Iic
  intro s
  have hm : Measurable (fun x => f x + c) := (f.continuous.add continuous_const).measurable
  rw [map_cut,Measure.map_apply hm measurableSet_Iic,
    Measure.restrict_apply (measurableSet_Iic.preimage hm)]
  have he : (fun x => f x + c) ⁻¹' Iic s ∩ J = cut J f (s-c) := by
    ext x
    simp only [cut,mem_inter_iff,mem_preimage,mem_Iic,le_sub_iff_add_le,and_comm]
  rw [he]
  apply (measureReal_eq_measureReal_iff (cut_compact hk.compact f s).measure_lt_top.ne
    (cut_compact hj.compact f (s-c)).measure_lt_top.ne).mp
  exact le_antisymm (ha.compare hb hk hj hr (fun u hu => by linarith [hc u hu]))
    (hb.compare ha hj hk hr' (fun u hu => by linarith [hc u hu]))

noncomputable def center (μ : Measure E) (K : Set E) : E :=
  (μ.real K)⁻¹ • ∫ x in K, x ∂μ

omit [Nontrivial E] in
theorem projected_centers (hk : Body K) (hj : Body J)
    (he : μ.real K = μ.real J) {c : ℝ}
    (h : (μ.restrict K).map f = (μ.restrict J).map (fun x => f x + c)) :
    f (center μ K) - f (center μ J) = c := by
  let _ := FiniteDimensional.completeSpace ℝ E
  have : IsFiniteMeasure (μ.restrict J) := isFiniteMeasure_restrict.mpr hj.compact.measure_lt_top.ne
  have hp : 0 < μ.real J :=
    ENNReal.toReal_pos (μ.measure_pos_of_nonempty_interior hj.full).ne' hj.compact.measure_lt_top.ne
  have hi : (∫ x in K, f x ∂μ) = ∫ x in J, f x + c ∂μ := by
    calc
      _ = ∫ t : ℝ, id t ∂(μ.restrict K).map f :=
        (integral_map f.continuous.aemeasurable continuous_id.aestronglyMeasurable).symm
      _ = _ := by
        rw [h]
        exact integral_map (f.continuous.add continuous_const).aemeasurable
          continuous_id.aestronglyMeasurable
  have hJ : Integrable (fun x => f x) (μ.restrict J) := f.continuous.continuousOn.integrableOn_compact hj.compact
  rw [integral_add hJ (integrable_const c),setIntegral_const,smul_eq_mul] at hi
  have hm (A : Set E) (ha : IsCompact A) : (∫ x in A, f x ∂μ) = f (∫ x in A, x ∂μ) :=
    f.integral_comp_comm (continuous_id.continuousOn.integrableOn_compact ha)
  rw [hm K hk.compact,hm J hj.compact] at hi
  rw [center,center,map_smul,map_smul,he,smul_eq_mul,smul_eq_mul,hi]
  field_simp
  ring

end TwoDistances.BM
