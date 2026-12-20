module

public import Equality.Quantile
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Volumes of half-space cuts of a convex body. -/

open Set MeasureTheory Measure Topology
open scoped Pointwise ENNReal

@[expose] public section

namespace TwoDistances.BM

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {K : Set E}

structure Body (K : Set E) : Prop where
  compact : IsCompact K
  convex : Convex ℝ K
  full : (interior K).Nonempty

theorem Body.nonempty (h : Body K) : K.Nonempty := h.full.mono interior_subset

theorem Body.neg (h : Body K) : Body (-K) := by
  refine ⟨h.compact.neg,h.convex.neg,?_⟩
  obtain ⟨x,hx⟩ := h.full
  refine ⟨-x,mem_interior_iff_mem_nhds.mpr ?_⟩
  exact continuousAt_neg.preimage_mem_nhds
    (by simpa using (mem_interior_iff_mem_nhds.mp hx))

theorem Body.add {J : Set E} (h : Body K) (k : Body J) : Body (K+J) := by
  refine ⟨h.compact.add k.compact,h.convex.add k.convex,?_⟩
  have ho : IsOpen (interior K + J) := IsOpen.add_right isOpen_interior
  exact (h.full.add k.nonempty).mono (interior_maximal (add_subset_add interior_subset (Subset.rfl)) ho)

def cut (K : Set E) (f : E →L[ℝ] ℝ) (s : ℝ) := K ∩ f ⁻¹' Iic s

theorem cut_compact (h : IsCompact K) (f : E →L[ℝ] ℝ) (s : ℝ) : IsCompact (cut K f s) :=
  h.inter_right (isClosed_Iic.preimage f.continuous)

theorem cut_ne {f : E →L[ℝ] ℝ} {s : ℝ} (hs : s ∈ f '' K) : (cut K f s).Nonempty := by
  obtain ⟨x,hx,rfl⟩ := hs
  exact ⟨x,hx,show f x ≤ f x from le_rfl⟩

theorem neg_level {f : E →L[ℝ] ℝ} {s : ℝ} (hs : s ∈ f '' K) : -s ∈ (-f) '' K := by
  obtain ⟨x,hx,rfl⟩ := hs
  exact ⟨x,hx,rfl⟩

theorem Body.levels (h : Body K) (f : E →L[ℝ] ℝ) : OrdConnected (f '' K) :=
  (h.convex.linear_image f.toLinearMap).ordConnected

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {f : E →L[ℝ] ℝ}

theorem null_level (hf : f ≠ 0) (s : ℝ) : μ (f ⁻¹' {s}) = 0 := by
  rcases (f ⁻¹' {s}).eq_empty_or_nonempty with he|⟨y,hy⟩
  · rw [he, measure_empty]
  change f y = s at hy
  have he : f ⁻¹' {s} = (fun x => x + -y) ⁻¹' (f.toLinearMap.ker : Set E) := by
    ext x
    change f x = s ↔ x + -y ∈ f.toLinearMap.ker
    rw [LinearMap.mem_ker]
    change f x = s ↔ f (x + -y) = 0
    rw [← sub_eq_add_neg, map_sub, sub_eq_zero,hy]
  rw [he,measure_preimage_add_right]
  exact addHaar_submodule μ _ (fun h => hf (by
    ext x
    exact DFunLike.congr_fun (LinearMap.ker_eq_top.mp h) x))

theorem cut_sum (hk : IsCompact K) (hf : f ≠ 0) (s : ℝ) :
    μ.real (cut K f s) + μ.real (cut K (-f) (-s)) = μ.real K := by
  have h := measureReal_union_add_inter (cut_compact hk (-f) (-s)).measurableSet
    (μ:=μ) (cut_compact hk f s).measure_lt_top.ne (cut_compact hk (-f) (-s)).measure_lt_top.ne
  have hu : cut K f s ∪ cut K (-f) (-s) = K := by
    ext x
    simp only [cut,mem_union,mem_inter_iff,mem_preimage,mem_Iic,_root_.neg_apply,
      neg_le_neg_iff,← and_or_left,le_total, and_true]
  have hi : μ (cut K f s ∩ cut K (-f) (-s)) = 0 := by
    refine measure_mono_null (fun x hx => ?_) (null_level μ hf s)
    have h1 : f x ≤ s := hx.1.2
    have h2 : -f x ≤ -s := hx.2.2
    exact show f x = s by linarith
  rw [← h,hu,Measure.real,Measure.real,hi,ENNReal.toReal_zero,add_zero]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem cut_mono (hk : IsCompact K) (f : E →L[ℝ] ℝ) : Monotone (fun t => μ.real (cut K f t)) := by
  intro a b hab
  exact measureReal_mono (inter_subset_inter_right _ (preimage_mono (Iic_subset_Iic.mpr hab)))
    (cut_compact hk f b).measure_lt_top.ne

omit [FiniteDimensional ℝ E] in
theorem cut_strict (h : Body K) (f : E →L[ℝ] ℝ) : StrictMonoOn (fun t => μ.real (cut K f t)) (f '' K) := by
  intro a ha b hb hab
  obtain ⟨t,hat,htb⟩ := exists_between hab
  obtain ⟨x,hx,ex⟩ := (h.levels f).out ha hb (show t ∈ Icc a b from ⟨hat.le,htb.le⟩)
  let U := f ⁻¹' Ioo a b
  have ho : IsOpen U := isOpen_Ioo.preimage f.continuous
  have hx' : x ∈ closure (interior K) := by
    rw [h.convex.closure_interior_eq_closure_of_nonempty_interior h.full]
    exact subset_closure hx
  have hne := mem_closure_iff_nhds.mp hx' U (ho.mem_nhds (by
    change f x ∈ Ioo a b
    rwa [ex,mem_Ioo,and_iff_right hat]))
  have hpos := (ho.inter isOpen_interior).measure_pos μ hne
  have hd : Disjoint (cut K f a) (U ∩ interior K) := disjoint_left.mpr fun _ ha hb =>
    (show a < f _ from hb.1.1).not_ge ha.2
  have hsub : cut K f a ∪ (U ∩ interior K) ⊆ cut K f b := by
    rintro y (⟨hy,ht⟩|⟨ht,hy⟩)
    · exact ⟨hy,le_trans (show f y ≤ a from ht) hab.le⟩
    · exact ⟨interior_subset hy,ht.2.le⟩
  have hfin : μ (cut K f a) ≠ ∞ := (cut_compact h.compact f a).measure_lt_top.ne
  have he := ENNReal.lt_add_right hfin hpos.ne'
  rw [← measure_union hd (ho.inter isOpen_interior).measurableSet] at he
  exact ENNReal.toReal_lt_toReal (cut_compact h.compact f a).measure_lt_top.ne
    (cut_compact h.compact f b).measure_lt_top.ne |>.mpr (he.trans_le (measure_mono hsub))

end TwoDistances.BM

namespace TwoDistances.BM
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {K : Set E} {f : E →L[ℝ] ℝ}

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- Project the restricted measure onto the cut coordinate. -/
theorem map_cut (f : E →L[ℝ] ℝ) (s : ℝ) :
    (μ.restrict K).map f (Iic s) = μ (cut K f s) := by
  rw [Measure.map_apply f.continuous.measurable measurableSet_Iic,
    Measure.restrict_apply (measurableSet_Iic.preimage f.continuous.measurable),
    inter_comm]
  rfl

theorem cut_continuous (hk : IsCompact K) (hf : f ≠ 0) (b : ℝ) :
    ContinuousOn (fun s => μ.real (cut K f s)) (Iic b) := by
  let ν := (μ.restrict K).map f
  have : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr hk.measure_lt_top.ne
  have : NullSingletonClass ν := by
    refine ⟨fun x => ?_⟩
    change (μ.restrict K).map f {x} = 0
    rw [Measure.map_apply f.continuous.measurable (measurableSet_singleton _),
      Measure.restrict_apply ((measurableSet_singleton _).preimage f.continuous.measurable)]
    exact measure_mono_null inter_subset_left (null_level μ hf x)
  have hint : IntegrableOn (fun _ => (1:ℝ)) (Iic b) ν := (integrable_const _).integrableOn
  have hc := hint.continuousOn_Iic_primitive_Iic
  apply hc.congr
  intro x _
  simp [ν,Measure.real,map_cut]

end TwoDistances.BM
