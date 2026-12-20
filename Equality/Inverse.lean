module

public import Equality.RootVolumes

/-! Use the d-th root of cut volume as a coordinate for hyperplanes.
Every cut between the two supporting hyperplanes occurs exactly once. -/

open Set MeasureTheory Measure
open scoped Pointwise ENNReal

@[expose] public section

namespace TwoDistances.BM

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {K J : Set E} {f : E →L[ℝ] ℝ}
    {a b : ℝ → ℝ} {R : ℝ}

def InverseCut (μ : Measure E) (K : Set E) (f : E →L[ℝ] ℝ) (R : ℝ) (a : ℝ → ℝ) : Prop :=
  ∀ u ∈ Icc 0 R, a u ∈ f '' K ∧ rootVol μ (cut K f (a u)) = u

omit [μ.IsAddHaarMeasure] [BorelSpace E] [Nontrivial E] [FiniteDimensional ℝ E] in
theorem root_nonneg (μ : Measure E) (K : Set E) : 0 ≤ rootVol μ K :=
  Real.rpow_nonneg measureReal_nonneg _

omit [BorelSpace E] in
theorem cut_bounds (μ : Measure E) [μ.IsAddHaarMeasure] (hk : IsCompact K) (f : E →L[ℝ] ℝ) (t : ℝ) :
    rootVol μ (cut K f t) ∈ Icc 0 (rootVol μ K) := by
  refine ⟨root_nonneg _ _,Real.rpow_le_rpow measureReal_nonneg ?_ (power_pos E).le⟩
  exact measureReal_mono inter_subset_left hk.measure_lt_top.ne

theorem cut_increasing (μ : Measure E) [μ.IsAddHaarMeasure] (hk : Body K) (f : E →L[ℝ] ℝ) :
    StrictMonoOn (fun t => rootVol μ (cut K f t)) (f '' K) := by
  intro s hs t ht hst
  exact Real.rpow_lt_rpow measureReal_nonneg (cut_strict μ hk f hs ht hst) (power_pos E)

theorem inverse_exists (hk : Body K) (hf : f ≠ 0) (hr : rootVol μ K = R) :
    ∃ a : ℝ → ℝ, InverseCut μ K f R a := by
  obtain ⟨x,hx,hmin⟩ := hk.compact.exists_isMinOn hk.nonempty f.continuous.continuousOn
  obtain ⟨y,hy,hmax⟩ := hk.compact.exists_isMaxOn hk.nonempty f.continuous.continuousOn
  have h0 : rootVol μ (cut K f (f x)) = 0 := by
    have hz : μ (cut K f (f x)) = 0 := by
      apply measure_mono_null _ (null_level μ hf (f x))
      intro z hz
      exact show f z = f x from le_antisymm hz.2 (hmin hz.1)
    rw [rootVol,Measure.real,hz,ENNReal.toReal_zero,Real.zero_rpow (power_pos E).ne']
  have h1 : rootVol μ (cut K f (f y)) = R := by
    have he : cut K f (f y) = K :=
      inter_eq_self_of_subset_left (fun _ hz => hmax hz)
    rwa [he]
  have hc : ContinuousOn (fun t => rootVol μ (cut K f t)) (Icc (f x) (f y)) :=
    ((cut_continuous μ hk.compact hf (f y)).mono Icc_subset_Iic_self).rpow_const
      (fun _ _ => Or.inr (power_pos E).le)
  have H := intermediate_value_Icc (show f x ≤ f y from hmin hy) hc
  have hex (u : ℝ) (hu : u ∈ Icc 0 R) : ∃ s ∈ f '' K, rootVol μ (cut K f s) = u := by
    obtain ⟨s,hs,he⟩ := H (show u ∈ Icc (rootVol μ (cut K f (f x))) (rootVol μ (cut K f (f y))) by
      rwa [h0,h1])
    exact ⟨s,(hk.levels f).out (mem_image_of_mem f hx) (mem_image_of_mem f hy) hs,he⟩
  choose! a ha using hex
  exact ⟨a,ha⟩

theorem InverseCut.scale (h : InverseCut μ K f R a) (hk : Body K)
    (hr : rootVol μ K = R) : Scale R a := by
  have hm := cut_increasing μ hk f
  constructor
  · intro x hx y hy hxy
    apply (hm.le_iff_le (h x hx).1 (h y hy).1).mp
    change rootVol μ (cut K f (a x)) ≤ rootVol μ (cut K f (a y))
    rwa [(h x hx).2,(h y hy).2]
  · intro x hx y hy u hu
    have hl := (hk.levels f).out (h x hx).1 (h y hy).1 hu
    have hv := cut_bounds μ hk.compact f u
    rw [hr] at hv
    exact ⟨_,hv,hm.injOn (h _ hv).1 hl (h _ hv).2⟩

theorem InverseCut.maximal (h : InverseCut μ K f R a) (hk : Body K)
    (hr : rootVol μ K = R) (x : E) (hx : x ∈ K) : f x ≤ a R := by
  have hu : R ∈ Icc 0 R := ⟨hr ▸ root_nonneg μ K, le_rfl⟩
  apply ((cut_increasing μ hk f).le_iff_le (mem_image_of_mem f hx) (h _ hu).1).mp
  have hv := (cut_bounds μ hk.compact f (f x)).2
  change rootVol μ (cut K f (f x)) ≤ rootVol μ (cut K f (a R))
  rwa [(h _ hu).2,← hr]

theorem InverseCut.shift (ha : InverseCut μ K f R a) (hb : InverseCut μ J f R b)
    (hk : Body K) (hj : Body J) (hr : rootVol μ K = R) (he : μ.real K = μ.real J)
    (hadd : μ.real (K+J) = 2 ^ Module.finrank ℝ E * μ.real K) (hf : f ≠ 0) :
    ∀ u ∈ Icc 0 R, a u - b u = a 0 - b 0 := by
  have hr' : rootVol μ J = R := ((root_eq μ).mpr he.symm).trans hr
  apply equal_increments (ha.scale hk hr) (hb.scale hj hr')
  intro x hx y hy z hz h
  have hsum (s t : ℝ) (hs : s ∈ f '' K) (ht : t ∈ f '' J) : s+t ∈ f '' (K+J) := by
    obtain ⟨v,hv,rfl⟩ := hs
    obtain ⟨w,hw,rfl⟩ := ht
    exact ⟨_,add_mem_add hv hw,map_add _ _ _⟩
  have hu := matched μ hk.compact hj.compact he hadd hf (ha _ hy).1 (hb _ hy).1
    ((ha _ hy).2.trans (hb _ hy).2.symm)
  have hv := cap_add μ hk.compact hj.compact (ha _ hx).1 (hb _ hz).1
  apply ((cut_increasing μ (hk.add hj) f).le_iff_le
    (hsum _ _ (ha _ hy).1 (hb _ hy).1) (hsum _ _ (ha _ hx).1 (hb _ hz).1)).mp
  rw [(ha _ hy).2] at hu
  rw [(ha _ hx).2,(hb _ hz).2,h] at hv
  exact hu.le.trans hv

end TwoDistances.BM
