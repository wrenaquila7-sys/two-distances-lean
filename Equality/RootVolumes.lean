module

public import Equality.Cuts

/-! The additive Brunn–Minkowski inequality applied to caps.
For two equal-volume bodies attaining equality, the corresponding
lower cuts and the upper cuts exhaust the available volume. -/

open Set MeasureTheory Measure
open scoped Pointwise ENNReal

@[expose] public section

namespace TwoDistances.BM

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {K J : Set E} {f : E →L[ℝ] ℝ}

noncomputable def rootVol (μ : Measure E) (K : Set E) : ℝ :=
  μ.real K ^ (1 / (Module.finrank ℝ E : ℝ))

theorem power_pos (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] : (0 : ℝ) < 1 / (Module.finrank ℝ E : ℝ) := by
  have := Module.finrank_pos (R:=ℝ) (M:=E)
  positivity

omit [μ.IsAddHaarMeasure] [BorelSpace E] in
theorem root_eq : rootVol μ K = rootVol μ J ↔ μ.real K = μ.real J :=
  Real.rpow_left_inj measureReal_nonneg measureReal_nonneg (power_pos E).ne'

omit [μ.IsAddHaarMeasure] [BorelSpace E] in
theorem root_to_volume :
    2 * rootVol μ K ≤ rootVol μ J ↔ 2 ^ Module.finrank ℝ E * μ.real K ≤ μ.real J := by
  rw [← Real.rpow_le_rpow_iff (by positivity : (0:ℝ) ≤ 2 ^ Module.finrank ℝ E * μ.real K)
    (measureReal_nonneg (μ:=μ) (s:=J)) (power_pos E), Real.mul_rpow (by positivity) measureReal_nonneg,
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
  have hp : (Module.finrank ℝ E : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R:=ℝ) (M:=E)).ne'
  rw [mul_one_div_cancel hp, Real.rpow_one]
  rfl

theorem root_add (hK : IsCompact K) (hk : K.Nonempty) (hJ : IsCompact J) (hj : J.Nonempty) :
    rootVol μ K + rootVol μ J ≤ rootVol μ (K+J) := by
  have h := ConvexGeom.brunn_minkowski_compact_of_isAddHaarMeasure μ hK hk hJ hj
  have aux (X : Set E) (hX : IsCompact X) : μ X ^ (1 / (Module.finrank ℝ E : ℝ)) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (power_pos E).le hX.measure_lt_top.ne
  have hr := ENNReal.toReal_mono (aux _ (hK.add hJ)) h
  rw [ENNReal.toReal_add (aux _ hK) (aux _ hJ)] at hr
  simpa only [rootVol,Measure.real,ENNReal.toReal_rpow] using hr

theorem cap_add (hk : IsCompact K) (hj : IsCompact J) {s t : ℝ}
    (hs : s ∈ f '' K) (ht : t ∈ f '' J) :
    rootVol μ (cut K f s) + rootVol μ (cut J f t) ≤ rootVol μ (cut (K+J) f (s+t)) := by
  apply (root_add μ (cut_compact hk f s) (cut_ne hs) (cut_compact hj f t) (cut_ne ht)).trans
  apply Real.rpow_le_rpow measureReal_nonneg _ (power_pos E).le
  apply measureReal_mono _ (cut_compact (hk.add hj) f (s+t)).measure_lt_top.ne
  intro w hw
  obtain ⟨x,⟨hx,hx'⟩,y,⟨hy,hy'⟩,rfl⟩ := mem_add.mp hw
  exact ⟨add_mem_add hx hy, show f (x+y) ≤ s+t by
    rw [map_add]
    exact add_le_add hx' hy'⟩

theorem matched (hk : IsCompact K) (hj : IsCompact J)
    (he : μ.real K = μ.real J)
    (ha : μ.real (K+J) = 2 ^ Module.finrank ℝ E * μ.real K)
    (hf : f ≠ 0) {s t : ℝ} (hs : s ∈ f '' K) (ht : t ∈ f '' J)
    (hst : rootVol μ (cut K f s) = rootVol μ (cut J f t)) :
    rootVol μ (cut (K+J) f (s+t)) = 2 * rootVol μ (cut K f s) := by
  have hlow := cap_add μ hk hj hs ht
  rw [← hst,← two_mul,root_to_volume] at hlow
  have hup := cap_add μ hk hj (neg_level hs) (neg_level ht)
  have heq : rootVol μ (cut K (-f) (-s)) = rootVol μ (cut J (-f) (-t)) := by
    rw [root_eq] at hst ⊢
    linarith [cut_sum μ hk hf s,cut_sum μ hj hf t]
  rw [← heq,← two_mul,root_to_volume,← neg_add] at hup
  have htot := cut_sum μ (hk.add hj) hf (s+t)
  rw [ha] at htot
  have hu := cut_sum μ hk hf s
  have hev : μ.real (cut (K+J) f (s+t)) = 2 ^ Module.finrank ℝ E * μ.real (cut K f s) := by
    linarith [congrArg (fun x : ℝ => 2 ^ Module.finrank ℝ E * x) hu]
  unfold rootVol
  rw [hev, Real.mul_rpow (by positivity) measureReal_nonneg,
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
  have hp : (Module.finrank ℝ E : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R:=ℝ) (M:=E)).ne'
  rw [mul_one_div_cancel hp, Real.rpow_one]

end TwoDistances.BM
